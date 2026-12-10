//! Connection profiles from `profiles.toml`: which environment, the keys for it, and when its
//! market data counts as current, behind, silent or gone.

use std::collections::BTreeMap;
use std::fmt::{self, Debug, Display};
use std::path::{Path, PathBuf};
use std::time::Duration;

use binance_sdk::config::{
    ConfigurationRestApi, ConfigurationRestApiBuilder, ConfigurationWebsocketApi,
    ConfigurationWebsocketApiBuilder, PrivateKey,
};
use binance_sdk::models::ConfigBuildError;
use binance_sdk::spot::rest_api::RestApi;
use engine::liveness::Limits;
use jiff::SignedDuration;
use serde::Deserialize;

use crate::Env;

/// A profile, with its key files read.
#[derive(Debug)]
pub struct Profile {
    pub env: Env,
    pub keys: Keys,
    /// When the market data is current, behind, silent or gone: the `liveness` table.
    pub liveness: Limits,
    /// Where error lines go; none without a `telegram` table.
    pub telegram: Option<Telegram>,
}

/// A Telegram bot's token and the chat it writes to. `Debug` redacts the token.
pub struct Telegram {
    pub token: String,
    pub chat_id: i64,
}

impl Debug for Telegram {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Telegram")
            .field("token", &"[REDACTED]")
            .field("chat_id", &self.chat_id)
            .finish()
    }
}

/// The API key, the private key (PEM) and its passphrase. `Debug` redacts all three.
pub struct Keys {
    api_key: String,
    private_key: Vec<u8>,
    passphrase: Option<String>,
}

impl Debug for Keys {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Keys")
            .field("api_key", &"[REDACTED]")
            .field("private_key", &"[REDACTED]")
            .field(
                "passphrase",
                &self.passphrase.as_ref().map(|_| "[REDACTED]"),
            )
            .finish()
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawProfile {
    env: Env,
    api_key_path: PathBuf,
    private_key_path: PathBuf,
    private_key_passphrase_env: Option<String>,
    liveness: RawLiveness,
    telegram: Option<RawTelegram>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawLiveness {
    current_within: String,
    behind_after: String,
    silent_after: String,
    give_up_after: String,
}

impl RawLiveness {
    fn check(&self) -> Result<Limits, ProfileError> {
        let duration = |key: &str, value: &str| {
            value
                .parse::<SignedDuration>()
                .ok()
                .and_then(|d| Duration::try_from(d).ok())
                .filter(|d| !d.is_zero())
                .ok_or_else(|| {
                    ProfileError::Liveness(format!(
                        "liveness.{key} = \"{value}\": expected a duration like \"30s\" or \"5m\""
                    ))
                })
        };
        let limits = Limits {
            current_within: duration("current_within", &self.current_within)?,
            behind_after: duration("behind_after", &self.behind_after)?,
            silent_after: duration("silent_after", &self.silent_after)?,
            give_up_after: duration("give_up_after", &self.give_up_after)?,
        };
        if limits.behind_after < limits.current_within {
            return Err(ProfileError::Liveness(format!(
                "liveness.behind_after = \"{}\" is shorter than current_within = \"{}\": a candle in between would switch on every candle",
                self.behind_after, self.current_within
            )));
        }
        Ok(limits)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawTelegram {
    token_path: PathBuf,
    chat_id: i64,
}

#[derive(Debug)]
pub enum ProfileError {
    Read {
        path: PathBuf,
        source: std::io::Error,
    },
    Parse(toml::de::Error),
    UnknownProfile {
        name: String,
        available: Vec<String>,
    },
    NotAbsolute {
        field: &'static str,
        path: PathBuf,
    },
    /// The variable `private_key_passphrase_env` names is unset or empty.
    NoPassphrase {
        var: String,
    },
    /// A `liveness` limit that can't be used.
    Liveness(String),
}

impl Display for ProfileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ProfileError::Read { path, source } => {
                write!(f, "cannot read {}: {source}", path.display())
            }
            ProfileError::Parse(e) => write!(f, "invalid profiles file: {e}"),
            ProfileError::UnknownProfile { name, available } => {
                write!(
                    f,
                    "no profile {name:?}; the file has: {}",
                    available.join(", ")
                )
            }
            ProfileError::NotAbsolute { field, path } => write!(
                f,
                "{field} must be an absolute path (`~` is not expanded): {}",
                path.display()
            ),
            ProfileError::NoPassphrase { var } => {
                write!(
                    f,
                    "the private key's passphrase variable {var} is unset or empty"
                )
            }
            ProfileError::Liveness(why) => f.write_str(why),
        }
    }
}

impl std::error::Error for ProfileError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            ProfileError::Read { source, .. } => Some(source),
            ProfileError::Parse(e) => Some(e),
            _ => None,
        }
    }
}

impl Profile {
    /// Loads profile `name` from the TOML file at `path` and reads its key files. A passphrase
    /// comes from the environment variable the profile names.
    pub fn load(path: &Path, name: &str) -> Result<Self, ProfileError> {
        let text = read(path)?;
        Self::from_toml(&text, name, |var| std::env::var(var).ok())
    }

    fn from_toml(
        text: &str,
        name: &str,
        env_var: impl Fn(&str) -> Option<String>,
    ) -> Result<Self, ProfileError> {
        let mut profiles: BTreeMap<String, RawProfile> =
            toml::from_str(text).map_err(ProfileError::Parse)?;
        let Some(raw) = profiles.remove(name) else {
            return Err(ProfileError::UnknownProfile {
                name: name.to_string(),
                available: profiles.into_keys().collect(),
            });
        };
        let liveness = raw.liveness.check()?;
        let api_key_path = absolute("api_key_path", raw.api_key_path)?;
        let private_key_path = absolute("private_key_path", raw.private_key_path)?;
        let passphrase = match raw.private_key_passphrase_env {
            None => None,
            Some(var) => match env_var(&var) {
                Some(value) if !value.is_empty() => Some(value),
                _ => return Err(ProfileError::NoPassphrase { var }),
            },
        };
        let api_key = read(&api_key_path)?.trim().to_string();
        let private_key =
            std::fs::read(&private_key_path).map_err(|source| ProfileError::Read {
                path: private_key_path,
                source,
            })?;
        let telegram = match raw.telegram {
            None => None,
            Some(RawTelegram {
                token_path,
                chat_id,
            }) => {
                let token_path = absolute("telegram.token_path", token_path)?;
                let token = read(&token_path)?.trim().to_string();
                Some(Telegram { token, chat_id })
            }
        };
        Ok(Self {
            env: raw.env,
            keys: Keys {
                api_key,
                private_key,
                passphrase,
            },
            liveness,
            telegram,
        })
    }

    /// The SDK's REST configuration, signing with this profile's keys, for further settings.
    /// Settings like `timeout` only work here: `build` bakes them into the HTTP client.
    pub fn rest_builder(&self) -> ConfigurationRestApiBuilder {
        let builder = ConfigurationRestApi::builder()
            .api_key(self.keys.api_key.clone())
            .private_key(PrivateKey::Raw(self.keys.private_key.clone()));
        match &self.keys.passphrase {
            Some(passphrase) => builder.private_key_passphrase(passphrase.clone()),
            None => builder,
        }
    }

    /// A REST client for this profile's environment, signing with its keys.
    pub fn rest(&self) -> Result<RestApi, ConfigBuildError> {
        Ok(self.env.rest(self.rest_builder().build()?))
    }

    /// The SDK's WebSocket API configuration, signing with this profile's keys.
    pub fn ws_api_builder(&self) -> ConfigurationWebsocketApiBuilder {
        let builder = ConfigurationWebsocketApi::builder()
            .api_key(self.keys.api_key.clone())
            .private_key(PrivateKey::Raw(self.keys.private_key.clone()));
        match &self.keys.passphrase {
            Some(passphrase) => builder.private_key_passphrase(passphrase.clone()),
            None => builder,
        }
    }
}

fn read(path: &Path) -> Result<String, ProfileError> {
    std::fs::read_to_string(path).map_err(|source| ProfileError::Read {
        path: path.to_path_buf(),
        source,
    })
}

fn absolute(field: &'static str, path: PathBuf) -> Result<PathBuf, ProfileError> {
    if path.is_absolute() {
        Ok(path)
    } else {
        Err(ProfileError::NotAbsolute { field, path })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A directory of its own per test, removed on drop.
    struct Dir(PathBuf);

    impl Dir {
        fn new(test: &str) -> Self {
            let dir =
                std::env::temp_dir().join(format!("binance-example-{}-{test}", std::process::id()));
            std::fs::create_dir_all(&dir).expect("temp dir");
            std::fs::write(dir.join("api-key"), "  the-api-key\n").expect("write");
            std::fs::write(dir.join("key.pem"), "PEM BYTES").expect("write");
            Self(dir)
        }

        fn profile(&self, env: &str, extra: &str) -> String {
            format!(
                "[p]\nenv = \"{env}\"\napi_key_path = \"{}\"\nprivate_key_path = \"{}\"\n{extra}\n{LIVENESS}",
                self.0.join("api-key").display(),
                self.0.join("key.pem").display()
            )
        }
    }

    impl Drop for Dir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    const LIVENESS: &str = "[p.liveness]\ncurrent_within = \"2s\"\nbehind_after = \"10s\"\n\
                            silent_after = \"30s\"\ngive_up_after = \"10m\"\n";

    fn no_env(_: &str) -> Option<String> {
        None
    }

    #[test]
    fn loads_keys_and_trims_the_api_key() {
        let dir = Dir::new("loads");
        let profile = Profile::from_toml(&dir.profile("testnet", ""), "p", no_env).unwrap();
        assert_eq!(profile.env, Env::Testnet);
        assert_eq!(
            profile.liveness,
            Limits {
                current_within: Duration::from_secs(2),
                behind_after: Duration::from_secs(10),
                silent_after: Duration::from_secs(30),
                give_up_after: Duration::from_secs(600),
            }
        );
        assert_eq!(profile.keys.api_key, "the-api-key");
        assert_eq!(profile.keys.private_key, b"PEM BYTES");
        assert_eq!(profile.keys.passphrase, None);
    }

    #[test]
    fn every_env_name_parses() {
        let dir = Dir::new("envs");
        for (name, env) in [
            ("testnet", Env::Testnet),
            ("demo", Env::Demo),
            ("live", Env::Live),
        ] {
            let profile = Profile::from_toml(&dir.profile(name, ""), "p", no_env).unwrap();
            assert_eq!(profile.env, env);
        }
        let err = Profile::from_toml(&dir.profile("prod", ""), "p", no_env).unwrap_err();
        assert!(matches!(err, ProfileError::Parse(_)), "{err:?}");
    }

    #[test]
    fn the_passphrase_comes_from_the_named_variable() {
        let dir = Dir::new("passphrase");
        let text = dir.profile("live", "private_key_passphrase_env = \"PASS_VAR\"");
        let profile = Profile::from_toml(&text, "p", |var| {
            (var == "PASS_VAR").then(|| "secret".to_string())
        })
        .unwrap();
        assert_eq!(profile.keys.passphrase.as_deref(), Some("secret"));
    }

    #[test]
    fn an_unset_or_empty_passphrase_variable_is_an_error() {
        let dir = Dir::new("no-passphrase");
        let text = dir.profile("live", "private_key_passphrase_env = \"PASS_VAR\"");
        for env_var in [
            no_env as fn(&str) -> Option<String>,
            |_| Some(String::new()),
        ] {
            let err = Profile::from_toml(&text, "p", env_var).unwrap_err();
            assert_eq!(
                err.to_string(),
                "the private key's passphrase variable PASS_VAR is unset or empty"
            );
        }
    }

    #[test]
    fn an_unknown_profile_lists_the_known_ones() {
        let dir = Dir::new("unknown");
        let text = format!(
            "{}\n{}",
            dir.profile("testnet", ""),
            dir.profile("demo", "").replace("[p", "[q")
        );
        let err = Profile::from_toml(&text, "live", no_env).unwrap_err();
        assert_eq!(err.to_string(), "no profile \"live\"; the file has: p, q");
    }

    #[test]
    fn an_unknown_field_is_an_error() {
        let dir = Dir::new("field");
        let err = Profile::from_toml(&dir.profile("testnet", "api_keypath = \"x\""), "p", no_env)
            .unwrap_err();
        assert!(
            err.to_string().contains("unknown field `api_keypath`"),
            "{err}"
        );
    }

    #[test]
    fn a_relative_path_is_an_error() {
        let cases = [
            (
                "~/key",
                "/k.pem",
                "api_key_path must be an absolute path (`~` is not expanded): ~/key",
            ),
            (
                "/key",
                "k.pem",
                "private_key_path must be an absolute path (`~` is not expanded): k.pem",
            ),
        ];
        for (api_key_path, private_key_path, message) in cases {
            let text = format!(
                "[p]\nenv = \"testnet\"\napi_key_path = \"{api_key_path}\"\nprivate_key_path = \"{private_key_path}\"\n{LIVENESS}"
            );
            let err = Profile::from_toml(&text, "p", no_env).unwrap_err();
            assert_eq!(err.to_string(), message);
        }
    }

    #[test]
    fn a_missing_key_file_names_it() {
        let dir = Dir::new("missing");
        std::fs::remove_file(dir.0.join("key.pem")).unwrap();
        let err = Profile::from_toml(&dir.profile("testnet", ""), "p", no_env).unwrap_err();
        let ProfileError::Read { path, .. } = err else {
            panic!("expected a read error, got {err:?}")
        };
        assert_eq!(path, dir.0.join("key.pem"));
    }

    #[test]
    fn debug_hides_the_secrets() {
        let dir = Dir::new("debug");
        let text = dir.profile("live", "private_key_passphrase_env = \"PASS_VAR\"");
        let profile = Profile::from_toml(&text, "p", |_| Some("secret".to_string())).unwrap();
        assert_eq!(
            format!("{profile:?}"),
            "Profile { env: Live, keys: Keys { api_key: \"[REDACTED]\", private_key: \"[REDACTED]\", passphrase: Some(\"[REDACTED]\") }, liveness: Limits { current_within: 2s, behind_after: 10s, silent_after: 30s, give_up_after: 600s }, telegram: None }"
        );
    }

    fn with_telegram(dir: &Dir, table: &str) -> String {
        format!("{}\n[p.telegram]\n{table}", dir.profile("live", ""))
    }

    #[test]
    fn telegram_is_optional_and_its_token_is_read_and_trimmed() {
        let dir = Dir::new("telegram");
        let profile = Profile::from_toml(&dir.profile("live", ""), "p", no_env).unwrap();
        assert!(profile.telegram.is_none());

        std::fs::write(dir.0.join("bot-token"), "123:abc\n").unwrap();
        let table = format!(
            "token_path = \"{}\"\nchat_id = -100",
            dir.0.join("bot-token").display()
        );
        let profile = Profile::from_toml(&with_telegram(&dir, &table), "p", no_env).unwrap();
        let telegram = profile.telegram.unwrap();
        assert_eq!(
            (telegram.token.as_str(), telegram.chat_id),
            ("123:abc", -100)
        );
        assert_eq!(
            format!("{telegram:?}"),
            "Telegram { token: \"[REDACTED]\", chat_id: -100 }"
        );
    }

    #[test]
    fn a_telegram_table_is_checked_like_the_rest() {
        let dir = Dir::new("telegram-bad");
        let cases = [
            (
                "token_path = \"bot-token\"\nchat_id = 1",
                "telegram.token_path must be an absolute path (`~` is not expanded): bot-token",
            ),
            (
                "token_path = \"/bot-token\"\nchatid = 1",
                "unknown field `chatid`",
            ),
            ("token_path = \"/bot-token\"", "missing field `chat_id`"),
        ];
        for (table, message) in cases {
            let err = Profile::from_toml(&with_telegram(&dir, table), "p", no_env).unwrap_err();
            assert!(err.to_string().contains(message), "{err}");
        }
        let missing = format!(
            "token_path = \"{}\"\nchat_id = 1",
            dir.0.join("bot-token").display()
        );
        let err = Profile::from_toml(&with_telegram(&dir, &missing), "p", no_env).unwrap_err();
        assert!(
            matches!(err, ProfileError::Read { ref path, .. } if *path == dir.0.join("bot-token")),
            "{err:?}"
        );
    }

    fn with_liveness(dir: &Dir, table: &str) -> String {
        dir.profile("testnet", "")
            .replace(LIVENESS, &format!("[p.liveness]\n{table}"))
    }

    fn limits(current: &str, behind: &str, silent: &str, give_up: &str) -> String {
        format!(
            "current_within = \"{current}\"\nbehind_after = \"{behind}\"\n\
             silent_after = \"{silent}\"\ngive_up_after = \"{give_up}\"\n"
        )
    }

    #[test]
    fn liveness_durations_as_people_write_them() {
        let dir = Dir::new("liveness");
        let text = with_liveness(&dir, &limits("1500ms", "1m 30s", "45 seconds", "1h"));
        let profile = Profile::from_toml(&text, "p", no_env).unwrap();
        assert_eq!(
            profile.liveness,
            Limits {
                current_within: Duration::from_millis(1500),
                behind_after: Duration::from_secs(90),
                silent_after: Duration::from_secs(45),
                give_up_after: Duration::from_secs(3600),
            }
        );
    }

    #[test]
    fn liveness_is_required_and_checked() {
        let dir = Dir::new("liveness-bad");
        let cases = [
            (String::new(), "missing field `current_within`"),
            (
                limits("two", "10s", "30s", "10m"),
                "liveness.current_within = \"two\"",
            ),
            (limits("2s", "-10s", "30s", "10m"), "liveness.behind_after"),
            (limits("2s", "10s", "0s", "10m"), "liveness.silent_after"),
            (
                limits("10s", "2s", "30s", "10m"),
                "shorter than current_within",
            ),
            (
                limits("2s", "10s", "30s", "10m") + "silence = \"1m\"\n",
                "unknown field `silence`",
            ),
        ];
        for (table, message) in cases {
            let err = Profile::from_toml(&with_liveness(&dir, &table), "p", no_env).unwrap_err();
            assert!(err.to_string().contains(message), "{table}: {err}");
        }
        let without = dir.profile("testnet", "").replace(LIVENESS, "");
        let err = Profile::from_toml(&without, "p", no_env).unwrap_err();
        assert!(
            err.to_string().contains("missing field `liveness`"),
            "{err}"
        );
    }

    /// The template's limits are usable as written, in every profile.
    #[test]
    fn the_template_s_limits_parse() {
        let template: BTreeMap<String, toml::Table> =
            toml::from_str(include_str!("../profiles.example.toml")).unwrap();
        assert_eq!(template.len(), 3);
        for (name, profile) in template {
            let raw: RawLiveness = profile["liveness"].clone().try_into().unwrap();
            assert_eq!(
                raw.check().unwrap(),
                Limits {
                    current_within: Duration::from_secs(2),
                    behind_after: Duration::from_secs(10),
                    silent_after: Duration::from_secs(30),
                    give_up_after: Duration::from_secs(600),
                },
                "{name}"
            );
        }
    }
}
