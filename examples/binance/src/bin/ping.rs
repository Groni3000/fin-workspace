//! Connectivity check: `cargo run -p binance-example --bin ping -- <profile>`.
//!
//! Loads the profile from `examples/binance/profiles.toml`, pings its environment and prints its
//! clock against ours. Signed requests carry our timestamp, so a large offset will get them
//! rejected. The ping itself is unsigned. Then prints our instruments as the environment lists
//! them.

use std::path::Path;
use std::process::ExitCode;
use std::time::Instant;

use binance_example::clocks;
use binance_example::instruments::{self, Listed};
use binance_example::orders::trading_client;
use binance_example::profile::Profile;
use instrid::spec::Spec;

const PROFILES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/profiles.toml");

#[tokio::main]
async fn main() -> ExitCode {
    match run().await {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}

async fn run() -> Result<(), Box<dyn std::error::Error + Send + Sync>> {
    let name = std::env::args().nth(1).ok_or("usage: ping <profile>")?;
    let profile = Profile::load(Path::new(PROFILES), &name)?;
    let client = profile.rest()?;

    let started = Instant::now();
    client.ping().await?.data().await?;
    println!(
        "{name} ({:?}): ping {} ms",
        profile.env,
        started.elapsed().as_millis()
    );

    let (server, ours) = clocks(&client).await?;
    println!(
        "server time {server} ms, ours {ours} ms, offset {} ms",
        server - ours
    );

    let listed = instruments::refresh(&trading_client(&profile)?, &instruments::all()).await?;
    for Listed {
        symbol,
        spec,
        min_notional,
        ..
    } in listed
    {
        println!(
            "{symbol}: tick {}, quantity {}..={} by {}, at least {min_notional} per order",
            spec.tick_size_price(),
            spec.min_quantity(),
            spec.max_quantity(),
            spec.step_qty().step(),
        );
    }
    Ok(())
}
