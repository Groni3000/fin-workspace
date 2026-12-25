//! The guide's steps: each is the step before, with its own new lines marked.

use std::path::Path;

const CYCLE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/guide/cycle");

const STEPS: [&str; 6] = [
    "step_1_config",
    "step_2_strategy",
    "step_3_state",
    "step_4_position",
    "step_5_done",
    "step_6_binance",
];

/// Lines a step changes rather than adds, unmarked: (step, file, before, after). The step's
/// README says why.
const CHANGED: &[(&str, &str, &str, &str)] = &[
    (
        "step_3_state",
        "strategy.rs",
        "    fn on_event(&mut self, _: &Event<R>, _: &Portfolio, _: &mut Timers) {",
        "    fn on_event(&mut self, event: &Event<R>, _: &Portfolio, timers: &mut Timers) {",
    ),
    (
        "step_5_done",
        "strategy.rs",
        "    fn on_event(&mut self, event: &Event<R>, _: &Portfolio, timers: &mut Timers) {",
        "    fn on_event(&mut self, event: &Event<R>, pf: &Portfolio, timers: &mut Timers) {",
    ),
    (
        "step_6_binance",
        "main.rs",
        "    \" backtest <recording> <quantity> [cycles]\"",
        "    \" backtest <recording> <quantity> [cycles]\",",
    ),
];

const NEW: &str = "// New lines";
const END: &str = "// END";

/// `text` without its `//!` lines at the top, and its marks: with the marked lines if `keep`,
/// without them otherwise. Blank lines in a row count as one, and none at the end: taking a
/// marked block out can leave them.
fn unmarked(text: &str, keep: bool, file: &str) -> String {
    let lines: Vec<&str> = text
        .lines()
        .skip_while(|l| l.starts_with("//!"))
        .skip_while(|l| l.is_empty())
        .collect();
    let mark = |at: usize, what: &str| {
        lines.get(at + 1).map(|l| l.trim()) == Some(what)
            && [at, at + 2]
                .iter()
                .all(|&i| lines.get(i).is_some_and(|l| l.trim().starts_with("// ---")))
    };
    let mut out = String::new();
    let mut inside = false;
    let mut i = 0;
    while i < lines.len() {
        if mark(i, NEW) {
            assert!(
                !inside,
                "{file}: new lines inside new lines, line {}",
                i + 1
            );
            inside = true;
            i += 3;
        } else if mark(i, END) {
            assert!(inside, "{file}: an end without a start, line {}", i + 1);
            inside = false;
            i += 3;
        } else {
            let doubled = lines[i].is_empty() && (out.is_empty() || out.ends_with("\n\n"));
            if (!inside || keep) && !doubled {
                out.push_str(lines[i]);
                out.push('\n');
            }
            i += 1;
        }
    }
    assert!(!inside, "{file}: new lines without an end");
    format!("{}\n", out.trim_end())
}

/// Every file of a step is in the next one: the same once the next one's new lines are taken
/// out, but for the lines it changes.
#[test]
fn each_step_is_the_one_before_with_its_new_lines_marked() {
    let mut changes = 0;
    for pair in STEPS.windows(2) {
        let (before, after) = (
            Path::new(CYCLE).join(pair[0]),
            Path::new(CYCLE).join(pair[1]),
        );
        let mut files: Vec<_> = std::fs::read_dir(&before)
            .unwrap()
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .filter(|name| name.ends_with(".rs"))
            .collect();
        files.sort();
        assert!(!files.is_empty(), "{}: no files", before.display());
        for name in files {
            let then = std::fs::read_to_string(before.join(&name)).unwrap();
            let now = std::fs::read_to_string(after.join(&name))
                .unwrap_or_else(|e| panic!("{}/{name}: {e}", pair[1]));
            let file = format!("{}/{name}", pair[1]);
            let mut then = unmarked(&then, true, &file);
            for (_, _, before, after) in CHANGED
                .iter()
                .filter(|(step, changed, ..)| *step == pair[1] && *changed == name)
            {
                let line = format!("{before}\n");
                assert_eq!(then.matches(&line).count(), 1, "{file}: `{before}` once");
                then = then.replace(&line, &format!("{after}\n"));
                changes += 1;
            }
            assert_eq!(
                unmarked(&now, false, &file),
                then,
                "{file} without its new lines is not {}/{name}",
                pair[0]
            );
        }
    }
    assert_eq!(changes, CHANGED.len(), "a change listed for no file");
}

/// The strategy the last step ends with is the library's, which the tests and `kafka_like` run.
#[test]
fn the_last_step_holds_the_library_strategy() {
    let last = Path::new(CYCLE).join(STEPS[STEPS.len() - 1]);
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/strategies/cycle");
    for name in ["config.rs", "state.rs", "strategy.rs"] {
        let file = format!("{}/{name}", last.display());
        let step = std::fs::read_to_string(last.join(name)).unwrap();
        let ours = std::fs::read_to_string(library.join(name)).unwrap();
        assert_eq!(
            unmarked(&step, true, &file),
            unmarked(&ours, true, name),
            "{file} is not src/strategies/cycle/{name}"
        );
    }
}
