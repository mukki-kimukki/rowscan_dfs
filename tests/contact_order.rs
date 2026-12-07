use std::process::Command;

const PUZZLE: &str = "p?numlin/4/4/j2j12j1";

fn run(args: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_rowscan_dfs"))
        .args(args)
        .arg(PUZZLE)
        .output()
        .unwrap();
    assert!(output.status.success(), "{:?}", output.stderr);
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn intended_wiring_has_a_shorter_alternative() {
    let result = run(&["--check-contact-order", "reference/contact-order-answer.json"]);
    assert!(result.contains("\"status\":\"matched\""));
    assert!(result.contains("\"alternative\":{"));
    assert!(!result.contains("steps:"));
}

#[test]
fn completed_filter_and_periodic_filter_are_opt_in() {
    for (extra, count) in [
        (vec![], "solutions: 2"),
        (vec!["--filter-contact-order"], "solutions: 1"),
        (vec!["--contact-period", "400", "--contact-recover"], "solutions: 1"),
    ] {
        let mut flags = vec!["--direction", "0", "--threads", "1", "--memo", "0"];
        flags.extend(extra);
        assert!(run(&flags).lines().any(|line| line == count));
    }
}
