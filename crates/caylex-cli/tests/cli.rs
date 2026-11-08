use serde_json::{Value, json};
use std::io::Write;
use std::process::{Command, Output, Stdio};

fn invoke(command: &str, request: Value) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_caylex"))
        .args([command, "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(request.to_string().as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

#[test]
fn demo_has_proposal_results() {
    let output = Command::new(env!("CARGO_BIN_EXE_caylex"))
        .arg("demo")
        .output()
        .unwrap();
    assert!(output.status.success());
    let result: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(result["order"], "24");
    assert_eq!(result["contains"], json!([true]));
    assert_eq!(result["stabilizers"][0]["order"], "6");
    assert_eq!(result["verification"]["passed"], true);
}

#[test]
fn batch_permutations_preserve_right_action_and_empty_domain() {
    let output = invoke(
        "perm",
        json!([
            {"left":[1,0,2],"right":[0,2,1],"exponent":-1},
            {"left":[],"right":[],"exponent":0}
        ]),
    );
    assert!(output.status.success());
    let result: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(result[0]["compose"], json!([2, 0, 1]));
    assert_eq!(result[1]["power"], json!([]));
}

#[test]
fn invalid_group_input_exits_with_diagnostic_and_no_partial_output() {
    for request in [
        json!({"degree":2,"generators":[[0,0]]}),
        json!({"degree":2,"generators":[[0,1,2]]}),
        json!({"degree":-1,"generators":[]}),
        json!([{ "degree":0,"generators":[] }, { "degree":2,"generators":[[3,0]] }]),
    ] {
        let output = invoke("group", request);
        assert!(!output.status.success());
        assert!(output.stdout.is_empty());
        assert!(
            String::from_utf8(output.stderr)
                .unwrap()
                .starts_with("caylex: ")
        );
    }
}

#[test]
fn graph_limit_is_an_error_and_completed_cycle_has_order_twelve() {
    let output = invoke("graph", json!({"degree":8,"edges":[],"node_limit":1}));
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(
        String::from_utf8(output.stderr)
            .unwrap()
            .contains("no complete result")
    );
    let output = invoke(
        "graph",
        json!({"degree":6,"edges":[[0,1],[1,2],[2,3],[3,4],[4,5],[5,0]]}),
    );
    assert!(output.status.success());
    let result: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(result["automorphism_order"], "12");
}

#[test]
fn directed_graph_and_group_search_commands_return_exact_results() {
    let directed = invoke(
        "digraph",
        json!({"degree":4,"edges":[[0,1,7],[1,2,7],[2,3,7],[3,0,7]]}),
    );
    assert!(directed.status.success());
    let result: Value = serde_json::from_slice(&directed.stdout).unwrap();
    assert_eq!(result["automorphism_order"], "4");
    assert_eq!(result["canonical_code_version"], 3);
    let search = invoke(
        "search",
        json!({"degree":4,"generators":[[1,2,3,0],[1,0,2,3]],"operation":"set_stabilizer","points":[0,1]}),
    );
    assert!(search.status.success());
    let result: Value = serde_json::from_slice(&search.stdout).unwrap();
    assert_eq!(result["order"], "4");
    assert_eq!(result["stats"]["group_rebuilds"], 1);
    let search = invoke(
        "search",
        json!({"degree":4,"generators":[],"operation":"set_transporter","left":[0],"right":[1]}),
    );
    assert!(search.status.success());
    let result: Value = serde_json::from_slice(&search.stdout).unwrap();
    assert!(result["permutation"].is_null());
}
