use serde_json::{Value, json};
use std::{
    io::Write,
    process::{Command, Output, Stdio},
    time::{Duration, Instant},
};

fn invoke(args: &[&str], input: Value) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_caylex"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.to_string().as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

#[test]
fn all_json_commands_reject_expired_budgets_and_batches_never_leak_partial_stdout() {
    for (command, request) in [
        ("group", json!({"degree":4,"generators":[[1,2,3,0]]})),
        (
            "factorize",
            json!({"degree":4,"generators":[],"permutation":[0,1,2,3]}),
        ),
        (
            "canonical",
            json!({"degree":4,"generators":[],"object":{"edges":[]}}),
        ),
        ("realize", json!({"probe_graph6":"A_","host_graph6":"Cl"})),
    ] {
        let mut expired = request.clone();
        expired["time_limit_ms"] = json!(0);
        let output = invoke(&[command, "-"], json!([request, expired]));
        assert!(!output.status.success());
        assert!(output.stdout.is_empty());
        assert!(String::from_utf8_lossy(&output.stderr).contains("time limit"));
    }
}

#[test]
fn supervisor_enforces_real_wall_deadline_during_graph6_encoding() {
    let start = Instant::now();
    // Encoding has no search nodes and needs billions of adjacency operations.
    let output = invoke(
        &["--time-limit-ms", "50", "graph6", "-"],
        json!({"degree":100_000,"edges":[]}),
    );
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains("time limit"));
    assert!(start.elapsed() < Duration::from_secs(5));
}

#[cfg(windows)]
#[test]
fn job_limit_blocks_allocation_and_exposes_actual_process_counters() {
    let output = invoke(
        &["group", "-"],
        json!({"degree":4,"generators":[[1,2,3,0]],"time_limit_ms":5000,"memory_limit_bytes":67_108_864}),
    );
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let result: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(result["order"], "4");
    assert_eq!(result["resources"]["supervised"], true);
    assert_eq!(result["resources"]["memory_metric"], "private_commit");
    assert!(
        result["resources"]["process_memory_bytes"]
            .as_u64()
            .unwrap()
            < 67_108_864
    );
    // The color array alone requests 400MB. The 64MB OS limit must reject it.
    let output = invoke(
        &["--memory-limit-bytes", "67108864", "graph6", "-"],
        json!({"degree":100_000_000,"edges":[]}),
    );
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("memory allocation"), "{stderr}");
}

#[cfg(windows)]
#[test]
fn native_dr_accepts_whole_command_limits() {
    let output = Command::new(env!("CARGO_BIN_EXE_caylex"))
        .args([
            "dr",
            "analyse",
            "--probe",
            "A_",
            "--host",
            "Cl",
            "--time-limit-ms",
            "5000",
            "--memory-limit-bytes",
            "67108864",
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let result: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(result["backend"], "caylex");
    assert_eq!(result["aut_order"], "8");
}
