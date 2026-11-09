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

#[test]
fn raw_input_cap_applies_before_parsing_files_and_stdin() {
    let path = std::env::temp_dir().join(format!("caylex-input-cap-{}.json", std::process::id()));
    let mut file = std::fs::File::create(&path).unwrap();
    file.write_all(b"{\"memory_limit_bytes\":67108864,\"padding\":\"")
        .unwrap();
    file.write_all(&vec![b'x'; 8 * 1024 * 1024]).unwrap();
    file.write_all(b"\"}").unwrap();
    drop(file);
    let output = Command::new(env!("CARGO_BIN_EXE_caylex"))
        .args(["group", path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains("JSON input exceeds"));
    let mut child = Command::new(env!("CARGO_BIN_EXE_caylex"))
        .args(["group", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut source = std::fs::File::open(&path).unwrap();
    let _ = std::io::copy(&mut source, &mut child.stdin.take().unwrap());
    let output = child.wait_with_output().unwrap();
    std::fs::remove_file(path).unwrap();
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains("JSON input exceeds"));
}

#[cfg(windows)]
#[test]
fn parsing_itself_is_inside_the_os_memory_limit() {
    let path = std::env::temp_dir().join(format!("caylex-parse-limit-{}.json", std::process::id()));
    let mut file = std::fs::File::create(&path).unwrap();
    file.write_all(b"{\"memory_limit_bytes\":67108864,\"padding\":[")
        .unwrap();
    file.write_all("0,".repeat(1_500_000).as_bytes()).unwrap();
    file.write_all(b"0]}").unwrap();
    drop(file);
    let output = Command::new(env!("CARGO_BIN_EXE_caylex"))
        .args([
            "--memory-limit-bytes",
            "16777216",
            "group",
            path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    std::fs::remove_file(path).unwrap();
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("memory allocation"),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
