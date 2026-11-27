use serde_json::{Value, json};
use std::io::Write;
use std::process::{Command, Stdio};
fn invoke(command: &str, input: Value) -> std::process::Output {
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
        .write_all(input.to_string().as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}
fn success(command: &str, input: Value) -> Value {
    let out = invoke(command, input);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).unwrap()
}
#[test]
fn graph6_and_relative_canonicalization_are_available_as_json() {
    let encoded = success("graph6", json!({"degree":300,"edges":[[0,299],[1,63]]}));
    let roundtrip = success("graph6", json!({"graph6":encoded["graph6"]}));
    assert_eq!(encoded, roundtrip);
    let graph = success("graph", json!({"graph6":"Cl","return_graph6":true}));
    assert_eq!(graph["graph6"], "Cl");
    assert_eq!(graph["automorphism_order"], "8");
    let result = success(
        "canonical",
        json!({"degree":4,"generators":[[1,2,3,0]],"object":{"kind":"graph","graph6":"Cl"}}),
    );
    assert_eq!(result["canonical_code_kind"], "relative");
    assert_eq!(result["canonical_code_version"], 3);
    assert_eq!(result["stabilizer_order"], "4");
    let bad = invoke("graph6", json!({"graph6":"Cl","colors":[0,0,0,0]}));
    assert!(!bad.status.success() && bad.stdout.is_empty());
    let limited = invoke(
        "canonical",
        json!({"generators":[[1,2,3,0]],"object":{"graph6":"Cl"},"node_limit":0}),
    );
    assert!(!limited.status.success() && limited.stdout.is_empty());
    for (object, order) in [
        (json!({"kind":"set","points":[0,2]}), "2"),
        (json!({"kind":"tuple","points":[0,0,2]}), "1"),
        (json!({"kind":"digraph","edges":[[0,0,7]]}), "1"),
    ] {
        let result = success(
            "canonical",
            json!({"degree":4,"generators":[[1,2,3,0]],"object":object}),
        );
        assert_eq!(result["stabilizer_order"], order);
    }
    for object in [
        json!({"kind":false,"edges":[]}),
        json!({"degree":3,"edges":[]}),
    ] {
        let bad = invoke(
            "canonical",
            json!({"degree":4,"generators":[],"object":object}),
        );
        assert!(!bad.status.success() && bad.stdout.is_empty());
    }
}
#[test]
fn input_slp_json_uses_original_generator_positions_and_evaluates_exactly() {
    let generators = vec![
        vec![0, 1, 2, 3],
        vec![1, 2, 3, 0],
        vec![1, 0, 2, 3],
        vec![1, 2, 3, 0],
    ];
    let answer = success(
        "factorize",
        json!({"degree":4,"generators":generators,"permutation":[2,1,0,3]}),
    );
    assert_eq!(answer["member"], true);
    assert_eq!(answer["input_slp"]["input_count"], 4);
    let mut values: Vec<Vec<usize>> = Vec::new();
    for instruction in answer["input_slp"]["instructions"].as_array().unwrap() {
        let images = match instruction["op"].as_str().unwrap() {
            "identity" => (0..4).collect(),
            "input" => generators[instruction["index"].as_u64().unwrap() as usize].clone(),
            "compose" => {
                let a = &values[instruction["left"].as_u64().unwrap() as usize];
                let b = &values[instruction["right"].as_u64().unwrap() as usize];
                a.iter().map(|&x| b[x]).collect()
            }
            "inverse" => {
                let a = &values[instruction["value"].as_u64().unwrap() as usize];
                let mut b = vec![0; 4];
                for (i, &v) in a.iter().enumerate() {
                    b[v] = i;
                }
                b
            }
            _ => panic!("unknown instruction"),
        };
        values.push(images);
    }
    assert_eq!(
        values[answer["input_slp"]["output"].as_u64().unwrap() as usize],
        vec![2, 1, 0, 3]
    );
    let absent = success(
        "factorize",
        json!({"degree":4,"generators":[[1,2,3,0]],"permutation":[1,0,2,3]}),
    );
    assert_eq!(absent["member"], false);
    assert!(absent["input_slp"].is_null());
}
#[test]
fn dr_analysis_profile_and_joint_use_the_caylex_backend() {
    for args in [
        vec!["dr", "analyse", "--probe", "A_", "--host", "Cl"],
        vec!["dr", "profile", "--probe", "A_", "--host", "Cl"],
        vec!["dr", "joint", "--probes", "Bo,Bw", "--host", "Cz"],
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_caylex"))
            .args(args)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let value: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(value["backend"], "caylex");
    }
}
