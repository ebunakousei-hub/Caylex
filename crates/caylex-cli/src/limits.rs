//! A supervisor owns the wall deadline and releases stdout only after success.
use crate::Result;
use caylex_core::{ResourceLimits, ResourceScope};
use serde_json::Value;
use std::{
    io::{Read, Write},
    process::{Command, Stdio},
    time::{Duration, Instant},
};

const WORKER: &str = "CAYLEX_LIMITED_WORKER";
const DIRECT: &str = "CAYLEX_DIRECT_REQUEST";
const TIME: &str = "CAYLEX_WORKER_TIME_MS";
const MEMORY: &str = "CAYLEX_WORKER_MEMORY_BYTES";
/// A raw byte cap applies before UTF-8 validation and JSON allocation.
pub const MAX_JSON_INPUT_BYTES: usize = 8 * 1024 * 1024;

pub fn json_envelope(mut limits: ResourceLimits) -> ResourceLimits {
    limits.time_limit_ms.get_or_insert(30_000);
    // Do not implicitly request an unsupported hard-memory backend on other
    // platforms. Explicit memory requests still fail closed there.
    if cfg!(windows) {
        limits.memory_limit_bytes.get_or_insert(256 * 1024 * 1024);
    }
    limits
}

pub fn read_json_input(mut reader: impl Read) -> Result<Vec<u8>> {
    let mut input = Vec::new();
    (&mut reader)
        .take((MAX_JSON_INPUT_BYTES + 1) as u64)
        .read_to_end(&mut input)?;
    if input.len() > MAX_JSON_INPUT_BYTES {
        return Err(format!("JSON input exceeds {MAX_JSON_INPUT_BYTES} byte limit").into());
    }
    Ok(input)
}

pub fn flags(args: &mut Vec<String>) -> Result<ResourceLimits> {
    let mut limits = ResourceLimits::default();
    let mut i = 0;
    while i < args.len() {
        let is_time = args[i] == "--time-limit-ms";
        if !is_time && args[i] != "--memory-limit-bytes" {
            i += 1;
            continue;
        }
        let value = args
            .get(i + 1)
            .ok_or("missing resource limit value")?
            .parse::<u64>()?;
        if is_time {
            if limits.time_limit_ms.replace(value).is_some() {
                return Err("duplicate time limit".into());
            }
        } else if limits
            .memory_limit_bytes
            .replace(usize::try_from(value)?)
            .is_some()
        {
            return Err("duplicate memory limit".into());
        }
        args.drain(i..i + 2);
    }
    Ok(limits)
}
pub fn enabled(limits: ResourceLimits) -> bool {
    limits.time_limit_ms.is_some() || limits.memory_limit_bytes.is_some()
}
pub fn is_worker() -> bool {
    std::env::var_os(WORKER).is_some()
}

pub fn worker_scope() -> Result<Option<ResourceScope>> {
    if !is_worker() {
        return Ok(None);
    }
    let limits = ResourceLimits {
        time_limit_ms: std::env::var(TIME).ok().map(|v| v.parse()).transpose()?,
        memory_limit_bytes: std::env::var(MEMORY).ok().map(|v| v.parse()).transpose()?,
    };
    let scope = ResourceScope::enter(limits)?;
    #[cfg(windows)]
    caylex_resource::install_worker_job(limits.memory_limit_bytes)?;
    #[cfg(not(windows))]
    if let Some(bytes) = limits.memory_limit_bytes {
        caylex_resource::install_worker_memory_limit(bytes)?;
    }
    Ok(Some(scope))
}

fn bounded_read(mut reader: impl Read, limit: usize) -> std::io::Result<Vec<u8>> {
    let mut output = Vec::new();
    (&mut reader)
        .take(limit.saturating_add(1) as u64)
        .read_to_end(&mut output)?;
    if output.len() > limit {
        return Err(std::io::Error::other(
            "worker output exceeds supervisor buffer limit",
        ));
    }
    Ok(output)
}

pub fn supervise(
    args: &[String],
    limits: ResourceLimits,
    input: Option<String>,
    direct: bool,
) -> Result<Vec<u8>> {
    let start = Instant::now();
    if limits.time_limit_ms == Some(0) {
        return Err("wall time limit 0ms reached; no complete result".into());
    }
    let mut command = Command::new(std::env::current_exe()?);
    command
        .args(args)
        .env(WORKER, "1")
        .env_remove(TIME)
        .env_remove(MEMORY)
        .env_remove(DIRECT)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(ms) = limits.time_limit_ms {
        command.env(TIME, ms.to_string());
    }
    if let Some(bytes) = limits.memory_limit_bytes {
        command.env(MEMORY, bytes.to_string());
    }
    if direct {
        command.env(DIRECT, "1");
    }
    command.stdin(if input.is_some() {
        Stdio::piped()
    } else {
        Stdio::inherit()
    });
    let mut child = command.spawn()?;
    let writer = input.map(|input| {
        let mut stdin = child.stdin.take().unwrap();
        std::thread::spawn(move || stdin.write_all(input.as_bytes()))
    });
    let stdout = child.stdout.take().unwrap();
    let stderr = child.stderr.take().unwrap();
    let cap = limits.memory_limit_bytes.unwrap_or(256 * 1024 * 1024);
    let output = std::thread::spawn(move || bounded_read(stdout, cap));
    let diagnostic = std::thread::spawn(move || bounded_read(stderr, 64 * 1024));
    let mut timed_out = false;
    let status = loop {
        if limits
            .time_limit_ms
            .is_some_and(|ms| start.elapsed() >= Duration::from_millis(ms))
        {
            timed_out = true;
            let _ = child.kill();
            break child.wait()?;
        }
        if let Some(status) = child.try_wait()? {
            break status;
        }
        std::thread::sleep(Duration::from_millis(1));
    };
    let output = output.join().map_err(|_| "stdout reader failed")?;
    let diagnostic = diagnostic.join().map_err(|_| "stderr reader failed")?;
    if let Some(writer) = writer {
        let _ = writer.join();
    }
    // Pipe draining and reader scheduling also consume the command budget.
    timed_out |= limits
        .time_limit_ms
        .is_some_and(|ms| start.elapsed() >= Duration::from_millis(ms));
    if timed_out {
        return Err(format!(
            "wall time limit {}ms reached; no complete result",
            limits.time_limit_ms.unwrap()
        )
        .into());
    }
    if !status.success() {
        let message = diagnostic
            .map(|v| String::from_utf8_lossy(&v).into_owned())
            .unwrap_or_default();
        return Err(
            format!("limited worker failed ({status}); no complete result: {message}").into(),
        );
    }
    Ok(output?)
}

pub fn request(
    command: &str,
    handler: fn(&Value) -> Result<Value>,
    request: &Value,
) -> Result<Value> {
    let parse = |key: &str| -> Result<Option<u64>> {
        request
            .get(key)
            .map(|v| {
                v.as_u64()
                    .ok_or_else(|| format!("{key} must be a nonnegative integer").into())
            })
            .transpose()
    };
    let limits = ResourceLimits {
        time_limit_ms: parse("time_limit_ms")?,
        memory_limit_bytes: parse("memory_limit_bytes")?
            .map(usize::try_from)
            .transpose()?,
    };
    if enabled(limits) && std::env::var_os(DIRECT).is_none() {
        let output = supervise(
            &[command.to_owned(), "-".to_owned()],
            limits,
            Some(serde_json::to_string(request)?),
            true,
        )?;
        return Ok(serde_json::from_slice(&output)?);
    }
    let scope = ResourceScope::enter(limits)?;
    let mut value = handler(request)?;
    caylex_core::resources::checkpoint()?;
    if enabled(limits) {
        let memory = caylex_resource::process_memory()?;
        value["resources"] = serde_json::json!({"elapsed_ns":scope.elapsed_ns(),
            "process_memory_bytes":memory.current_bytes,"peak_process_memory_bytes":memory.peak_bytes,
            "memory_metric":if cfg!(windows) {"private_commit"} else {"resident_set"},"supervised":is_worker()});
    }
    Ok(value)
}
