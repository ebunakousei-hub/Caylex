//! Safe resource boundary. OS FFI is confined to the Windows implementation.
use std::io;
use std::sync::atomic::{AtomicUsize, Ordering};
static ENFORCED_MEMORY_BYTES: AtomicUsize = AtomicUsize::new(0);
/// A successfully installed OS ceiling; zero is reserved for "not installed".
pub fn enforced_worker_memory_limit() -> Option<usize> {
    match ENFORCED_MEMORY_BYTES.load(Ordering::Relaxed) {
        0 => None,
        bytes => Some(bytes),
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct ProcessMemory {
    /// Private committed memory on Windows; anonymous+file RSS on Linux.
    pub current_bytes: usize,
    pub peak_bytes: usize,
}

#[cfg(windows)]
#[allow(unsafe_code)]
mod platform {
    use super::*;
    use std::mem::{size_of, zeroed};
    use std::ptr::null;
    use windows_sys::Win32::{
        Foundation::CloseHandle,
        System::{
            JobObjects::{
                AssignProcessToJobObject, CreateJobObjectW, JOB_OBJECT_LIMIT_JOB_MEMORY,
                JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE, JOB_OBJECT_LIMIT_PROCESS_MEMORY,
                JOBOBJECT_EXTENDED_LIMIT_INFORMATION, JobObjectExtendedLimitInformation,
                SetInformationJobObject,
            },
            ProcessStatus::{K32GetProcessMemoryInfo, PROCESS_MEMORY_COUNTERS_EX},
            Threading::GetCurrentProcess,
        },
    };

    pub fn process_memory() -> io::Result<ProcessMemory> {
        // SAFETY: zero is valid initialization for the output-only POD; the
        // documented EX size and a writable aligned buffer are passed to Win32.
        unsafe {
            let mut counters: PROCESS_MEMORY_COUNTERS_EX = zeroed();
            counters.cb = size_of::<PROCESS_MEMORY_COUNTERS_EX>() as u32;
            if K32GetProcessMemoryInfo(
                GetCurrentProcess(),
                (&mut counters as *mut PROCESS_MEMORY_COUNTERS_EX).cast(),
                counters.cb,
            ) == 0
            {
                return Err(io::Error::last_os_error());
            }
            Ok(ProcessMemory {
                current_bytes: counters.PrivateUsage,
                peak_bytes: counters.PeakPagefileUsage,
            })
        }
    }

    /// Only call in an isolated CLI worker. The kernel owns enforcement; its
    /// handle intentionally lives until process exit, killing worker descendants.
    pub fn install_worker_memory_limit(bytes: usize) -> io::Result<()> {
        install_worker_job(Some(bytes))
    }
    pub fn install_worker_job(bytes: Option<usize>) -> io::Result<()> {
        if bytes.is_some_and(|bytes| process_memory().map_or(true, |m| m.current_bytes > bytes)) {
            return Err(io::Error::other(
                "process memory limit is below the worker baseline",
            ));
        }
        // SAFETY: create an unnamed job with default security. All pointers
        // reference correctly sized initialized POD values. Every failing path
        // closes the owned job handle; success retains it for process lifetime.
        unsafe {
            let job = CreateJobObjectW(null(), null());
            if job.is_null() {
                return Err(io::Error::last_os_error());
            }
            let mut limits: JOBOBJECT_EXTENDED_LIMIT_INFORMATION = zeroed();
            limits.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
                | if bytes.is_some() {
                    JOB_OBJECT_LIMIT_PROCESS_MEMORY | JOB_OBJECT_LIMIT_JOB_MEMORY
                } else {
                    0
                };
            limits.ProcessMemoryLimit = bytes.unwrap_or(0);
            limits.JobMemoryLimit = bytes.unwrap_or(0);
            let ok = SetInformationJobObject(
                job,
                JobObjectExtendedLimitInformation,
                (&limits as *const JOBOBJECT_EXTENDED_LIMIT_INFORMATION).cast(),
                size_of::<JOBOBJECT_EXTENDED_LIMIT_INFORMATION>() as u32,
            ) != 0
                && AssignProcessToJobObject(job, GetCurrentProcess()) != 0;
            if !ok {
                let error = io::Error::last_os_error();
                CloseHandle(job);
                return Err(error);
            }
            if let Some(bytes) = bytes {
                let mut previous = ENFORCED_MEMORY_BYTES.load(Ordering::Relaxed);
                loop {
                    let next = if previous == 0 {
                        bytes
                    } else {
                        previous.min(bytes)
                    };
                    match ENFORCED_MEMORY_BYTES.compare_exchange_weak(
                        previous,
                        next,
                        Ordering::Relaxed,
                        Ordering::Relaxed,
                    ) {
                        Ok(_) => break,
                        Err(actual) => previous = actual,
                    }
                }
            }
            Ok(())
        }
    }
}

#[cfg(target_os = "linux")]
mod platform {
    use super::*;
    pub fn process_memory() -> io::Result<ProcessMemory> {
        let text = std::fs::read_to_string("/proc/self/status")?;
        let get = |name: &str| -> io::Result<usize> {
            text.lines()
                .find_map(|line| line.strip_prefix(name))
                .and_then(|line| line.split_whitespace().next())
                .and_then(|number| number.parse::<usize>().ok())
                .and_then(|kb| kb.checked_mul(1024))
                .ok_or_else(|| io::Error::other("missing process memory counter"))
        };
        Ok(ProcessMemory {
            current_bytes: get("VmRSS:")?,
            peak_bytes: get("VmHWM:")?,
        })
    }
    pub fn install_worker_memory_limit(_: usize) -> io::Result<()> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "hard process memory limits require the Windows Job Object backend",
        ))
    }
}

#[cfg(not(any(windows, target_os = "linux")))]
mod platform {
    use super::*;
    pub fn process_memory() -> io::Result<ProcessMemory> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "process memory counters unavailable",
        ))
    }
    pub fn install_worker_memory_limit(_: usize) -> io::Result<()> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "hard process memory limits unavailable",
        ))
    }
}

pub use platform::{install_worker_memory_limit, process_memory};

#[cfg(windows)]
pub use platform::install_worker_job;
