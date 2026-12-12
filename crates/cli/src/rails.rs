//! What a run says when it stops for a reason other than its verdict
//! (docs/infrastructure/cli-design.md §8): at a resource rail (exit 3,
//! `error[rail/cpu]`, `error[rail/memory]`), at a panic (exit 4,
//! `error[internal/panic]`), or at an interrupt (exit 130).
//!
//! The design proposed a supervisor process around the run. This is the
//! same report from inside the run, because the run's process id is
//! relied on: the limits tests read `/proc/<child>/limits`, the timings
//! test stops `child.id()` with `SIGSTOP` (which a supervisor could not pass
//! on), and the test runner and `scripts/*` signal the process they
//! started. So the process keeps its id, and:
//!
//! - the CPU limit's soft value is a margin under its hard one
//!   (`limits::CPU_MARGIN`), and `SIGXCPU`, which Linux sends at the soft
//!   one, is reported before the hard one's `SIGKILL`;
//! - an abort while an address-space limit is set is the memory rail: an
//!   allocation the limit refused is what aborts a Rust program, and the
//!   standard library has already said how large it was;
//! - `SIGINT` ends the run with 130, its record saying so.
//!
//! A signal handler may do almost nothing, so each one writes the signal's
//! number to a pipe and a watcher thread, blocked on the pipe from the
//! start, writes the report: on stderr (on stdout as events under
//! `--format json`), into the run's record, which it then finishes, and
//! then it ends the process with `_exit`. The aborting thread waits in its
//! handler meanwhile. Nothing here takes a lock another thread could be
//! holding forever: the report is written to the file descriptors
//! directly, and the running declaration is read with `try_lock`
//! (`heather_elab::stats::running`).
//!
//! Not covered: a `SIGKILL` (the hard CPU limit, the kernel's OOM killer, a
//! `kill -9`), which no process sees; the record then has no `end.json`.

use std::path::PathBuf;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicI32, AtomicU8, Ordering};

use heather_cli::args::json;

use crate::limits;

/// The pipe's write end, for the handlers; -1 before [`install`].
static PIPE: AtomicI32 = AtomicI32::new(-1);
/// Set once the watcher has begun ending the process.
static ENDING: AtomicBool = AtomicBool::new(false);
/// The running `check`'s format (`FORMAT_*`) and record, for the report.
static FORMAT: AtomicU8 = AtomicU8::new(FORMAT_HUMAN);
static RECORD: Mutex<Option<(PathBuf, String)>> = Mutex::new(None);

pub(crate) const FORMAT_HUMAN: u8 = 0;
pub(crate) const FORMAT_SHORT: u8 = 1;
pub(crate) const FORMAT_JSON: u8 = 2;

/// The exit codes (§8.1).
pub(crate) const EXIT_RAIL: u8 = 3;
pub(crate) const EXIT_INTERNAL: u8 = 4;
pub(crate) const EXIT_INTERRUPTED: u8 = 130;

/// Says which format the run prints in and which record it keeps, so a
/// report at a rail matches the rest of the run and is recorded with it.
pub(crate) fn set_run(format: u8, record: Option<(PathBuf, String)>) {
    FORMAT.store(format, Ordering::Relaxed);
    if let Ok(mut r) = RECORD.lock() {
        *r = record;
    }
}

/// Installs the handlers and starts the watcher, for every command but the
/// daemon's server, which has requests of its own to answer and no rail of
/// CPU or memory (`limits::LONG_LIVED`). Called once the process will not
/// execute itself again and has set its environment: from here on it has
/// a second thread.
#[cfg(unix)]
#[allow(unsafe_code)]
pub(crate) fn install(command: &str) {
    if command == "daemon" {
        return;
    }
    let mut fds = [-1i32; 2];
    // SAFETY: `fds` is a valid, writable array of two descriptors.
    if unsafe { libc::pipe2(fds.as_mut_ptr(), libc::O_CLOEXEC) } != 0 {
        return;
    }
    let read_end = fds[0];
    PIPE.store(fds[1], Ordering::Relaxed);
    // The watcher's own buffers, before any rail: once the address space is
    // spent, what it writes is formatted into memory it already has.
    let spawned = std::thread::Builder::new().name("heather-rails".into()).spawn(move || watch(read_end));
    if spawned.is_err() {
        return;
    }
    let mut signals = vec![libc::SIGXCPU, libc::SIGABRT];
    // `watch` stops at an interrupt too, with its record of the last check.
    signals.push(libc::SIGINT);
    for sig in signals {
        // SAFETY: a zeroed `sigaction` is a valid empty one; the handler is
        // an `extern "C" fn(c_int)` that only makes async-signal-safe calls.
        unsafe {
            let mut action: libc::sigaction = std::mem::zeroed();
            action.sa_sigaction = handler as *const () as libc::sighandler_t;
            action.sa_flags = libc::SA_RESTART;
            libc::sigemptyset(&mut action.sa_mask);
            libc::sigaction(sig, &action, std::ptr::null_mut());
        }
    }
}

#[cfg(not(unix))]
pub(crate) fn install(_: &str) {}

/// The handler of every signal here: tell the watcher, and for an abort,
/// wait for it to end the process (returning lets the abort go on).
#[cfg(unix)]
#[allow(unsafe_code)]
extern "C" fn handler(sig: libc::c_int) {
    if sig == libc::SIGABRT && !address_space_limited() {
        // An abort with no memory rail is not one: the default action, as
        // before.
        return;
    }
    let fd = PIPE.load(Ordering::Relaxed);
    if fd < 0 {
        return;
    }
    let byte = sig as u8;
    // SAFETY: `write` is async-signal-safe; `byte` lives across the call.
    unsafe { libc::write(fd, (&byte as *const u8).cast(), 1) };
    if sig == libc::SIGABRT {
        // Five seconds for the watcher to report and `_exit`; then the
        // abort goes on, as it would have.
        for _ in 0..50 {
            let pause = libc::timespec { tv_sec: 0, tv_nsec: 100_000_000 };
            // SAFETY: `nanosleep` is async-signal-safe; `pause` lives across it.
            unsafe { libc::nanosleep(&pause, std::ptr::null_mut()) };
        }
    }
}

/// Whether the process has an address-space limit (`getrlimit` is a plain
/// system call, safe in a handler).
#[cfg(unix)]
#[allow(unsafe_code)]
fn address_space_limited() -> bool {
    let mut now = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    // SAFETY: `now` is a valid, writable `rlimit` for the call's duration.
    let ok = unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut now) } == 0;
    ok && now.rlim_cur != libc::RLIM_INFINITY
}

#[cfg(unix)]
#[allow(unsafe_code)]
fn watch(fd: i32) {
    let mut report = String::with_capacity(16 * 1024);
    loop {
        let mut byte = 0u8;
        // SAFETY: `byte` is a valid, writable byte for the call's duration.
        let n = unsafe { libc::read(fd, (&mut byte as *mut u8).cast(), 1) };
        if n == 0 {
            return;
        }
        if n < 0 {
            if std::io::Error::last_os_error().kind() == std::io::ErrorKind::Interrupted {
                continue;
            }
            return;
        }
        if ENDING.swap(true, Ordering::SeqCst) {
            // Linux repeats `SIGXCPU` each second past the soft limit.
            continue;
        }
        let sig = byte as libc::c_int;
        let (code, exit) = match sig {
            libc::SIGXCPU => ("rail/cpu", EXIT_RAIL),
            libc::SIGABRT => ("rail/memory", EXIT_RAIL),
            _ => ("interrupted", EXIT_INTERRUPTED),
        };
        report.clear();
        stop(&mut report, code, exit);
        // SAFETY: `_exit` ends the process at once, as a rail would, with
        // nothing run that another thread's state could block.
        unsafe { libc::_exit(exit as libc::c_int) };
    }
}

/// Writes the report of a stop and finishes the record.
fn stop(out: &mut String, code: &str, exit: u8) {
    let running = heather_elab::stats::running();
    let record = RECORD.try_lock().ok().and_then(|r| r.clone());
    let (message, notes, helps) = match code {
        "rail/cpu" => cpu_report(running.as_deref()),
        "rail/memory" => memory_report(running.as_deref()),
        _ => (
            match &running {
                Some(item) => format!("interrupted while checking `{item}`"),
                None => "interrupted".to_string(),
            },
            Vec::new(),
            Vec::new(),
        ),
    };
    emit(out, code, exit, &message, &notes, &helps, record.as_ref());
}

/// The text of a stop, in the run's format, on its streams and in its
/// record, which it then finishes.
pub(crate) fn emit(
    out: &mut String,
    code: &str,
    exit: u8,
    message: &str,
    notes: &[String],
    helps: &[String],
    record: Option<&(PathBuf, String)>,
) {
    let format = FORMAT.load(Ordering::Relaxed);
    let is_diagnostic = code != "interrupted";
    let mut all_notes = notes.to_vec();
    if let Some((_, id)) = record {
        all_notes.push(format!("what the run reported before it stopped is in run {id}: `heather show run:{id}`"));
    }
    let event = is_diagnostic.then(|| {
        let mut rendered = format!("error[{code}]: {message}\n");
        for n in &all_notes {
            rendered.push_str(&format!("  = note: {n}\n"));
        }
        for h in helps {
            rendered.push_str(&format!("  = help: {h}\n"));
        }
        json::object(&[
            ("v", json::number(1)),
            ("event", json::string("diagnostic")),
            ("id", json::string("stop")),
            ("severity", json::string("error")),
            ("code", json::string(code)),
            ("message", json::string(message)),
            ("summary", json::string(message)),
            ("repeats", json::number(1)),
            ("rendered", json::string(&rendered)),
        ])
    });
    let end = json::object(&[
        ("v", json::number(1)),
        ("event", json::string("end")),
        ("status", json::string(if exit == EXIT_INTERRUPTED { "interrupted" } else { "stopped" })),
        ("exit", json::number(exit as usize)),
        ("code", json::string(code)),
        ("run", record.map_or_else(json::null, |(_, id)| json::string(id))),
    ]);
    out.clear();
    if format == FORMAT_JSON {
        if let Some(e) = &event {
            out.push_str(e);
            out.push('\n');
        }
        out.push_str(&end);
        out.push('\n');
        raw_write(1, out.as_bytes());
    } else {
        // A line of its own, whatever was being printed.
        out.push('\n');
        if is_diagnostic {
            out.push_str(&format!("error[{code}]: {message}\n"));
            for n in &all_notes {
                out.push_str(&format!("  = note: {n}\n"));
            }
            for h in helps {
                out.push_str(&format!("  = help: {h}\n"));
            }
            out.push_str(&format!("  = help: `heather explain {code}`\n"));
        } else {
            out.push_str(&format!("{message}\n"));
            for n in &all_notes {
                out.push_str(&format!("  = note: {n}\n"));
            }
        }
        raw_write(2, out.as_bytes());
    }
    if let Some((dir, _)) = record {
        use std::io::Write;
        if let Ok(mut f) = std::fs::OpenOptions::new().append(true).open(dir.join("events.jsonl")) {
            if let Some(e) = &event {
                let _ = writeln!(f, "{e}");
            }
            let _ = writeln!(f, "{end}");
        }
        heather_cli::runs::finish_at(dir, exit, Some(code));
    }
}

/// Writes all of `bytes` to a file descriptor, past any lock the standard
/// streams hold.
#[cfg(unix)]
#[allow(unsafe_code)]
fn raw_write(fd: i32, mut bytes: &[u8]) {
    while !bytes.is_empty() {
        // SAFETY: `bytes` is a valid slice for the call's duration.
        let n = unsafe { libc::write(fd, bytes.as_ptr().cast(), bytes.len()) };
        if n <= 0 {
            if n < 0 && std::io::Error::last_os_error().kind() == std::io::ErrorKind::Interrupted {
                continue;
            }
            return;
        }
        bytes = &bytes[n as usize..];
    }
}

#[cfg(not(unix))]
fn raw_write(fd: i32, bytes: &[u8]) {
    use std::io::Write;
    let _ = if fd == 1 { std::io::stdout().write_all(bytes) } else { std::io::stderr().write_all(bytes) };
}

/// Where the limits came from, as a reader would look for them.
fn source() -> (Option<limits::Limits>, String) {
    match limits::chosen() {
        Some((l, s)) => (
            Some(*l),
            limits::describe_source(s),
        ),
        None => (None, "set before heather started".to_string()),
    }
}

fn cpu_report(running: Option<&str>) -> (String, Vec<String>, Vec<String>) {
    let (chosen, from) = source();
    let hard = chosen.and_then(|l| l.cpu).or_else(|| rlimit(libc::RLIMIT_CPU).map(|(_, h)| h));
    let at = match hard {
        Some(h) => format!("{h} CPU-s, {from}"),
        None => from,
    };
    let message = match running {
        Some(item) => format!("stopped at the CPU rail ({at}) while checking `{item}`"),
        None => format!("stopped at the CPU rail ({at})"),
    };
    let mut helps = Vec::new();
    if let Some(h) = hard {
        let more = limits::Limits { cpu: Some(h.saturating_mul(5).max(60)), ..chosen.unwrap_or_default() };
        helps.push(format!("if this is expected to be slow: `--limits {}`", more.spec()));
    }
    helps.push("`--timings <file.tsv>` names every declaration's cost, and the one running at a stop".into());
    (message, Vec::new(), helps)
}

fn memory_report(running: Option<&str>) -> (String, Vec<String>, Vec<String>) {
    let (chosen, from) = source();
    let limit = chosen.and_then(|l| l.memory).or_else(|| rlimit(libc::RLIMIT_AS).map(|(s, _)| s));
    let at = match limit {
        Some(m) => format!("{} of address space, {from}", gib(m)),
        None => from,
    };
    let message = match running {
        Some(item) => format!("stopped at the memory rail ({at}) while checking `{item}`"),
        None => format!("stopped at the memory rail ({at})"),
    };
    let mut notes = vec!["an allocation the limit refused aborted the run; the line above says how large it was".to_string()];
    if let Some(used) = address_space_in_use() {
        notes.push(format!("address space in use at the stop: {}", gib(used)));
    }
    let mut helps = Vec::new();
    if let Some(m) = limit {
        let more = limits::Limits { memory: Some((m >> 30).saturating_mul(2).max(4) << 30), ..chosen.unwrap_or_default() };
        helps.push(format!("if this is expected to be large: `--limits {}`", more.spec()));
    }
    (message, notes, helps)
}

fn gib(bytes: u64) -> String {
    format!("{:.1} GiB", bytes as f64 / (1u64 << 30) as f64)
}

/// `(soft, hard)` of a limit that is set.
#[cfg(unix)]
#[allow(unsafe_code)]
fn rlimit(resource: limits::RlimitResource) -> Option<(u64, u64)> {
    let mut now = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    // SAFETY: `now` is a valid, writable `rlimit` for the call's duration.
    if unsafe { libc::getrlimit(resource, &mut now) } != 0 || now.rlim_max == libc::RLIM_INFINITY {
        return None;
    }
    Some((now.rlim_cur as u64, now.rlim_max as u64))
}

/// `VmSize` of `/proc/self/status`, in bytes.
fn address_space_in_use() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = status.lines().find(|l| l.starts_with("VmSize:"))?;
    let kb: u64 = line.split_whitespace().nth(1)?.parse().ok()?;
    Some(kb * 1024)
}

/// Exit code of a run whose reader closed its stdout (`| head`): what a
/// shell reports for a process `SIGPIPE` ended.
const EXIT_PIPE: u8 = 128 + 13;

/// `println!` panics when the reader of stdout has gone, which is no bug:
/// `heather show run:last | head` read what it wanted. Such a panic prints
/// nothing, and `panicked` ends the run with `EXIT_PIPE`. Every other
/// panic is printed as the standard library would.
pub(crate) fn quiet_broken_pipe() {
    let default = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        let what = info
            .payload()
            .downcast_ref::<&str>()
            .map(|s| s.to_string())
            .or_else(|| info.payload().downcast_ref::<String>().cloned())
            .unwrap_or_default();
        if !broken_pipe(&what) {
            default(info);
        }
    }));
}

fn broken_pipe(what: &str) -> bool {
    what.starts_with("failed printing to stdout") && what.contains("Broken pipe")
}

/// A panic that reached `main`: the standard library has printed it; this
/// says what it is and what to do, records it, and gives exit 4.
pub(crate) fn panicked(payload: &(dyn std::any::Any + Send)) -> std::process::ExitCode {
    let what = payload
        .downcast_ref::<&str>()
        .map(|s| s.to_string())
        .or_else(|| payload.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "a panic".to_string());
    if broken_pipe(&what) {
        return std::process::ExitCode::from(EXIT_PIPE);
    }
    let first = what.lines().next().unwrap_or("").to_string();
    let record = RECORD.lock().ok().and_then(|r| r.clone());
    let mut out = String::new();
    // Under an address-space limit, a thread whose stack could not be
    // mapped (`EAGAIN`, `ENOMEM`) is the memory rail reached by another
    // road, not a bug.
    let refused = ["code: 11,", "code: 12,", "Resource temporarily unavailable", "Cannot allocate memory"];
    if address_space_limited() && refused.iter().any(|r| what.contains(r)) {
        let (message, mut notes, helps) = memory_report(heather_elab::stats::running().as_deref());
        notes[0] = format!("the limit refused the memory for a new thread: {first}");
        emit(&mut out, "rail/memory", EXIT_RAIL, &message, &notes, &helps, record.as_ref());
        return std::process::ExitCode::from(EXIT_RAIL);
    }
    emit(
        &mut out,
        "internal/panic",
        EXIT_INTERNAL,
        &format!("heather panicked: {first}"),
        &["this is a bug in heather, not in what it was checking; verdicts printed before it stand, and nothing after it was checked".into()],
        &["please file it with the command line and the panic above; `RUST_BACKTRACE=1` adds the backtrace".into()],
        record.as_ref(),
    );
    std::process::ExitCode::from(EXIT_INTERNAL)
}
