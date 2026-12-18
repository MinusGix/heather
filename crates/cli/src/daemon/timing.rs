//! Opt-in request timing. Measure the worker's wall time, including the
//! initial voucher probe, separately from time waiting for a worker. A
//! request may change threads between the two. Only the active worker
//! installs the request in its thread-local slot. Native phases leave a
//! separate event trail even if the final request summary never runs.

use std::cell::RefCell;
use std::fs::{File, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

thread_local! {
    static ACTIVE: RefCell<Option<Box<Request>>> = const { RefCell::new(None) };
}

pub(crate) fn miss(reason: &'static str) {
    ACTIVE.with_borrow_mut(|slot| {
        if let Some(d) = slot {
            d.miss.get_or_insert(reason);
        }
    });
}

/// The guard measures inclusive wall time on the calling thread. No clock
/// reads or allocation on the ordinary path.
pub(crate) fn phase(name: &'static str) -> Option<Phase> {
    start(name, None)
}

// Only the event stream gets per-module detail. Keep the request summary
// bounded even for a cold load of the whole compiler.
pub(crate) fn import_phase(name: &'static str, module: &str) -> Option<Phase> {
    start(name, Some(module))
}

fn start(name: &'static str, module: Option<&str>) -> Option<Phase> {
    ACTIVE.with_borrow_mut(|slot| {
        let t = slot.as_mut()?;
        t.next_phase += 1;
        let module = module.map(|m| m.replace(['\t', '\n', '\r'], " "));
        let phase = Phase { name, module, id: t.next_phase, start: Instant::now() };
        t.event(&phase, phase.start, "start");
        Some(phase)
    })
}

pub(crate) struct Phase {
    name: &'static str,
    module: Option<String>,
    id: usize,
    start: Instant,
}

impl Drop for Phase {
    fn drop(&mut self) {
        let end = Instant::now();
        let elapsed = end.duration_since(self.start);
        ACTIVE.with_borrow_mut(|slot| {
            let Some(d) = slot else { return };
            d.event(self, end, "finish");
            if self.module.is_some() { return; }
            if let Some((_, total)) = d.phases.iter_mut().find(|(name, _)| *name == self.name) {
                *total += elapsed;
            } else {
                d.phases.push((self.name, elapsed));
            }
        });
    }
}

const HEADER: &str = "started_unix_us\tpid\tcommand\tsource\titem\troute\tmiss\tstatus\tqueue_us\tprobe_us\twork_us\tphases_us\n";

const PHASE_HEADER: &str = "started_unix_us\tpid\tcommand\tsource\titem\trequest_id\tphase_id\tphase\tevent\trequest_us\tphase_us\tmodule\n";

fn open(path: &Path, header: &str) -> Option<Mutex<File>> {
    let create = || -> std::io::Result<_> {
        let mut file = OpenOptions::new().create(true).append(true).open(path)?;
        // Parallel standalone commands can create the same file.
        if file.metadata()?.len() == 0 {
            file.lock()?;
            if file.metadata()?.len() == 0 {
                file.write_all(header.as_bytes())?;
            }
            file.unlock()?;
        }
        Ok(Mutex::new(file))
    };
    create().map_err(|e| eprintln!("daemon timings: {path:?}: {e}")).ok()
}

fn append(file: &Mutex<File>, line: String) {
    // One unbuffered append per event. The process can be killed without
    // unwinding guards, flushing a writer or returning to the worker.
    let mut file = file.lock().unwrap_or_else(|e| e.into_inner());
    if let Err(e) = file.write_all(line.as_bytes()) {
        eprintln!("daemon timings: {e}");
    }
}

struct Log {
    summary: Mutex<File>,
    phase_path: PathBuf,
    phases: OnceLock<Option<Mutex<File>>>,
}

fn log() -> Option<&'static Log> {
    static LOG: OnceLock<Option<Log>> = OnceLock::new();
    LOG.get_or_init(|| {
        let path = PathBuf::from(std::env::var_os("HEATHER_DAEMON_TIMINGS").filter(|s| !s.is_empty())?);
        Some(Log {
            summary: open(&path, HEADER)?,
            phase_path: path.with_extension("phases.tsv"),
            phases: OnceLock::new(),
        })
    }).as_ref()
}

// Use the same option arities as the daemon client. Never record --arg
// values or the rest of the command line in the shared timing file.
fn labels(command: &str, args: &[String]) -> (String, String) {
    let mut words = args.iter();
    let mut positional = std::iter::from_fn(|| {
        while let Some(word) = words.next() {
            if word == "--" { break; }
            if !word.starts_with('-') { return Some(word.replace(['\t', '\n', '\r'], " ")); }
            if heather_cli::args::takes_value(command, word) { words.next(); }
        }
        None
    }).fuse();
    let source = positional.next().unwrap_or_default();
    let item = if matches!(command, "compile-owned" | "compile-x86" | "reflect" | "write-elf") {
        positional.next().unwrap_or_default()
    } else {
        String::new()
    };
    (source, item)
}

pub(super) struct Request {
    log: &'static Log,
    prefix: String,
    id: usize,
    next_phase: usize,
    started: Instant,
    queued: Instant,
    queue: Duration,
    probe: Duration,
    work: Duration,
    miss: Option<&'static str>,
    phases: Vec<(&'static str, Duration)>,
}

impl Request {
    fn new(command: &'static str, args: &[String]) -> Option<Box<Self>> {
        static NEXT: AtomicUsize = AtomicUsize::new(1);
        let log = log()?;
        let (source, item) = labels(command, args);
        let started = SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default().as_micros();
        let prefix = format!("{started}\t{}\t{command}\t{source}\t{item}", std::process::id());
        let now = Instant::now();
        Some(Box::new(Self {
            log, prefix, id: NEXT.fetch_add(1, Ordering::Relaxed), next_phase: 0,
            started: now, queued: now, queue: Duration::ZERO, probe: Duration::ZERO,
            work: Duration::ZERO, miss: None, phases: Vec::new(),
        }))
    }

    fn event(&self, phase: &Phase, now: Instant, event: &str) {
        let log = self.log;
        let Some(file) = log.phases.get_or_init(|| open(&log.phase_path, PHASE_HEADER)) else { return };
        append(file, format!("{}\t{}\t{}\t{}\t{event}\t{}\t{}\t{}\n",
            self.prefix, self.id, phase.id, phase.name, now.duration_since(self.started).as_micros(),
            now.duration_since(phase.start).as_micros(), phase.module.as_deref().unwrap_or("")));
    }

    pub(super) fn daemon(req: u8, args: &[String]) -> Option<Box<Self>> {
        let command = match req {
            super::REQ_CHECK => "check",
            super::REQ_COMPILE_OWNED => "compile-owned",
            super::REQ_COMPILE_X86 => "compile-x86",
            super::REQ_WRITE_ELF => "write-elf",
            super::REQ_REFLECT => "reflect",
            super::REQ_EVAL => "eval",
            _ => return None,
        };
        Self::new(command, args)
    }

    pub(super) fn finish(self, route: &str, success: bool) {
        let phases = self.phases.iter()
            .map(|(name, d)| format!("{name}={}", d.as_micros()))
            .collect::<Vec<_>>().join(",");
        append(&self.log.summary, format!("{}\t{route}\t{}\t{}\t{}\t{}\t{}\t{phases}\n",
            self.prefix, self.miss.unwrap_or(""), if success { "ok" } else { "error" },
            self.queue.as_micros(), self.probe.as_micros(), self.work.as_micros()));
    }
}

/// Both worker pools catch compiler panics inside `run` before returning.
pub(super) fn measure<T>(trace: &mut Option<Box<Request>>, probe: bool, run: impl FnOnce() -> T) -> T {
    let Some(mut t) = trace.take() else { return run() };
    let start = Instant::now();
    t.queue += start.duration_since(t.queued);
    let prior = ACTIVE.replace(Some(t));
    let result = run();
    *trace = ACTIVE.replace(prior);
    if let Some(t) = trace {
        t.queued = Instant::now();
        let elapsed = t.queued.duration_since(start);
        if probe { t.probe += elapsed; } else { t.work += elapsed; }
    }
    result
}

pub(crate) fn run_local(args: Vec<String>, run: impl FnOnce(Vec<String>) -> ExitCode) -> ExitCode {
    let mut trace = match args.split_first() {
        Some((cmd, rest)) => match cmd.as_str() {
            "compile-owned" => Request::new("compile-owned", rest),
            "compile-x86" => Request::new("compile-x86", rest),
            "write-elf" => Request::new("write-elf", rest),
            "reflect" => Request::new("reflect", rest),
            "eval" => Request::new("eval", rest),
            "check" => Request::new("check", rest),
            _ => None,
        },
        None => None,
    };
    let code = measure(&mut trace, false, || run(args));
    if let Some(mut t) = trace {
        t.queue = Duration::ZERO;
        t.finish("local", code == ExitCode::SUCCESS);
    }
    code
}
