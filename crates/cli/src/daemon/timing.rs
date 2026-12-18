//! Opt-in request timing. Measure the worker's wall time, including the
//! initial voucher probe, separately from time waiting for a worker. A
//! request may change threads between the two. Only the active worker
//! installs the request's phase totals in its thread-local slot.

use std::cell::RefCell;
use std::fs::{File, OpenOptions};
use std::io::Write;
use std::process::ExitCode;
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

#[derive(Default)]
struct Detail {
    miss: Option<&'static str>,
    phases: Vec<(&'static str, Duration)>,
}

thread_local! {
    static ACTIVE: RefCell<Option<Detail>> = const { RefCell::new(None) };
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
    ACTIVE.with_borrow(|slot| slot.as_ref().map(|_| Phase(name, Instant::now())))
}

pub(crate) struct Phase(&'static str, Instant);

impl Drop for Phase {
    fn drop(&mut self) {
        let elapsed = self.1.elapsed();
        ACTIVE.with_borrow_mut(|slot| {
            let Some(d) = slot else { return };
            if let Some((_, total)) = d.phases.iter_mut().find(|(name, _)| *name == self.0) {
                *total += elapsed;
            } else {
                d.phases.push((self.0, elapsed));
            }
        });
    }
}

const HEADER: &str = "started_unix_us\tpid\tcommand\tsource\titem\troute\tmiss\tstatus\tqueue_us\tprobe_us\twork_us\tphases_us\n";

fn log() -> Option<&'static Mutex<File>> {
    static LOG: OnceLock<Option<Mutex<File>>> = OnceLock::new();
    LOG.get_or_init(|| {
        let path = std::env::var_os("HEATHER_DAEMON_TIMINGS").filter(|s| !s.is_empty())?;
        let open = || -> std::io::Result<_> {
            let mut file = OpenOptions::new().create(true).append(true).open(&path)?;
            // Parallel standalone commands can create the same file.
            if file.metadata()?.len() == 0 {
                file.lock()?;
                if file.metadata()?.len() == 0 {
                    file.write_all(HEADER.as_bytes())?;
                }
                file.unlock()?;
            }
            Ok(Mutex::new(file))
        };
        open().map_err(|e| eprintln!("daemon timings: {path:?}: {e}")).ok()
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
    file: &'static Mutex<File>,
    started: SystemTime,
    command: &'static str,
    source: String,
    item: String,
    queued: Instant,
    queue: Duration,
    probe: Duration,
    work: Duration,
    detail: Detail,
}

impl Request {
    fn new(command: &'static str, args: &[String]) -> Option<Box<Self>> {
        let file = log()?;
        let (source, item) = labels(command, args);
        Some(Box::new(Self {
            file, started: SystemTime::now(), command, source, item,
            queued: Instant::now(), queue: Duration::ZERO, probe: Duration::ZERO,
            work: Duration::ZERO, detail: Detail::default(),
        }))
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
        let phases = self.detail.phases.iter()
            .map(|(name, d)| format!("{name}={}", d.as_micros()))
            .collect::<Vec<_>>().join(",");
        let line = format!("{}\t{}\t{}\t{}\t{}\t{route}\t{}\t{}\t{}\t{}\t{}\t{phases}\n",
            self.started.duration_since(UNIX_EPOCH).unwrap_or_default().as_micros(),
            std::process::id(), self.command, self.source, self.item,
            self.detail.miss.unwrap_or(""), if success { "ok" } else { "error" },
            self.queue.as_micros(), self.probe.as_micros(), self.work.as_micros());
        let mut file = self.file.lock().unwrap_or_else(|e| e.into_inner());
        if let Err(e) = file.write_all(line.as_bytes()) {
            eprintln!("daemon timings: {e}");
        }
    }
}

/// Both worker pools catch compiler panics inside `run` before returning.
pub(super) fn measure<T>(trace: &mut Option<Box<Request>>, probe: bool, run: impl FnOnce() -> T) -> T {
    let Some(t) = trace else { return run() };
    let start = Instant::now();
    t.queue += start.duration_since(t.queued);
    ACTIVE.set(Some(std::mem::take(&mut t.detail)));
    let result = run();
    t.detail = ACTIVE.take().unwrap_or_default();
    t.queued = Instant::now();
    let elapsed = t.queued.duration_since(start);
    if probe { t.probe += elapsed; } else { t.work += elapsed; }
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
