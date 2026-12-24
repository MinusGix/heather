#![forbid(unsafe_code)]
//! Where a run of Heather spends its time.
//!
//! Work is a list of jobs, such as checking one module. Within a job, phases
//! nest: the time of a phase is its own, without the phases inside it, so the
//! phases of a job add up to the job. Nothing is recorded, and a phase costs
//! one load, until [start] is called.
//!
//! Put a phase around work that takes microseconds or more. Reading the clock
//! twice takes about 50 ns.
//!
//! One declaration can be watched more closely. See [watch].
mod watch;
pub use watch::{Opened, Outcome, Span, SpanGuard, Tree, annotate, opened, rechecks, span, watch, watched};
use std::{cell::RefCell, fmt::Write, sync::{Mutex, OnceLock, atomic::{AtomicBool, Ordering}}, time::Instant};

static ON: AtomicBool = AtomicBool::new(false);
static ORIGIN: OnceLock<Instant> = OnceLock::new();
static JOBS: Mutex<Vec<Job>> = Mutex::new(vec![]);
thread_local! { static CURRENT: RefCell<Vec<Running>> = const { RefCell::new(vec![]) } }

/// Times are in nanoseconds, and `start` and `end` count from [start].
#[derive(Clone, Debug, Default)]
pub struct Job {
    pub kind: &'static str,
    pub name: String,
    pub start: u64,
    pub end: u64,
    pub phases: Vec<Phase>,
    /// Each declaration that was elaborated.
    pub declarations: Vec<Declaration>,
    /// What the watched declaration did, once for each time it was elaborated.
    /// Threads that share a module each check what a theorem states, and one of
    /// them proves it.
    pub trees: Vec<Tree>,
}
#[derive(Clone, Debug, Default)]
pub struct Declaration {
    pub name: String,
    pub time: u64,
    /// How much of the time the kernel took.
    pub kernel: u64,
    /// Steps of the elaborator and of the kernel. They don't depend on the machine.
    pub steps: (u64, u64),
}
#[derive(Clone, Debug)]
pub struct Phase {
    pub name: &'static str,
    /// Which one of many, such as a tactic. Usually empty.
    pub detail: String,
    pub count: u64,
    /// Time in this phase but in none inside it.
    pub own: u64,
    /// Time with the phases inside. A phase within itself counts once.
    pub total: u64,
}
struct Running { job: Job, open: Vec<Open> }
struct Open { phase: usize, start: u64, inside: u64, span: Option<SpanGuard> }

/// The phase in which [declaration] counts the kernel's part.
pub const KERNEL: &str = "kernel";
/// What a job does outside of every phase.
pub const REST: &str = "other";

pub fn start() {
    ORIGIN.get_or_init(Instant::now);
    ON.store(true, Ordering::Relaxed);
}
pub fn on() -> bool { ON.load(Ordering::Relaxed) }
/// All jobs that ended since the last call, in the order they started.
pub fn take() -> Vec<Job> {
    let mut jobs = std::mem::take(&mut *JOBS.lock().unwrap());
    jobs.sort_by(|a, b| (a.start, &a.name).cmp(&(b.start, &b.name)));
    jobs
}
fn now() -> u64 { ORIGIN.get().map_or(0, |t| t.elapsed().as_nanos() as u64) }

#[must_use]
pub struct JobGuard(bool);
/// Begin a job on this thread. One inside another is a job of its own.
pub fn job(kind: &'static str, name: impl FnOnce() -> String) -> JobGuard {
    if !on() { return JobGuard(false) }
    CURRENT.with_borrow_mut(|all| {
        all.push(Running { job: Job { kind, name: name(), start: now(), ..Job::default() }, open: vec![] });
        begin(all.last_mut().unwrap(), REST, "");
    });
    JobGuard(true)
}
impl Drop for JobGuard {
    fn drop(&mut self) {
        if !self.0 { return }
        let done = CURRENT.with_borrow_mut(|all| {
            let mut done = all.pop()?;
            while !done.open.is_empty() { finish(&mut done); }
            done.job.end = now();
            Some(done.job)
        });
        if let (Some(job), Ok(mut jobs)) = (done, JOBS.lock()) { jobs.push(job) }
    }
}

fn begin(run: &mut Running, name: &'static str, detail: &str) {
    let phases = &mut run.job.phases;
    let phase = phases.iter().position(|p| p.name == name && p.detail == detail).unwrap_or_else(|| {
        phases.push(Phase { name, detail: detail.to_owned(), count: 0, own: 0, total: 0 });
        phases.len() - 1
    });
    let span = watched().then(|| span(name, None, || detail.to_owned()));
    run.open.push(Open { phase, start: now(), inside: 0, span });
}
fn finish(run: &mut Running) {
    let Some(Open { phase, start, inside, span }) = run.open.pop() else { return };
    drop(span);
    let time = now() - start;
    let within = run.open.iter().any(|o| o.phase == phase);
    let entry = &mut run.job.phases[phase];
    entry.count += 1;
    entry.own += time.saturating_sub(inside);
    if !within { entry.total += time }
    if let Some(outer) = run.open.last_mut() { outer.inside += time }
}

#[must_use]
pub struct PhaseGuard(bool);
pub fn phase(name: &'static str) -> PhaseGuard { phase_of(name, "") }
/// One of many of the same sort, such as `phase_of("tactic", "omega")`.
pub fn phase_of(name: &'static str, detail: &str) -> PhaseGuard {
    if !on() { return PhaseGuard(false) }
    PhaseGuard(CURRENT.with_borrow_mut(|all| all.last_mut().map(|run| begin(run, name, detail))).is_some())
}
impl Drop for PhaseGuard {
    fn drop(&mut self) {
        if self.0 { CURRENT.with_borrow_mut(|all| if let Some(run) = all.last_mut() { finish(run) }) }
    }
}

#[must_use]
pub struct DeclarationGuard {
    /// Its name, and when it started on both clocks.
    begun: Option<(String, u64, u64)>,
    watching: bool,
    steps: (u64, u64),
}
impl DeclarationGuard {
    /// Say what it took, before this is dropped.
    pub fn steps(&mut self, elaborator: u64, kernel: u64) { self.steps = (elaborator, kernel) }
}
/// Record the time of one declaration, next to the phases.
pub fn declaration(name: impl FnOnce() -> String) -> DeclarationGuard {
    if !on() { return DeclarationGuard { begun: None, watching: false, steps: (0, 0) } }
    let name = name();
    let job = CURRENT.with_borrow(|all| all.last().map(|r| r.job.name.clone()));
    let watching = job.is_some_and(|job| watch::begin(&job, &name));
    DeclarationGuard { begun: Some((name, now(), kernel_time())), watching, steps: (0, 0) }
}
fn kernel_time() -> u64 {
    CURRENT.with_borrow(|all| all.last().map_or(0, |r| r.job.phases.iter().filter(|p| p.name == KERNEL).map(|p| p.total).sum()))
}
impl Drop for DeclarationGuard {
    fn drop(&mut self) {
        let Some((name, start, kernel)) = self.begun.take() else { return };
        let (time, kernel) = (now() - start, kernel_time() - kernel);
        let (steps, tree) = (self.steps, if self.watching { watch::end() } else { None });
        CURRENT.with_borrow_mut(|all| if let Some(run) = all.last_mut() {
            run.job.declarations.push(Declaration { name, time, kernel, steps });
            run.job.trees.extend(tree);
        });
    }
}

/// `{"jobs": [{"kind", "name", "start", "end", "phases": [[name, detail, count, own, total]],
/// "declarations": [[name, time, kernel, steps, kernel steps]]}]}`, and for a watched declaration
/// also "trees". See [Tree::json].
pub fn json(jobs: &[Job]) -> String {
    let mut out = String::from("{\"jobs\":[");
    for (i, job) in jobs.iter().enumerate() {
        out.push_str(if i == 0 { "\n" } else { ",\n" });
        write!(out, "{{\"kind\":\"{}\",\"name\":", job.kind).unwrap();
        text(&mut out, &job.name);
        write!(out, ",\"start\":{},\"end\":{},\"phases\":[", job.start, job.end).unwrap();
        for (i, p) in job.phases.iter().enumerate() {
            write!(out, "{}[\"{}\",", if i == 0 { "" } else { "," }, p.name).unwrap();
            text(&mut out, &p.detail);
            write!(out, ",{},{},{}]", p.count, p.own, p.total).unwrap();
        }
        out.push_str("],\"declarations\":[");
        for (i, Declaration { name, time, kernel, steps }) in job.declarations.iter().enumerate() {
            out.push_str(if i == 0 { "[" } else { ",[" });
            text(&mut out, name);
            write!(out, ",{time},{kernel},{},{}]", steps.0, steps.1).unwrap();
        }
        out.push(']');
        for (i, tree) in job.trees.iter().enumerate() {
            out.push_str(if i == 0 { ",\"trees\":[" } else { "," });
            tree.json(&mut out);
        }
        out.push_str(if job.trees.is_empty() { "}" } else { "]}" });
    }
    out.push_str("\n]}\n");
    out
}

fn text(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' | '\\' => { out.push('\\'); out.push(c) }
            c if c < ' ' => write!(out, "\\u{:04x}", c as u32).unwrap(),
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Tracing is one switch for the whole process, and nothing turns it off. So
/// its tests take turns, and each starts with it off.
#[cfg(test)]
fn turn() -> std::sync::MutexGuard<'static, ()> {
    static TURN: Mutex<()> = Mutex::new(());
    let turn = TURN.lock().unwrap_or_else(|broken| broken.into_inner());
    ON.store(false, Ordering::Relaxed);
    turn
}

#[test]
fn phases_add_up() {
    let _turn = turn();
    use std::{thread::sleep, time::Duration};
    let ms = Duration::from_millis;
    { let _off = job("off", || unreachable!()); let _phase = phase("off"); }
    start();
    {
        let _job = job("module", || "a\"b".into());
        let _outer = phase("outer");
        for _ in 0..2 {
            let mut d = declaration(|| "d".into());
            d.steps(7, 5);
            let _tactic = phase_of("tactic", "omega");
            sleep(ms(2));
            let _again = phase_of("tactic", "omega");
            let _kernel = phase(KERNEL);
            sleep(ms(3));
        }
    }
    let jobs = take();
    let [job] = &jobs[..] else { panic!("{jobs:?}") };
    let find = |name| job.phases.iter().find(|p| p.name == name).unwrap();
    assert_eq!((find("tactic").count, find(KERNEL).count, find("outer").count), (4, 2, 1));
    assert!(find("tactic").own >= 4_000_000 && find(KERNEL).own >= 6_000_000);
    // The inner call is part of the outer one.
    assert!(find("tactic").total <= find("outer").total);
    let own: u64 = job.phases.iter().map(|p| p.own).sum();
    assert!(own <= job.end - job.start && own * 10 > (job.end - job.start) * 9, "{job:?}");
    assert!(job.declarations.iter().all(|d| d.kernel >= 3_000_000 && d.time >= d.kernel + 2_000_000), "{job:?}");
    assert!(json(&jobs).contains(",7,5]"));
    assert!(json(&jobs).contains(r#""name":"a\"b""#));
}
