//! Which module to check next, and on how many threads.
//!
//! A module starts as soon as its imports are done. Among those that can
//! start, the one with the most source text waiting behind it goes first, so
//! a long chain of imports is not left for the end. The outcome does not
//! depend on timing: of several failing modules, the first in the order of
//! `Build::batches` is reported.
use super::{Build, Module, Project, Segment, build_one, invalid, render};
use heather_k1::hash::HashMap;
use std::{collections::{BTreeMap, BTreeSet}, io::Result, ops::Index, panic, path::Path,
    sync::{OnceLock, atomic::{AtomicUsize, Ordering}, mpsc}, thread, time::{Duration, Instant}};

/// How many threads to use at once.
fn width() -> usize { thread::available_parallelism().map_or(2, usize::from).clamp(2, 16) }

/// Apply `f` to every item, on several threads, and keep the order.
pub fn map<'a, T: Sync, R: Send>(items: &'a [T], f: impl Fn(&'a T) -> R + Sync) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let work = || {
        let mut found = Vec::new();
        while let Some((i, item)) = { let i = next.fetch_add(1, Ordering::Relaxed); items.get(i).map(|item| (i, item)) } {
            found.push((i, f(item)));
        }
        found
    };
    let mut results: Vec<_> = thread::scope(|scope| {
        let workers: Vec<_> = (0..width().min(items.len())).map(|_| heather_k1::nesting::spawn(scope, work)).collect();
        workers.into_iter().flat_map(|w| w.join().unwrap_or_else(|e| panic::resume_unwind(e))).collect()
    });
    results.sort_by_key(|(i, _)| *i);
    results.into_iter().map(|(_, r)| r).collect()
}

/// Modules that can be looked up by name, whether or not others are still
/// being checked.
pub trait Finished: for<'n> Index<&'n str, Output = Segment> {}
impl<T: for<'n> Index<&'n str, Output = Segment>> Finished for T {}

struct Done<'p>(BTreeMap<&'p str, OnceLock<Segment>>);

impl Index<&str> for Done<'_> {
    type Output = Segment;
    fn index(&self, name: &str) -> &Segment { self.0[name].get().expect("imports are done first") }
}

type Outcome = Result<(Segment, Option<Module>)>;

/// Check every module of `build.batches`, which lists imports first.
pub fn run(build: &mut Build, project: &Project<'_>, dir: &Path) -> Result<()> {
    let order: Vec<&str> = build.batches.iter().flatten().map(String::as_str).collect();
    let place: BTreeMap<_, _> = order.iter().enumerate().map(|(i, name)| (*name, i)).collect();
    let mut missing: Vec<_> = order.iter().map(|name| project[*name].imports.len()).collect();
    let mut users = vec![Vec::new(); order.len()];
    // `project` is sorted, so each list is in the order of names.
    for (name, unit) in project {
        for dep in &unit.imports { users[place[dep.as_str()]].push(place[name.as_str()]) }
    }
    let mut behind = vec![0; order.len()];
    for i in (0..order.len()).rev() {
        behind[i] = project[order[i]].source.len() + users[i].iter().map(|&u| behind[u]).max().unwrap_or(0);
    }
    // The first module importing nothing else may continue in the arena of
    // its import. A cache hit never produces one.
    let heir = |i: usize| users[i].iter().copied().find(|&u| project[order[u]].imports.len() == 1);
    let width = width();
    let done = Done(order.iter().map(|name| (*name, OnceLock::new())).collect());
    let mut ready: BTreeSet<_> = (0..order.len()).filter(|&i| missing[i] == 0)
        .map(|i| (usize::MAX - behind[i], i)).collect();
    let mut arenas: HashMap<usize, Module> = HashMap::default();
    let mut failed: Option<(usize, std::io::Error)> = None;
    let (checked, times) = (&mut build.checked, &mut build.times);
    thread::scope(|scope| {
        let (send, receive) = mpsc::channel::<(usize, Duration, Outcome)>();
        let mut running = 0;
        loop {
            while running < width && let Some((_, i)) = ready.pop_first() {
                // Only an earlier module could still change what is reported.
                if failed.as_ref().is_some_and(|(first, _)| i > *first) { continue }
                let (name, prefix, send, done) = (order[i], arenas.remove(&i), send.clone(), &done);
                heather_k1::nesting::spawn(scope, move || {
                    let start = Instant::now();
                    let work = panic::AssertUnwindSafe(|| build_one(name, project, done, dir, prefix));
                    let outcome = panic::catch_unwind(work)
                        .unwrap_or_else(|_| Err(invalid((name, "worker panic"))));
                    // The receiver outlives every worker.
                    let _ = send.send((i, start.elapsed(), outcome));
                });
                running += 1;
            }
            if running == 0 { break }
            let (i, time, outcome) = receive.recv().expect("a worker is running");
            running -= 1;
            let (segment, arena) = match outcome {
                Ok(result) => result,
                Err(e) => {
                    if failed.as_ref().is_none_or(|(first, _)| i < *first) { failed = Some((i, e)) }
                    continue
                }
            };
            times.insert(order[i].to_owned(), time);
            if let Some(arena) = arena {
                checked.insert(order[i].to_owned());
                // Bound the arenas kept, even on very wide graphs.
                if segment.import_count() == 0 && arenas.len() < width && let Some(user) = heir(i) {
                    arenas.insert(user, arena);
                }
            }
            let _ = done.0[order[i]].set(segment);
            for &user in &users[i] {
                missing[user] -= 1;
                if missing[user] == 0 { ready.insert((usize::MAX - behind[user], user)); }
            }
        }
    });
    if let Some((i, e)) = failed { return Err(render(order[i], e, project)) }
    build.modules = done.0.into_iter()
        .map(|(name, segment)| (name.to_owned(), segment.into_inner().expect("every module is done"))).collect();
    Ok(())
}

impl Build {
    /// The chain of imports that took longest, and its time: no number of
    /// threads makes a build faster than that. The entry comes last.
    pub fn longest_chain(&self) -> (Duration, Vec<&str>) {
        let mut best: BTreeMap<&str, (Duration, Option<&str>)> = BTreeMap::new();
        for name in self.batches.iter().flatten() {
            let before = self.modules[name].imports().iter().map(String::as_str).max_by_key(|dep| best[dep].0);
            let time = self.times[name] + before.map_or(Duration::ZERO, |dep| best[dep].0);
            best.insert(name, (time, before));
        }
        let mut at = best.iter().max_by_key(|(_, (time, _))| *time).map(|(name, _)| *name);
        let total = at.map_or(Duration::ZERO, |name| best[name].0);
        let mut chain = Vec::new();
        while let Some(name) = at { chain.push(name); at = best[name].1 }
        chain.reverse();
        (total, chain)
    }
}
