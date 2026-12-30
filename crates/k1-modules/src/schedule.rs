//! Which module to check next, and on how many threads.
//!
//! A module starts as soon as its imports are done. Among those that can
//! start, the one with the most source text waiting behind it goes first, so
//! a long chain of imports is not left for the end. The outcome does not
//! depend on timing: failing modules are reported in the order of
//! `Build::batches`. Whoever wants only one gets the first of them.
use super::{editor, failures::Failures, trace, Refusal, Build, Crew, Hash, LayeredModules, LayeredProject, Modules, Project, Segment, build_one, folder::Folders, invalid, receipt::{self, Offer, Receipt}, render};
use heather_k1::hash::HashMap;
use std::{collections::{BTreeMap, BTreeSet}, io::Result, ops::Index, panic,
    sync::{OnceLock, atomic::{AtomicUsize, Ordering}, mpsc}, thread, time::{Duration, Instant}};

/// How many threads to use at once.
pub(super) fn width() -> usize { thread::available_parallelism().map_or(2, usize::from).clamp(2, 16) }

/// The threads that all calls of [map] have started and that still run.
static HELPERS: AtomicUsize = AtomicUsize::new(0);

/// Some of them, given back at the end.
struct Helpers(usize);

impl Helpers {
    /// As many as are free, up to `wanted`.
    fn take(wanted: usize) -> Self {
        let free = |used: usize| width().saturating_sub(used).min(wanted);
        let used = HELPERS.try_update(Ordering::Relaxed, Ordering::Relaxed, |used| Some(used + free(used)));
        Self(used.map_or(0, free))
    }
}

impl Drop for Helpers {
    fn drop(&mut self) { HELPERS.fetch_sub(self.0, Ordering::Relaxed); }
}

/// Apply `f` to every item, on several threads, and keep the order.
///
/// Calls can nest: each of 16 workers reads ahead for its module. They share the helpers,
/// since each reserves a large stack, and whoever calls does part of the work.
pub fn map<'a, T: Sync, R: Send>(items: &'a [T], f: impl Fn(&'a T) -> R + Sync) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let work = || {
        let mut found = Vec::new();
        while let Some((i, item)) = { let i = next.fetch_add(1, Ordering::Relaxed); items.get(i).map(|item| (i, item)) } {
            found.push((i, f(item)));
        }
        found
    };
    let helpers = Helpers::take(width().min(items.len()).saturating_sub(1));
    let mut results: Vec<_> = thread::scope(|scope| {
        let workers: Vec<_> = (0..helpers.0).map(|_| heather_k1::nesting::spawn(scope, work)).collect();
        let mine = work();
        workers.into_iter().flat_map(|w| w.join().unwrap_or_else(|e| panic::resume_unwind(e))).chain(mine).collect()
    });
    drop(helpers);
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

/// What a worker returns: the module, whether it was checked, and its receipt,
/// unless there is one already.
type Checked = (Segment, bool, Option<Receipt>);

enum Dep<'p> {
    Local(usize),
    Base(&'p str, Offer),
}

/// The modules in an order that lists imports first, and how far each is.
struct Graph<'p> {
    order: Vec<&'p str>,
    all_imports: Vec<Vec<Dep<'p>>>,
    imports: Vec<Vec<usize>>,
    users: Vec<Vec<usize>>,
    /// Text that waits for a module, along the longest chain of its users.
    behind: Vec<usize>,
    receipts: Vec<(Hash, Option<Receipt>)>,
    /// How many imports have not yet said what they offer.
    unsettled: Vec<usize>,
    offers: Vec<Option<Offer>>,
    /// Whether the declarations of a module are needed, how many imports it
    /// waits for in that case, and whether it is done.
    wanted: Vec<bool>,
    missing: Vec<usize>,
    opened: Vec<bool>,
    ready: BTreeSet<(usize, usize)>,
}

impl<'p> Graph<'p> {
    fn new(batches: &[Vec<String>], project: &'p Project<'_>, base_offers: Option<&'p BTreeMap<String, Offer>>, mut receipts: HashMap<&'p str, (Hash, Option<Receipt>)>) -> Self {
        let order: Vec<&str> = batches.iter().flatten().map(|name| project.0.get_key_value(name).unwrap().0.as_str()).collect();
        let place: BTreeMap<_, _> = order.iter().enumerate().map(|(i, name)| (*name, i)).collect();
        let mut all_imports = Vec::with_capacity(order.len());
        let mut imports = Vec::with_capacity(order.len());
        for &name in &order {
            let mut all = Vec::new();
            let mut local = Vec::new();
            for dep in &project.0[name].imports {
                if let Some(&idx) = place.get(dep.as_str()) {
                    all.push(Dep::Local(idx));
                    local.push(idx);
                } else {
                    let offer = base_offers.expect("base offers")[dep.as_str()];
                    all.push(Dep::Base(dep.as_str(), offer));
                }
            }
            all_imports.push(all);
            imports.push(local);
        }
        let mut users = vec![Vec::new(); order.len()];
        // `project` is sorted, so each list is in the order of names.
        for name in project.0.keys() {
            let i = place[name.as_str()];
            for &dep in &imports[i] { users[dep].push(i) }
        }
        let mut behind = vec![0; order.len()];
        for i in (0..order.len()).rev() {
            behind[i] = project.0[order[i]].source.len() + users[i].iter().map(|&u| behind[u]).max().unwrap_or(0);
        }
        let n = order.len();
        let receipts = order.iter().map(|name| receipts.remove(name).expect("every text was read")).collect();
        Self { unsettled: imports.iter().map(Vec::len).collect(), order, all_imports, imports, users, behind, receipts, offers: vec![None; n],
            wanted: vec![false; n], missing: vec![0; n], opened: vec![false; n], ready: BTreeSet::new() }
    }

    fn offered(&self, i: usize) -> Vec<(&'p str, Offer)> {
        self.all_imports[i].iter().map(|dep| match *dep {
            Dep::Local(idx) => (self.order[idx], self.offers[idx].expect("settled first")),
            Dep::Base(name, offer) => (name, offer),
        }).collect()
    }

    /// All imports of these have said what they offer. Those with a receipt
    /// for that are settled, and with them perhaps some of their users.
    fn consider(&mut self, mut next: Vec<usize>) {
        while let Some(i) = next.pop() {
            let (text, receipt) = &self.receipts[i];
            let known = receipt.as_ref().filter(|r| r.matches(receipt::stamp(self.order[i], *text, &self.offered(i))));
            match known.map(|r| r.offer) {
                Some(offer) => next.extend(self.settle(i, offer)),
                None => { self.receipts[i].1 = None; self.want(i) }
            }
        }
    }

    /// Returns the users to consider next.
    fn settle(&mut self, i: usize, offer: Offer) -> Vec<usize> {
        self.offers[i] = Some(offer);
        let mut next = Vec::new();
        for &user in &self.users[i] {
            self.unsettled[user] -= 1;
            if self.unsettled[user] == 0 { next.push(user) }
        }
        next
    }

    /// The declarations of a module need those of all its imports.
    fn want(&mut self, i: usize) {
        let mut next = vec![i];
        while let Some(i) = next.pop() {
            if std::mem::replace(&mut self.wanted[i], true) { continue }
            let missing: Vec<_> = self.imports[i].iter().copied().filter(|&dep| !self.opened[dep]).collect();
            self.missing[i] = missing.len();
            if missing.is_empty() { self.ready.insert((usize::MAX - self.behind[i], i)); }
            next.extend(missing)
        }
    }

    fn open(&mut self, i: usize, receipt: Option<Receipt>) {
        self.opened[i] = true;
        for &user in &self.users[i] {
            if !self.wanted[user] { continue }
            self.missing[user] -= 1;
            if self.missing[user] == 0 { self.ready.insert((usize::MAX - self.behind[user], user)); }
        }
        if let Some(receipt) = receipt {
            let offer = receipt.offer;
            self.receipts[i].1 = Some(receipt);
            let next = self.settle(i, offer);
            self.consider(next)
        }
    }
}

/// Check every module of `build.batches`, which lists imports first, except
/// those with a receipt that nothing changed needs, unless `all` are wanted.
/// With `every`, go on after a module that failed, and find all errors in it.
#[allow(clippy::type_complexity)]
pub(super) fn run<'p>(build: &mut Build, project: &'p Project<'_>,
    base: Option<(&'p Project<'_>, &'p Modules, &'p BTreeMap<String, Offer>)>, folders: &Folders,
    receipts: HashMap<&'p str, (Hash, Option<Receipt>)>, all: bool, every: bool) -> Result<BTreeMap<String, Offer>>
{
    let mut graph = Graph::new(&build.batches, project, base.map(|b| b.2), receipts);
    graph.consider((0..graph.order.len()).filter(|&i| graph.imports[i].is_empty()).collect());
    if all { for i in 0..graph.order.len() { graph.want(i) } }
    let crew = Crew::new(width());
    let width = crew.width;
    let done = Done(graph.order.iter().map(|name| (*name, OnceLock::new())).collect());
    let projects = LayeredProject { base: base.map(|b| b.0), extra: project };
    let layered = LayeredModules { base: base.map(|b| b.1), extra: &done };
    let mut failed: BTreeMap<usize, (std::io::Error, Option<editor::Mistakes>)> = BTreeMap::new();
    let (checked, times) = (&mut build.checked, &mut build.times);
    thread::scope(|scope| {
        let (send, receive) = mpsc::channel::<(usize, Duration, std::result::Result<Checked, (std::io::Error, Option<editor::Mistakes>)>)>();
        let mut running = 0;
        loop {
            while running < width && let Some((_, i)) = graph.ready.pop_first() {
                // Only an earlier module could still change what is reported.
                if !every && failed.keys().next().is_some_and(|first| i > *first) { continue }
                let (name, send, projects, layered, busy) = (graph.order[i], send.clone(), &projects, &layered, crew.at_work());
                let crew = &crew;
                let imports = graph.offers[i].is_none().then(|| graph.offered(i));
                let text = graph.receipts[i].0;
                heather_k1::nesting::spawn(scope, move || {
                    let start = Instant::now();
                    let job = trace::job("module", || name.to_owned());
                    let work = panic::AssertUnwindSafe(|| {
                        let declared = &project.0[name].parse()?.declared;
                        let folder = folders.of(&project.0[name]);
                        let (segment, checked, tests_checked) = build_one(crew, name, projects, layered, &folder.segments)?;
                        let receipt = imports.map(|imports| {
                            let _phase = trace::phase("write receipts");
                            let offer = Offer::of(&segment, declared, &imports);
                            let receipt = Receipt::new(text, receipt::stamp(name, text, &imports), offer, declared.clone(), segment.warnings.clone(), tests_checked);
                            receipt.write(&folder.receipts, name).map(|()| receipt)
                        }).transpose()?;
                        Ok((segment, checked, receipt))
                    });
                    let outcome = panic::catch_unwind(work)
                        .unwrap_or_else(|_| Err(invalid((name, "worker panic"))));
                    let outcome = outcome.map_err(|e| {
                        let _phase = trace::phase("find every error");
                        let storage = e.get_ref().is_some_and(|e| e.downcast_ref::<Refusal>().is_some_and(|r| r.storage));
                        let found = || editor::every_error(name, projects, layered, project.0[name].entry).ok();
                        let found = if every && !storage { panic::catch_unwind(panic::AssertUnwindSafe(found)).ok().flatten() } else { None };
                        (e, found)
                    });
                    drop((job, busy));
                    // The receiver outlives every worker.
                    let _ = send.send((i, start.elapsed(), outcome));
                });
                running += 1;
            }
            if running == 0 { break }
            let (i, time, outcome) = receive.recv().expect("a worker is running");
            running -= 1;
            let (segment, new, receipt) = match outcome {
                Ok(result) => result,
                Err(e) => {
                    failed.insert(i, e);
                    continue
                }
            };
            times.insert(graph.order[i].to_owned(), time);
            let _ = done.0[graph.order[i]].set(segment);
            graph.open(i, receipt);
            if new { checked.insert(graph.order[i].to_owned()); }
        }
    });
    if !every && let Some((i, (e, _))) = failed.pop_first() { return Err(render(graph.order[i], e, &projects)) }
    if !failed.is_empty() {
        let mut all = Failures::default();
        for (i, name) in graph.order.iter().enumerate() {
            let file = &project.0[*name];
            match failed.remove(&i) {
                Some((_, Some(found))) if !found.errors.is_empty() => all.add(&file.label, file.source, &found),
                Some((e, found)) => {
                    // That search goes over the module on one thread, and does not encode segments for storage.
                    let alone = found.is_some() && e.get_ref().is_some_and(|e| e.downcast_ref::<Refusal>().is_some_and(|r| !r.storage));
                    all.join(Failures::one(&file.label, render(name, e, &projects).to_string(), alone))
                }
                None if graph.offers[i].is_none() => all.wait(&file.label),
                None => {}
            }
        }
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, all))
    }
    build.warnings = graph.order.iter().zip(&mut graph.receipts)
        .filter_map(|(name, (_, receipt))| Some(((*name).to_owned(), std::mem::take(&mut receipt.as_mut()?.warnings)))).filter(|w| !w.1.is_empty()).collect();
    build.declared = graph.order.iter().zip(graph.receipts)
        .map(|(name, (_, receipt))| ((*name).to_owned(), receipt.expect("every module is settled").declared)).collect();
    build.modules = done.0.into_iter()
        .filter_map(|(name, segment)| Some((name.to_owned(), segment.into_inner()?))).collect();
    Ok(graph.order.iter().zip(graph.offers)
        .map(|(name, offer)| ((*name).to_owned(), offer.expect("every module is settled"))).collect())
}

impl Build {
    /// The chain of imports that took longest, and its time: no number of
    /// threads makes a build faster than that. The entry comes last.
    pub fn longest_chain(&self) -> (Duration, Vec<&str>) {
        let mut best: BTreeMap<&str, (Duration, Option<&str>)> = BTreeMap::new();
        for name in self.batches.iter().flatten() {
            // What an earlier check settled takes no time.
            let Some(module) = self.modules.get(name) else { continue };
            let before = module.imports().iter().map(String::as_str).max_by_key(|dep| best[dep].0);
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn maps_in_maps_share_their_threads() {
        let (now, most) = (AtomicUsize::new(0), AtomicUsize::new(0));
        let numbers: Vec<usize> = (0..64).collect();
        let sums = map(&numbers, |i| map(&numbers, |j| {
            most.fetch_max(now.fetch_add(1, Ordering::Relaxed) + 1, Ordering::Relaxed);
            thread::sleep(Duration::from_micros(200));
            now.fetch_sub(1, Ordering::Relaxed);
            i * j
        }).into_iter().sum::<usize>());
        assert_eq!(sums, numbers.iter().map(|i| i * 2016).collect::<Vec<_>>());
        // The one that calls, and its helpers.
        assert!(most.load(Ordering::Relaxed) <= width() + 1, "{most:?} at once");
    }
}
