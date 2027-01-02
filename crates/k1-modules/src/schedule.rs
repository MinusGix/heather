//! Which module to check next, and on how many threads.
//!
//! A module starts as soon as its imports are done. Among those that can
//! start, the one with the most source text waiting behind it goes first, so
//! a long chain of imports is not left for the end. The outcome does not
//! depend on timing: failing modules are reported in the order of
//! `Build::batches`. Whoever wants only one gets the first of them.
use super::{editor, failures::Failures, storage, trace, Refusal, Build, Crew, Hash, LayeredModules, LayeredProject, Modules, Project, Segment, Symbol, build_one, folder::Folders, invalid, receipt::{self, Delta, Offer, OwnSurface, Receipt}, render};
use heather_k1::hash::{HashMap, HashSet};
use std::{collections::{BTreeMap, BTreeSet}, io::Result, ops::Index, panic,
    sync::{Arc, OnceLock, atomic::{AtomicUsize, Ordering}, mpsc}, thread, time::{Duration, Instant}};

fn parse_cpu_max(raw: &str) -> Option<usize> {
    let mut parts = raw.split_whitespace();
    let (quota, period) = (parts.next()?, parts.next()?);
    let (q, p) = (quota.parse::<usize>().ok()?, period.parse::<usize>().ok()?);
    (p > 0).then(|| q.div_ceil(p).max(1))
}

fn cgroup_v2_cpu_quota(proc_cgroup: Option<&str>, cgroup_root: &std::path::Path) -> Option<usize> {
    let mut limit: Option<usize> = None;
    let mut observe = |dir: &std::path::Path| {
        if let Ok(raw) = std::fs::read_to_string(dir.join("cpu.max"))
            && let Some(cpus) = parse_cpu_max(&raw)
        {
            limit = Some(limit.map_or(cpus, |prev| prev.min(cpus)));
        }
    };
    if let Some(text) = proc_cgroup
        && let Some(subpath) = text.lines().find_map(|l| l.strip_prefix("0::"))
    {
        let mut cur = cgroup_root.to_path_buf();
        let mut valid = true;
        for seg in subpath.trim().trim_start_matches('/').split('/') {
            if seg.is_empty() || seg == "." { continue; }
            if seg == ".." {
                valid = false;
                break;
            }
            cur.push(seg);
        }
        if valid {
            loop {
                observe(&cur);
                if cur == cgroup_root || !cur.pop() {
                    break;
                }
            }
            return limit;
        }
    }
    observe(cgroup_root);
    limit
}

/// How many threads to use at once, respecting nested cgroup v2 CPU quotas when present.
pub(super) fn width() -> usize {
    static WIDTH: OnceLock<usize> = OnceLock::new();
    *WIDTH.get_or_init(|| {
        let mut cpus = thread::available_parallelism().map_or(2, usize::from);
        let proc_cgroup = std::fs::read_to_string("/proc/self/cgroup").ok();
        if let Some(quota_cpus) = cgroup_v2_cpu_quota(proc_cgroup.as_deref(), std::path::Path::new("/sys/fs/cgroup")) {
            cpus = cpus.min(quota_cpus);
        }
        cpus.clamp(2, 16)
    })
}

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
    if items.len() <= 1 {
        return items.iter().map(f).collect();
    }
    let helpers = Helpers::take(width().min(items.len()).saturating_sub(1));
    if helpers.0 == 0 {
        drop(helpers);
        return items.iter().map(f).collect();
    }
    let next = AtomicUsize::new(0);
    let work = || {
        let mut found = Vec::new();
        while let Some((i, item)) = { let i = next.fetch_add(1, Ordering::Relaxed); items.get(i).map(|item| (i, item)) } {
            found.push((i, f(item)));
        }
        found
    };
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

fn kept_reordered(old: &[String], new: &[String]) -> bool {
    let pos: HashMap<&str, usize> = old.iter().enumerate().map(|(i, s)| (s.as_str(), i)).collect();
    let mut last = 0usize;
    for s in new {
        if let Some(&p) = pos.get(s.as_str()) {
            if p < last { return true }
            last = p;
        }
    }
    false
}

fn diff_named_hashes(old: &[(String, Hash)], new: &[(String, Hash)], out: &mut BTreeSet<String>) {
    let old_map: HashMap<&str, Hash> = old.iter().map(|(k, h)| (k.as_str(), *h)).collect();
    let mut seen: HashSet<&str> = HashSet::default();
    for (k, h) in new {
        seen.insert(k.as_str());
        if old_map.get(k.as_str()) != Some(h) {
            out.insert(k.clone());
        }
    }
    for (k, _) in old {
        if !seen.contains(k.as_str()) {
            out.insert(k.clone());
        }
    }
}

/// The modules in an order that lists imports first, and how far each is.
struct Graph<'p> {
    order: Vec<&'p str>,
    place: HashMap<&'p str, usize>,
    all: bool,
    all_imports: Vec<Vec<Dep<'p>>>,
    imports: Vec<Vec<usize>>,
    users: Vec<Vec<usize>>,
    /// Text that waits for a module, along the longest chain of its users.
    behind: Vec<usize>,
    receipts: Vec<(Hash, Option<Receipt>)>,
    previous: Vec<Option<Receipt>>,
    deltas: Vec<Option<Arc<Delta>>>,
    case_b_skipped: Vec<bool>,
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
    #[allow(clippy::type_complexity)]
    fn new(
        batches: &[Vec<String>],
        project: &'p Project<'_>,
        base_offers: Option<&'p BTreeMap<String, Offer>>,
        mut receipts_in: HashMap<&'p str, (Hash, Option<Receipt>, Option<Receipt>)>,
        all: bool,
    ) -> Self {
        let order: Vec<&str> = batches.iter().flatten().map(|name| project.0.get_key_value(name).unwrap().0.as_str()).collect();
        let place: HashMap<_, _> = order.iter().enumerate().map(|(i, name)| (*name, i)).collect();
        let mut all_imports = Vec::with_capacity(order.len());
        let mut imports = Vec::with_capacity(order.len());
        for &name in &order {
            let mut all_deps = Vec::new();
            let mut local = Vec::new();
            for dep in &project.0[name].imports {
                if let Some(&idx) = place.get(dep.as_str()) {
                    all_deps.push(Dep::Local(idx));
                    local.push(idx);
                } else {
                    let offer = base_offers.expect("base offers")[dep.as_str()];
                    all_deps.push(Dep::Base(dep.as_str(), offer));
                }
            }
            all_imports.push(all_deps);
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
        let mut receipts = Vec::with_capacity(n);
        let mut previous = Vec::with_capacity(n);
        for name in &order {
            let (text, valid, prev) = receipts_in.remove(name).expect("every text was read");
            receipts.push((text, valid));
            previous.push(prev);
        }
        Self {
            unsettled: imports.iter().map(Vec::len).collect(),
            order, place, all, all_imports, imports, users, behind, receipts, previous,
            deltas: vec![None; n],
            case_b_skipped: vec![false; n],
            offers: vec![None; n],
            wanted: vec![false; n], missing: vec![0; n], opened: vec![false; n], ready: BTreeSet::new(),
        }
    }

    fn offered(&self, i: usize) -> Vec<(&'p str, Offer)> {
        self.all_imports[i].iter().map(|dep| match *dep {
            Dep::Local(idx) => (self.order[idx], self.offers[idx].expect("settled first")),
            Dep::Base(name, offer) => (name, offer),
        }).collect()
    }

    fn merge_import_deltas(&self, i: usize) -> Option<Arc<Delta>> {
        let mut combined: Option<Arc<Delta>> = None;
        let mut owned: Option<Delta> = None;
        for &dep in &self.imports[i] {
            let Some(d) = &self.deltas[dep] else { continue };
            if d.unknown { return Some(Arc::clone(d)) }
            match (&mut owned, &combined) {
                (Some(acc), _) => acc.merge_into(d),
                (None, None) => combined = Some(Arc::clone(d)),
                (None, Some(first)) if Arc::ptr_eq(first, d) => {}
                (None, Some(first)) => {
                    let mut acc = (**first).clone();
                    acc.merge_into(d);
                    owned = Some(acc);
                    combined = None;
                }
            }
        }
        if let Some(mut acc) = owned {
            acc.normalize();
            return Some(Arc::new(acc))
        }
        combined
    }

    fn compute_settled_deps(&self, i: usize) -> Option<Vec<String>> {
        let mut seen = HashSet::default();
        let mut order = Vec::new();
        for dep in &self.all_imports[i] {
            let Dep::Local(idx) = *dep else { return None };
            let r = self.receipts[idx].1.as_ref()?;
            let dep_own = r.own()?;
            let dep_name = self.order[idx];
            for m in dep_own.dependencies.iter().map(String::as_str).chain([dep_name]) {
                if seen.insert(m) { order.push(m.to_owned()); }
            }
        }
        Some(order)
    }

    /// All imports of these have said what they offer. Those with a receipt
    /// for that are settled (Case A), or kept closed when `delta` affects
    /// nothing they loaded, asked for, or read (Case B).
    fn consider(&mut self, mut next: Vec<usize>) {
        while let Some(i) = next.pop() {
            let offered = self.offered(i);
            let text = self.receipts[i].0;
            let new_stamp = receipt::stamp(self.order[i], text, &offered);
            if let Some(offer) = self.receipts[i].1.as_ref().filter(|r| r.matches(new_stamp)).map(|r| r.offer) {
                // Case A: exact stamp match.
                self.deltas[i] = None;
                next.extend(self.settle(i, offer));
                continue
            }
            if !self.all && self.receipts[i].1.is_some()
                && let Some(delta) = self.merge_import_deltas(i)
                && self.receipts[i].1.as_ref().unwrap().can_skip(&delta, &offered)
            {
                let deps_changed = !delta.new_dep_modules.is_empty() || !delta.removed_dep_modules.is_empty();
                let updated_deps = if deps_changed {
                    match (self.compute_settled_deps(i), self.receipts[i].1.as_ref().and_then(Receipt::own)) {
                        (Some(new_deps), Some(old_own)) if !kept_reordered(&old_own.dependencies, &new_deps) => Some(new_deps),
                        _ => None,
                    }
                } else {
                    None
                };
                if !deps_changed || updated_deps.is_some() {
                    let r = self.receipts[i].1.as_mut().unwrap();
                    let size_delta = updated_deps.as_ref().map_or(0isize, |d| {
                        r.own().map_or(0, |o| d.len() as isize - o.dependencies.len() as isize)
                    });
                    let same_deps = updated_deps.as_ref().is_some_and(|d| r.own().is_some_and(|o| o.dependencies == *d));
                    r.update_for_skip(self.order[i], &offered, if same_deps { None } else { updated_deps }, &delta.dep_size_delta);
                    let offer = r.offer;
                    let out_delta = if size_delta != 0 {
                        let mut d = (*delta).clone();
                        d.dep_size_delta.insert(self.order[i].to_owned(), size_delta);
                        Arc::new(d)
                    } else {
                        delta
                    };
                    self.deltas[i] = Some(out_delta);
                    self.case_b_skipped[i] = true;
                    next.extend(self.settle(i, offer));
                    continue
                }
            }
            if let Some(old) = self.receipts[i].1.take()
                && self.previous[i].is_none()
            {
                self.previous[i] = Some(old);
            }
            self.want(i);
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

    fn prior_own(&self, module: &str) -> Option<&OwnSurface> {
        let &idx = self.place.get(module)?;
        self.previous[idx].as_ref().or(self.receipts[idx].1.as_ref()).and_then(Receipt::own)
    }

    fn diff_opened(&self, i: usize, old: &OwnSurface, new: &OwnSurface, seg: &Segment, done: &Done<'p>) -> Option<Arc<Delta>> {
        let incoming = self.merge_import_deltas(i);
        if incoming.as_ref().is_some_and(|d| d.unknown) { return incoming }
        if old.filters_hash != new.filters_hash
            || old.has_facade != new.has_facade
            || old.phase != new.phase
            || old.helpers_hash != new.helpers_hash
            || old.designations_hash != new.designations_hash
            || old.laws_hash != new.laws_hash
            || old.runs_hash != new.runs_hash
            || kept_reordered(&old.dependencies, &new.dependencies)
        {
            return Some(Arc::new(Delta::unknown()))
        }

        let name = self.order[i];
        let mut delta = incoming.as_deref().cloned().unwrap_or_default();

        // 1. Transitive dependency additions / removals / size change.
        if old.dependencies.len() != new.dependencies.len() {
            delta.dep_size_delta.insert(name.to_owned(), new.dependencies.len() as isize - old.dependencies.len() as isize);
        }
        let old_deps: HashSet<&str> = old.dependencies.iter().map(String::as_str).collect();
        let new_deps: HashSet<&str> = new.dependencies.iter().map(String::as_str).collect();
        for dep in &new.dependencies {
            if !old_deps.contains(dep.as_str()) {
                delta.new_dep_modules.insert(dep.clone());
                let Some(dep_own) = done.0.get(dep.as_str())
                    .and_then(OnceLock::get)
                    .and_then(Segment::own_opt)
                    .or_else(|| self.prior_own(dep))
                else {
                    return Some(Arc::new(Delta::unknown()))
                };
                if dep_own.helpers_hash != [0; 32]
                    || dep_own.designations_hash != [0; 32]
                    || dep_own.laws_hash != [0; 32]
                    || dep_own.runs_hash != [0; 32]
                {
                    return Some(Arc::new(Delta::unknown()))
                }
                for (rname, _, priv_) in &dep_own.rows {
                    if !*priv_ { delta.added_public.push((dep.clone(), rname.clone())); }
                }
                for (cls, _) in &dep_own.instance_classes { delta.changed_classes.insert(cls.clone()); }
                for (tbl, _) in &dep_own.tables { delta.changed_tables.insert(tbl.clone()); }
            }
        }
        for dep in &old.dependencies {
            if !new_deps.contains(dep.as_str()) {
                delta.removed_dep_modules.insert(dep.clone());
                let Some(dep_own) = self.prior_own(dep) else {
                    return Some(Arc::new(Delta::unknown()))
                };
                if dep_own.helpers_hash != [0; 32]
                    || dep_own.designations_hash != [0; 32]
                    || dep_own.laws_hash != [0; 32]
                    || dep_own.runs_hash != [0; 32]
                {
                    return Some(Arc::new(Delta::unknown()))
                }
                for (rname, _, priv_) in &dep_own.rows {
                    if !*priv_ {
                        delta.changed_or_removed.entry(dep.clone()).or_default().insert(rname.clone());
                    }
                }
                for (cls, _) in &dep_own.instance_classes { delta.changed_classes.insert(cls.clone()); }
                for (tbl, _) in &dep_own.tables { delta.changed_tables.insert(tbl.clone()); }
            }
        }

        // 2. Own row additions, removals, changes, privacy flips, and reorders.
        let old_rows: HashMap<&str, (usize, Hash, bool)> = old.rows.iter().enumerate()
            .map(|(pos, (n, h, p))| (n.as_str(), (pos, *h, *p))).collect();
        let mut new_names: HashSet<&str> = HashSet::default();
        let mut added_own: HashSet<&str> = HashSet::default();
        let mut removed_own: HashSet<&str> = HashSet::default();
        let mut last_pos = 0usize;
        let mut reordered = false;
        for (rname, riface, rpriv) in &new.rows {
            new_names.insert(rname.as_str());
            if let Some(&(pos, oiface, opriv)) = old_rows.get(rname.as_str()) {
                if pos < last_pos { reordered = true; }
                last_pos = pos;
                if oiface != *riface || opriv != *rpriv {
                    delta.changed_or_removed.entry(name.to_owned()).or_default().insert(rname.clone());
                    if opriv && !*rpriv {
                        delta.added_public.push((name.to_owned(), rname.clone()));
                    }
                }
            } else {
                added_own.insert(rname.as_str());
                if !*rpriv { delta.added_public.push((name.to_owned(), rname.clone())); }
            }
        }
        for (rname, _, _) in &old.rows {
            if !new_names.contains(rname.as_str()) {
                removed_own.insert(rname.as_str());
                delta.changed_or_removed.entry(name.to_owned()).or_default().insert(rname.clone());
            }
        }
        if reordered {
            let entry = delta.changed_or_removed.entry(name.to_owned()).or_default();
            for (rname, _, _) in old.rows.iter().chain(&new.rows) { entry.insert(rname.clone()); }
        }

        // 3. Own instance classes and registry tables.
        diff_named_hashes(&old.instance_classes, &new.instance_classes, &mut delta.changed_classes);
        diff_named_hashes(&old.tables, &new.tables, &mut delta.changed_tables);

        // 4. Shadowing and facade glob clashes/un-clashes.
        let mut watch_hidden: HashSet<&str> = added_own;
        for (_, decl) in &delta.added_public { watch_hidden.insert(decl.as_str()); }
        if !watch_hidden.is_empty() && !seg.hidden.is_empty() {
            let mut hits = Vec::new();
            {
                let table = Symbol::read_table();
                for &w in &watch_hidden {
                    for &sym in table.named(w) {
                        if seg.imported_set.contains(&sym) && seg.hidden.contains(&sym) {
                            hits.push(sym);
                        }
                    }
                }
            }
            for sym in hits {
                delta.changed_or_removed.entry(sym.module.to_string()).or_default().insert(sym.name.to_string());
            }
        }
        let mut watch_unhidden: HashSet<String> = removed_own.into_iter().map(str::to_owned).collect();
        if new.has_facade {
            for names in delta.changed_or_removed.values() {
                for decl in names { watch_unhidden.insert(decl.clone()); }
            }
        }
        if !watch_unhidden.is_empty() {
            let pub_set = seg.public();
            let mut hits = Vec::new();
            {
                let table = Symbol::read_table();
                for w in &watch_unhidden {
                    for &sym in table.named(w) {
                        if seg.imported_set.contains(&sym) && pub_set.contains(&sym) {
                            hits.push(sym);
                        }
                    }
                }
            }
            for sym in hits {
                delta.changed_or_removed.entry(sym.module.to_string()).or_default().insert(sym.name.to_string());
                delta.added_public.push((sym.module.to_string(), sym.name.to_string()));
            }
        }

        delta.normalize();
        if delta.is_empty() { None } else { Some(Arc::new(delta)) }
    }

    fn open(&mut self, i: usize, receipt: Option<Receipt>, seg: &Segment, done: &Done<'p>) {
        self.opened[i] = true;
        for &user in &self.users[i] {
            if !self.wanted[user] { continue }
            self.missing[user] -= 1;
            if self.missing[user] == 0 { self.ready.insert((usize::MAX - self.behind[user], user)); }
        }
        if let Some(receipt) = receipt {
            let offer = receipt.offer;
            if !self.all {
                self.deltas[i] = match &self.previous[i] {
                    Some(old) if old.offer == offer => None,
                    Some(old) => match (old.own(), receipt.own()) {
                        (Some(old_own), Some(new_own)) => {
                            let diff = self.diff_opened(i, old_own, new_own, seg, done);
                            if diff.is_none() && !old.offer.same_names(&offer) {
                                Some(Arc::new(Delta::unknown()))
                            } else {
                                diff
                            }
                        }
                        _ => Some(Arc::new(Delta::unknown())),
                    },
                    None => Some(Arc::new(Delta::unknown())),
                };
            }
            self.receipts[i].1 = Some(receipt);
            let next = self.settle(i, offer);
            self.consider(next)
        }
    }
}

type DoneOutcome = std::result::Result<Checked, (std::io::Error, Option<editor::Mistakes>)>;
type DoneMsg = (usize, bool, usize, Duration, DoneOutcome);

struct TaskPanicGuard<'a> {
    tx: &'a mpsc::Sender<DoneMsg>,
    worker_id: usize,
    task_idx: usize,
    name: &'a str,
    start: Instant,
    armed: bool,
}

impl Drop for TaskPanicGuard<'_> {
    fn drop(&mut self) {
        if self.armed {
            let _ = self.tx.send((
                self.worker_id,
                false,
                self.task_idx,
                self.start.elapsed(),
                Err((invalid((self.name, "worker panic")), None)),
            ));
        }
    }
}

/// Check every module of `build.batches`, which lists imports first, except
/// those with a receipt that nothing changed needs, unless `all` are wanted.
/// With `every`, go on after a module that failed, and find all errors in it.
#[allow(clippy::type_complexity)]
pub(super) fn run<'p>(build: &mut Build, project: &'p Project<'_>,
    base: Option<(&'p Project<'_>, &'p Modules, &'p BTreeMap<String, Offer>)>, folders: &Folders,
    receipts: HashMap<&'p str, (Hash, Option<Receipt>, Option<Receipt>)>, all: bool, every: bool) -> Result<BTreeMap<String, Offer>>
{
    let mut graph = Graph::new(&build.batches, project, base.map(|b| b.2), receipts, all);
    graph.consider((0..graph.order.len()).filter(|&i| graph.imports[i].is_empty()).collect());
    if all { for i in 0..graph.order.len() { graph.want(i) } }
    let crew = Crew::new(width());
    let width = crew.width;
    let done = Done(graph.order.iter().map(|name| (*name, OnceLock::new())).collect());
    let projects = LayeredProject { base: base.map(|b| b.0), extra: project };
    let layered = LayeredModules { base: base.map(|b| b.1), extra: &done };
    let mut failed: BTreeMap<usize, (std::io::Error, Option<editor::Mistakes>)> = BTreeMap::new();
    let (checked, times) = (&mut build.checked, &mut build.times);
    let mut written: Vec<usize> = Vec::new();
    let run_one = |i: usize, name: &'p str, imports: Option<Vec<(&'p str, Offer)>>, text: Hash, case_b_skipped: bool, settled_pin: Option<receipt::LazySettledPin>| {
        let busy = crew.at_work();
        let start = Instant::now();
        let job = trace::job("module", || name.to_owned());
        let work = panic::AssertUnwindSafe(|| {
            let file = &project.0[name];
            let folder = folders.of(file);
            if imports.is_none()
                && !case_b_skipped
                && !trace::rechecks(name)
                && let Some(pin) = settled_pin.as_ref().and_then(receipt::LazySettledPin::decode)
                && let Ok(segment) = storage::open_settled(
                    folder.pack(),
                    name,
                    file.source,
                    &file.imports,
                    &pin,
                    &layered,
                )
            {
                return Ok((segment, false, None));
            }
            let unit = file.parse()?;
            let declared = &unit.declared;
            let need_receipt_meta = imports.is_some() || (cfg!(debug_assertions) && case_b_skipped);
            let (segment, checked, tests_checked) = build_one(&crew, name, &projects, &layered, folder.pack(), need_receipt_meta)?;
            let receipt = imports.map(|imports| {
                let offer = Offer::of(&segment, declared, &imports);
                Receipt::new(
                    text,
                    receipt::stamp(name, text, &imports),
                    offer,
                    declared.clone(),
                    segment.warnings.clone(),
                    tests_checked,
                    segment.settled_pin_opt(&unit.filters),
                    segment.own.clone().expect("built with receipt metadata"),
                    segment.skip.clone(),
                )
            });
            Ok((segment, checked, receipt))
        });
        let outcome = panic::catch_unwind(work)
            .unwrap_or_else(|_| Err(invalid((name, "worker panic"))));
        let outcome = outcome.map_err(|e| {
            let _phase = trace::phase("find every error");
            let storage = e.get_ref().is_some_and(|e| e.downcast_ref::<Refusal>().is_some_and(|r| r.storage));
            let found = || editor::every_error(name, &projects, &layered, project.0[name].entry).ok();
            let found = if every && !storage { panic::catch_unwind(panic::AssertUnwindSafe(found)).ok().flatten() } else { None };
            (e, found)
        });
        drop((job, busy));
        (i, start.elapsed(), outcome)
    };
    if !graph.ready.is_empty() {
        let caller_is_deep = heather_k1::nesting::limit() > 160;
        thread::scope(|scope| {
            type WorkItem<'a> = (usize, &'a str, Option<Vec<(&'a str, Offer)>>, Hash, bool, Option<receipt::LazySettledPin>);
            let (done_tx, done_rx) = mpsc::channel::<DoneMsg>();
            let mut worker_txs: Vec<mpsc::Sender<WorkItem<'p>>> = Vec::new();
            let mut idle_workers: Vec<usize> = Vec::new();
            let mut running = 0usize;
            let run_one_ref = &run_one;
            loop {
                let mut next_tasks: Vec<WorkItem<'p>> = Vec::new();
                while running + next_tasks.len() < width && let Some((_, i)) = graph.ready.pop_first() {
                    // Only an earlier module could still change what is reported.
                    if !every && failed.keys().next().is_some_and(|first| i > *first) { continue }
                    let name = graph.order[i];
                    let imports = graph.offers[i].is_none().then(|| graph.offered(i));
                    let text = graph.receipts[i].0;
                    let case_b = graph.case_b_skipped[i];
                    let settled_pin = if imports.is_none() && !case_b {
                        graph.receipts[i].1.as_mut().and_then(|r| r.settled.take())
                    } else {
                        None
                    };
                    next_tasks.push((i, name, imports, text, case_b, settled_pin));
                }
                let (i, time, outcome) = if running == 0 && next_tasks.len() == 1 && caller_is_deep {
                    // Fast path: execute single ready module directly on the already-deep calling thread
                    // (0 OS thread spawns for `QUESTIONS`, single-file edits, and linear chains).
                    let (i, name, imports, text, case_b, settled_pin) = next_tasks.pop().unwrap();
                    run_one_ref(i, name, imports, text, case_b, settled_pin)
                } else {
                    for mut task in next_tasks {
                        loop {
                            let slot = if let Some(w) = idle_workers.pop() {
                                w
                            } else {
                                let id = worker_txs.len();
                                let (w_tx, w_rx) = mpsc::channel::<WorkItem<'p>>();
                                let d_tx = done_tx.clone();
                                heather_k1::nesting::spawn(scope, move || {
                                    while let Ok((i, name, imports, text, case_b, settled_pin)) = w_rx.recv() {
                                        let mut guard = TaskPanicGuard {
                                            tx: &d_tx,
                                            worker_id: id,
                                            task_idx: i,
                                            name,
                                            start: Instant::now(),
                                            armed: true,
                                        };
                                        let (i, elapsed, outcome) = run_one_ref(i, name, imports, text, case_b, settled_pin);
                                        guard.armed = false;
                                        drop(guard);
                                        if d_tx.send((id, true, i, elapsed, outcome)).is_err() {
                                            break;
                                        }
                                    }
                                });
                                worker_txs.push(w_tx);
                                id
                            };
                            match worker_txs[slot].send(task) {
                                Ok(()) => {
                                    running += 1;
                                    break;
                                }
                                Err(mpsc::SendError(returned)) => {
                                    task = returned;
                                }
                            }
                        }
                    }
                    if running == 0 {
                        break;
                    }
                    let (worker_id, alive, i, time, outcome) = done_rx.recv().expect("a worker is running");
                    running -= 1;
                    if alive {
                        idle_workers.push(worker_id);
                    }
                    (i, time, outcome)
                };
                let (segment, new, receipt) = match outcome {
                    Ok(result) => result,
                    Err(e) => {
                        failed.insert(i, e);
                        continue;
                    }
                };
                if cfg!(debug_assertions) && graph.case_b_skipped[i] {
                    debug_assert!(!new, "Case-B skipped module `{}` unexpectedly rechecked", graph.order[i]);
                    let declared = &project.0[graph.order[i]].parse().unwrap().declared;
                    let expected = Offer::of(&segment, declared, &graph.offered(i));
                    debug_assert_eq!(Some(expected), graph.offers[i], "Case-B skipped module `{}` changed Offer", graph.order[i]);
                }
                if receipt.is_some() { written.push(i); }
                times.insert(graph.order[i].to_owned(), time);
                let _ = done.0[graph.order[i]].set(segment);
                let seg_ref = done.0[graph.order[i]].get().expect("just set");
                graph.open(i, receipt, seg_ref, &done);
                if new { checked.insert(graph.order[i].to_owned()); }
            }
            drop(worker_txs);
        });
    }
    let flush_receipts = |indices: &[usize]| -> Result<()> {
        if indices.is_empty() { return Ok(()) }
        let _phase = trace::phase("write receipts");
        let mut own_updates = Vec::new();
        let mut lib_updates = Vec::new();
        for &i in indices {
            let name = graph.order[i];
            let Some(r) = graph.receipts[i].1.as_ref() else { continue };
            if project.0[name].library && folders.library_receipts().is_some() {
                lib_updates.push((name, r));
            } else {
                own_updates.push((name, r));
            }
        }
        if !own_updates.is_empty() {
            receipt::ReceiptStore::flush(folders.own_receipts(), &own_updates)?;
        }
        if !lib_updates.is_empty() && let Some(lib_dir) = folders.library_receipts() {
            receipt::ReceiptStore::flush(lib_dir, &lib_updates)?;
        }
        Ok(())
    };
    if !failed.is_empty() {
        // Persist packed segment indices and receipts of modules that succeeded before reporting failure.
        let _ = folders.flush_packs();
        let _ = flush_receipts(&written);
        if !every && let Some((i, (e, _))) = failed.pop_first() { return Err(render(graph.order[i], e, &projects)) }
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
    {
        let _phase = trace::phase("write cache");
        folders.flush_packs()?;
    }
    for (i, &skipped) in graph.case_b_skipped.iter().enumerate() {
        if skipped { written.push(i); }
    }
    flush_receipts(&written)?;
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

    #[test]
    fn nested_cgroup_v2_cpu_quota_walks_ancestors_and_falls_back_cleanly() {
        let root = std::env::temp_dir().join(format!("k1-cgroup-quota-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let leaf = root.join("system.slice").join("runner.scope");
        std::fs::create_dir_all(&leaf).unwrap();
        std::fs::write(root.join("cpu.max"), "800000 100000\n").unwrap();
        std::fs::write(root.join("system.slice").join("cpu.max"), "600000 100000\n").unwrap();
        std::fs::write(leaf.join("cpu.max"), "max 100000\n").unwrap();

        let proc_cg = "1:name=systemd:/\n0::/system.slice/runner.scope\n";
        assert_eq!(cgroup_v2_cpu_quota(Some(proc_cg), &root), Some(6));

        std::fs::write(leaf.join("cpu.max"), "250000 100000\n").unwrap();
        assert_eq!(cgroup_v2_cpu_quota(Some(proc_cg), &root), Some(3));

        // Missing or invalid /proc/self/cgroup falls back to root cpu.max.
        assert_eq!(cgroup_v2_cpu_quota(None, &root), Some(8));
        assert_eq!(cgroup_v2_cpu_quota(Some("0::/../escape\n"), &root), Some(8));

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn task_panic_guard_notifies_done_channel_on_unwind() {
        let (done_tx, done_rx) = mpsc::channel::<DoneMsg>();
        let d_tx = done_tx.clone();
        let caught = panic::catch_unwind(panic::AssertUnwindSafe(|| {
            let _guard = TaskPanicGuard {
                tx: &d_tx,
                worker_id: 2,
                task_idx: 7,
                name: "broken::mod",
                start: Instant::now(),
                armed: true,
            };
            panic!("boom outside inner catch_unwind");
        }));
        assert!(caught.is_err());
        let (worker_id, alive, task_idx, _elapsed, outcome) = done_rx.try_recv().expect("guard notified channel");
        assert_eq!(worker_id, 2);
        assert!(!alive);
        assert_eq!(task_idx, 7);
        assert!(outcome.is_err());
    }
}

