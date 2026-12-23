//! Proving one module on several threads.
//!
//! Nothing can depend on how a theorem is proved, so the proofs of a module
//! can be found side by side. Each walker goes over the whole module in order.
//! It claims every theorem that no other has claimed and proves it, and takes
//! the rest as they are stated. A thread that has nothing else to do joins the
//! walkers of a module that is taking a while.
//!
//! In the end all walkers must have found the same definitions and the same
//! statements, and each proof comes from the walker that claimed it. If they
//! differ, the module is checked again by one. So the outcome, and what is
//! written to the cache, never depends on timing.
use super::{Result, invalid, trace};
use heather_k1::nesting;
use heather_k1::Expr;
use std::{cell::Cell, collections::BTreeMap, panic, sync::{Condvar, Mutex, MutexGuard, OnceLock, PoisonError, atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed}}, thread, time::{Duration, Instant}};

/// The threads of one build.
pub(super) struct Crew {
    pub width: usize,
    /// How many are at work.
    busy: AtomicUsize,
    /// Whether to let others join a module at once.
    pub eager: bool,
}

impl Crew {
    pub fn new(width: usize) -> Self { Self { width, busy: AtomicUsize::new(0), eager: false } }
    pub fn at_work(&self) -> Busy<'_> { self.busy.fetch_add(1, Relaxed); Busy(self) }
    fn idle(&self) -> Idle<'_> { self.busy.fetch_sub(1, Relaxed); Idle(self) }
}
pub(super) struct Busy<'c>(&'c Crew);
impl Drop for Busy<'_> { fn drop(&mut self) { self.0.busy.fetch_sub(1, Relaxed); } }
/// A thread at work that waits for others meanwhile.
struct Idle<'c>(&'c Crew);
impl Drop for Idle<'_> { fn drop(&mut self) { self.0.busy.fetch_add(1, Relaxed); } }

const PATIENCE: u128 = 3;

struct Share<'c> {
    crew: &'c Crew,
    name: &'c str,
    start: Instant,
    /// How long the first walker took to load the imports.
    loading: OnceLock<Duration>,
    theorems: &'c [bool],
    /// Who proves each theorem, counted from one.
    owners: Vec<AtomicUsize>,
    /// How many theorems have no owner.
    left: AtomicUsize,
    walkers: AtomicUsize,
    failed: AtomicBool,
    /// The universes and the type of theorems whose proof decides on them.
    statements: Mutex<BTreeMap<usize, (u16, Expr)>>,
    news: Condvar,
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> { mutex.lock().unwrap_or_else(PoisonError::into_inner) }

impl Share<'_> {
    fn fail(&self) {
        // With the lock, so that nobody begins to wait just now.
        let _known = lock(&self.statements);
        self.failed.store(true, Relaxed);
        self.news.notify_all();
    }
}

type Walk<'env, T> = dyn for<'w, 'scope> Fn(&'w Walker<'scope, 'env, T>) -> Result<T> + Sync + 'env;

/// One thread's way through a module.
pub(super) struct Walker<'scope, 'env: 'scope, T> {
    scope: &'scope thread::Scope<'scope, 'env>,
    share: &'env Share<'env>,
    walk: &'env Walk<'env, T>,
    found: &'env Mutex<Vec<(usize, Result<T>)>>,
    me: usize,
    /// The end of what this one has claimed.
    reach: Cell<usize>,
}

/// What to do with the next declaration.
#[derive(PartialEq)]
pub(super) enum Turn { Check, State, Leave }

impl<'scope, 'env, T: Send> Walker<'scope, 'env, T> {
    /// The same question about the same declaration has the same answer, since
    /// a walker can have to begin again.
    pub fn turn(&self, i: usize) -> Result<Turn> {
        let share = self.share;
        if share.failed.load(Relaxed) { return Err(invalid("another walker failed")) }
        share.loading.get_or_init(|| share.start.elapsed());
        let ahead = i < self.reach.get();
        let (left, crowded) = (share.left.load(Relaxed), share.crew.busy.load(Relaxed) > share.crew.width);
        if self.me != 1 && !ahead && (left == 0 || crowded) { return Ok(Turn::Leave) }
        if !share.theorems[i] { return Ok(Turn::Check) }
        Ok(match share.owners[i].compare_exchange(0, self.me, Relaxed, Relaxed) {
            Ok(_) => {
                share.left.fetch_sub(1, Relaxed);
                self.reach.set(i + 1);
                self.hire();
                Turn::Check
            }
            Err(owner) if owner == self.me => Turn::Check,
            Err(_) => Turn::State,
        })
    }

    /// Tell the others what a theorem states. Whoever claims one whose proof
    /// decides on its universes has to.
    pub fn publish(&self, i: usize, statement: (u16, Expr)) {
        lock(&self.share.statements).insert(i, statement);
        self.share.news.notify_all();
    }

    /// Wait for that. The one waited for is not further along than here, so two
    /// never wait for each other.
    pub fn statement(&self, i: usize) -> Result<(u16, Expr)> {
        let share = self.share;
        let mut known = lock(&share.statements);
        if let Some(found) = known.get(&i) { return Ok(found.clone()) }
        let _phase = trace::phase("wait for a statement");
        let _idle = share.crew.idle();
        loop {
            if share.failed.load(Relaxed) { return Err(invalid("another walker failed")) }
            if let Some(found) = known.get(&i) { return Ok(found.clone()) }
            known = share.news.wait(known).unwrap_or_else(PoisonError::into_inner);
        }
    }

    /// Whether anyone else walks here. It is settled once all is claimed.
    pub fn alone(&self) -> bool { self.share.walkers.load(Relaxed) == 1 }

    fn hire(&self) {
        let Self { scope, share, walk, found, .. } = *self;
        let crew = share.crew;
        // Another walker has to load the imports first. So one more is due each
        // time that a multiple of that has passed.
        let loading = share.loading.get().map_or(0, Duration::as_nanos);
        let due = if crew.eager { crew.width } else { (share.start.elapsed().as_nanos().saturating_sub(loading) / (PATIENCE * loading).max(1)) as usize };
        while share.left.load(Relaxed) > 0 && crew.busy.load(Relaxed) < crew.width {
            let me = share.walkers.load(Relaxed) + 1;
            if me > due + 1 || share.walkers.compare_exchange(me - 1, me, Relaxed, Relaxed).is_err() { return }
            let busy = crew.at_work();
            nesting::spawn(scope, move || {
                let _busy = busy;
                let _job = trace::job("proofs", || share.name.to_owned());
                Walker { scope, share, walk, found, me, reach: Cell::new(0) }.go()
            });
        }
    }

    fn go(&self) {
        let result = panic::catch_unwind(panic::AssertUnwindSafe(|| (self.walk)(self)));
        // Someone could be waiting for a statement from here.
        if !matches!(result, Ok(Ok(_))) { self.share.fail(); }
        lock(self.found).push((self.me, result.unwrap_or_else(|e| panic::resume_unwind(e))));
    }
}

/// Let one walker begin, and others join. Returns what each came back with,
/// the first one first, and who proved each theorem, counted from zero.
pub(super) fn run<T: Send>(crew: &Crew, name: &str, theorems: &[bool],
    walk: impl for<'w, 'scope, 'env> Fn(&'w Walker<'scope, 'env, T>) -> Result<T> + Sync) -> Result<(Vec<T>, Vec<usize>)>
{
    let share = Share { crew, name, start: Instant::now(), loading: OnceLock::new(), theorems, owners: theorems.iter().map(|_| AtomicUsize::new(0)).collect(),
        left: AtomicUsize::new(theorems.iter().filter(|t| **t).count()), walkers: AtomicUsize::new(1), failed: AtomicBool::new(false),
        statements: Mutex::default(), news: Condvar::new() };
    let found = Mutex::new(Vec::new());
    let mut idle = None;
    thread::scope(|scope| {
        Walker { scope, share: &share, walk: &walk, found: &found, me: 1, reach: Cell::new(0) }.go();
        idle = Some((crew.idle(), trace::phase("wait for helpers")));
    });
    drop(idle);
    let mut found = found.into_inner().unwrap_or_else(PoisonError::into_inner);
    found.sort_by_key(|(me, _)| *me);
    // Whoever failed first makes the others stop.
    let found = found.into_iter().map(|(_, result)| result).collect::<Result<_>>()?;
    Ok((found, share.owners.into_iter().map(|owner| owner.into_inner().saturating_sub(1)).collect()))
}
