//! Proving one module on several threads.
//!
//! Nothing can depend on how a theorem is proved, so the proofs of a module
//! can be found side by side. Each walker goes over the module in order. It
//! claims every theorem that no other has claimed and proves it, and takes the
//! rest as they are stated. A thread that has nothing else to do joins the
//! walkers of a module that is taking a while. It gets a copy of what one of
//! them has so far, and goes on from there.
//!
//! In the end all walkers must have found the same definitions and the same
//! statements, and each proof comes from the walker that claimed it. If they
//! differ, the module is checked again by one. If one finds an error, the others
//! go on until there, and the first error counts. So the outcome, and what is
//! written to the cache, never depends on timing.
use super::{Result, invalid, io::Error, trace};
use heather_k1::nesting;
use heather_k1::Expr;
use std::{cell::Cell, collections::BTreeMap, panic, sync::{Condvar, Mutex, MutexGuard, OnceLock, PoisonError, atomic::{AtomicUsize, Ordering::Relaxed}}, thread, time::{Duration, Instant}};

/// The threads of one build.
pub(super) struct Crew {
    pub width: usize,
    /// How many are at work.
    busy: AtomicUsize,
    /// How many there are, with those that wait for others.
    all: AtomicUsize,
    /// Whether to let others join a module at once.
    pub eager: bool,
}

impl Crew {
    pub fn new(width: usize) -> Self { Self { width, busy: AtomicUsize::new(0), all: AtomicUsize::new(0), eager: false } }
    pub fn at_work(&self) -> Busy<'_> { self.busy.fetch_add(1, Relaxed); self.all.fetch_add(1, Relaxed); Busy(self) }
    /// Whether there is work for one more thread. Each has a large stack, so
    /// those that wait count too.
    fn has_room(&self) -> bool { self.busy.load(Relaxed) < self.width && self.all.load(Relaxed) < self.width * 3 / 2 }
    fn idle(&self) -> Idle<'_> { self.busy.fetch_sub(1, Relaxed); Idle(self) }
}
pub(super) struct Busy<'c>(&'c Crew);
impl Drop for Busy<'_> { fn drop(&mut self) { self.0.busy.fetch_sub(1, Relaxed); self.0.all.fetch_sub(1, Relaxed); } }
/// A thread at work that waits for others meanwhile.
struct Idle<'c>(&'c Crew);
impl Drop for Idle<'_> { fn drop(&mut self) { self.0.busy.fetch_add(1, Relaxed); } }

/// One more walker is due each time that this many times what loading the
/// imports took has passed.
const PATIENCE: u128 = 1;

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
    /// The first declaration with an error so far.
    failed: AtomicUsize,
    /// The universes and the type of theorems whose proof decides on them.
    statements: Mutex<BTreeMap<usize, (u16, Expr)>>,
    news: Condvar,
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> { mutex.lock().unwrap_or_else(PoisonError::into_inner) }

impl Share<'_> {
    fn fail(&self, at: usize) {
        // With the lock, so that nobody begins to wait just now.
        let _known = lock(&self.statements);
        self.failed.fetch_min(at, Relaxed);
        self.news.notify_all();
    }
}

type Walk<'env, F, T> = dyn for<'w, 'scope> Fn(&'w Walker<'scope, 'env, F, T>, Option<F>) -> Result<T> + Sync + 'env;

/// One thread's way through a module. It begins at an `F`, or at the start.
pub(super) struct Walker<'scope, 'env: 'scope, F, T> {
    scope: &'scope thread::Scope<'scope, 'env>,
    share: &'env Share<'env>,
    walk: &'env Walk<'env, F, T>,
    found: &'env Mutex<Vec<(usize, T)>>,
    errors: &'env Mutex<BTreeMap<usize, Error>>,
    me: usize,
    /// The declaration that it is at.
    at: Cell<usize>,
    /// The end of what this one has claimed.
    reach: Cell<usize>,
}

/// What to do with the next declaration.
#[derive(PartialEq)]
pub(super) enum Turn { Check, State, Leave }

impl<'scope, 'env, F: Send + 'scope, T: Send> Walker<'scope, 'env, F, T> {
    /// The same question about the same declaration has the same answer, since
    /// a walker can have to begin again.
    pub fn turn(&self, i: usize) -> Result<Turn> {
        let share = self.share;
        self.at.set(i);
        if share.failed.load(Relaxed) <= i { return Err(invalid("another walker failed")) }
        share.loading.get_or_init(|| share.start.elapsed());
        let ahead = i < self.reach.get();
        let (left, crowded) = (share.left.load(Relaxed), share.crew.busy.load(Relaxed) > share.crew.width);
        if self.me != 1 && !ahead && (left == 0 || crowded) { return Ok(Turn::Leave) }
        if !share.theorems[i] { return Ok(Turn::Check) }
        Ok(match share.owners[i].compare_exchange(0, self.me, Relaxed, Relaxed) {
            Ok(_) => {
                share.left.fetch_sub(1, Relaxed);
                self.reach.set(i + 1);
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
            if share.failed.load(Relaxed) <= i { return Err(invalid("another walker failed")) }
            if let Some(found) = known.get(&i) { return Ok(found.clone()) }
            known = share.news.wait(known).unwrap_or_else(PoisonError::into_inner);
        }
    }

    /// Whether anyone else walks here. It is settled once all is claimed.
    pub fn alone(&self) -> bool { self.share.walkers.load(Relaxed) == 1 }

    /// Let another walker join if one is due. `fork` makes the place where it
    /// begins, which has to be the same as where this one is.
    pub fn hire(&self, fork: impl FnOnce() -> F) {
        let Self { scope, share, walk, found, errors, .. } = *self;
        let crew = share.crew;
        let loading = share.loading.get().map_or(0, Duration::as_nanos);
        let due = if crew.eager { crew.width } else { (share.start.elapsed().as_nanos().saturating_sub(loading) / (PATIENCE * loading).max(1)) as usize };
        // After an error the theorems behind it stay unclaimed, and need nobody. A
        // helper comes here before it hears of the error, and would hire the next.
        if share.failed.load(Relaxed) != usize::MAX { return }
        if share.left.load(Relaxed) == 0 || !crew.has_room() { return }
        let me = share.walkers.load(Relaxed) + 1;
        if me > due + 1 || share.walkers.compare_exchange(me - 1, me, Relaxed, Relaxed).is_err() { return }
        let busy = crew.at_work();
        let copying = trace::phase("copy for a helper");
        let fork = fork();
        drop(copying);
        nesting::spawn(scope, move || {
            let _busy = busy;
            let _job = trace::job("proofs", || share.name.to_owned());
            Walker { scope, share, walk, found, errors, me, at: Cell::new(0), reach: Cell::new(0) }.go(Some(fork))
        });
    }

    fn go(&self, fork: Option<F>) {
        let result = panic::catch_unwind(panic::AssertUnwindSafe(|| (self.walk)(self, fork)));
        let at = self.at.get();
        let failed = match result {
            Ok(Ok(found)) => { lock(self.found).push((self.me, found)); return }
            // One that stops because of another's error comes after that one.
            Ok(Err(e)) => { lock(self.errors).entry(at).or_insert(e); None }
            Err(panic) => Some(panic),
        };
        // Someone could be waiting for a statement from here.
        self.share.fail(at);
        if let Some(panic) = failed { panic::resume_unwind(panic) }
    }
}

/// Let one walker begin, and others join. Returns what each came back with,
/// the first one first, and who proved each theorem, counted from zero.
pub(super) fn run<F: Send, T: Send>(crew: &Crew, name: &str, theorems: &[bool],
    walk: impl for<'w, 'scope, 'env> Fn(&'w Walker<'scope, 'env, F, T>, Option<F>) -> Result<T> + Sync) -> Result<(Vec<T>, Vec<usize>)>
{
    let share = Share { crew, name, start: Instant::now(), loading: OnceLock::new(), theorems, owners: theorems.iter().map(|_| AtomicUsize::new(0)).collect(),
        left: AtomicUsize::new(theorems.iter().filter(|t| **t).count()), walkers: AtomicUsize::new(1), failed: AtomicUsize::new(usize::MAX),
        statements: Mutex::default(), news: Condvar::new() };
    let (found, errors) = (Mutex::new(Vec::new()), Mutex::new(BTreeMap::new()));
    let mut idle = None;
    thread::scope(|scope| {
        Walker { scope, share: &share, walk: &walk, found: &found, errors: &errors, me: 1, at: Cell::new(0), reach: Cell::new(0) }.go(None);
        idle = Some((crew.idle(), trace::phase("wait for helpers")));
    });
    drop(idle);
    let mut found = found.into_inner().unwrap_or_else(PoisonError::into_inner);
    found.sort_by_key(|(me, _)| *me);
    if let Some((_, e)) = errors.into_inner().unwrap_or_else(PoisonError::into_inner).pop_first() { return Err(e) }
    Ok((found.into_iter().map(|(_, found)| found).collect(), share.owners.into_iter().map(|owner| owner.into_inner().saturating_sub(1)).collect()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The walkers meet the error before anyone claims the theorem behind it. A helper
    /// that begins there may hire one more, but not after it could know of the error.
    #[test]
    fn helpers_end_after_an_error() {
        let crew = Crew::new(4);
        let _busy = crew.at_work();
        let helpers = AtomicUsize::new(0);
        let result = run(&crew, "client", &[true, true], |walker, fork: Option<()>| {
            if fork.is_some() { assert!(helpers.fetch_add(1, Relaxed) < 1000, "each helper hires the next") }
            // As `lazy` does it: first more hands, and then the next declaration.
            for i in 0..2 {
                if fork.is_none() && i == 0 { walker.turn(0)?; thread::sleep(Duration::from_millis(5)); }
                walker.hire(|| ());
                walker.turn(i)?;
                if walker.me == 1 { return Err(invalid("the first theorem is wrong")) }
                thread::sleep(Duration::from_millis(20));
            }
            Ok(())
        });
        let error = result.err().unwrap().to_string();
        assert!(error.contains("the first theorem is wrong"), "{error}");
    }
}
