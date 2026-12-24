//! Cooperative cancellation for long checks (used by `heather lsp`).
//!
//! When no thread has installed a cancellation scope, `ACTIVE` is zero and
//! [`stopped`] is a single relaxed atomic load, adding no measurable overhead
//! to batch checks (`heather check`).
use std::cell::RefCell;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::time::Instant;

static ACTIVE: AtomicUsize = AtomicUsize::new(0);

struct ScopeState {
    flag: Arc<AtomicBool>,
    deadline: Option<Instant>,
}

thread_local! {
    static CURRENT: RefCell<Option<ScopeState>> = const { RefCell::new(None) };
}

/// Restores the previous thread-local cancellation scope on drop.
pub struct Guard {
    prev: Option<ScopeState>,
}

/// Install `flag` and an optional wall-clock `deadline` on the current thread.
pub fn scope(flag: Arc<AtomicBool>, deadline: Option<Instant>) -> Guard {
    ACTIVE.fetch_add(1, Relaxed);
    let prev = CURRENT.with(|cell| cell.borrow_mut().replace(ScopeState { flag, deadline }));
    Guard { prev }
}

impl Drop for Guard {
    fn drop(&mut self) {
        CURRENT.with(|cell| *cell.borrow_mut() = self.prev.take());
        ACTIVE.fetch_sub(1, Relaxed);
    }
}

/// Whether any thread currently has an active cancellation scope.
#[inline]
pub fn is_active() -> bool {
    ACTIVE.load(Relaxed) != 0
}

/// Whether the current thread's check has been cancelled or reached its deadline.
#[inline]
pub fn stopped() -> bool {
    if ACTIVE.load(Relaxed) == 0 {
        return false;
    }
    CURRENT.with(|cell| {
        cell.borrow().as_ref().is_some_and(|s| {
            s.flag.load(Relaxed) || s.deadline.is_some_and(|d| Instant::now() >= d)
        })
    })
}
