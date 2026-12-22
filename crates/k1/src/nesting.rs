//! How deeply the recursive walks may nest.
//!
//! The limit only keeps the Rust stack from overflowing. Reaching it is a
//! resource error, so its value never decides whether a term is accepted as
//! correct, only whether a deep one is decided at all. It belongs to the
//! running thread: 160 levels fit any ordinary stack, and [deep] and [spawn]
//! run work on a thread whose stack holds many more.
use std::{cell::Cell, thread};

const USUAL: usize = 160;
const DEEP: usize = 4000;
const STACK: usize = 128 << 20;

thread_local! { static LIMIT: Cell<usize> = const { Cell::new(USUAL) } }

/// The number of nested calls allowed on this thread.
pub fn limit() -> usize { LIMIT.get() }

/// Run a computation on a thread of its own, with room for deep terms.
pub fn deep<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    thread::scope(|scope| match start(scope, DEEP, STACK, f).join() {
        Ok(value) => value,
        Err(panic) => std::panic::resume_unwind(panic),
    })
}

/// Start a scoped worker with the limit and the stack of the current thread.
pub fn spawn<'scope, T: Send + 'scope>(
    scope: &'scope thread::Scope<'scope, '_>, f: impl FnOnce() -> T + Send + 'scope,
) -> thread::ScopedJoinHandle<'scope, T> {
    let limit = limit();
    if limit == USUAL { scope.spawn(f) } else { start(scope, limit, STACK, f) }
}

fn start<'scope, T: Send + 'scope>(
    scope: &'scope thread::Scope<'scope, '_>, limit: usize, stack: usize,
    f: impl FnOnce() -> T + Send + 'scope,
) -> thread::ScopedJoinHandle<'scope, T> {
    thread::Builder::new().stack_size(stack).spawn_scoped(scope, move || { LIMIT.set(limit); f() })
        .expect("a thread for deep terms")
}
