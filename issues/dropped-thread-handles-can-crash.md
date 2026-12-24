---
title: "`heather` can end with a segmentation fault, since nobody joins its threads"
status: open
labels: [bug,crash,driver]
area: infrastructure
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Seen once, in a full run of the tests on `0a3de40bf`: one of the `heather build` commands in
`a_function_without_code_is_refused_with_the_reason` (`crates/k1-cli/tests/objects.rs`) ended without a word. The same
command gives its message when it's run again, and the test passes. The kernel log says what happened:

    heather[11906]: segfault at 7fa57fffe9c8 ip 00007fa5a669da60 … in libc.so.6[9da60,…]

That instruction is in `pthread_detach` of glibc 2.39 (Ubuntu 24.04):

    9da55:  lock cmpxchg [rdi+0x620], rdi     the thread is detached now
    9da60:  test BYTE PTR [rdi+0x308], 0x10   is it already ending?

If the thread ends between the two, it frees its own stack, and `rdi` is on that stack. Usually glibc keeps the stack for the
next thread, so the read is harmless. It keeps 40 MB of them at most, and ours are larger.

Rust calls `pthread_detach` when the handle of a thread is dropped before `join`, also for a scoped thread. Three places do that:

- `crates/k1-modules/src/schedule.rs`, `nesting::spawn(scope, …)` for each module. Modules that are quickly done make it likely.
- `crates/k1-modules/src/together.rs`, `Walker::hire`.
- `crates/k1-lsp/src/worker.rs`, `nesting::spawn(self.scope, …)`.

A handle that is joined can't have this. So `schedule.rs` keeps its handles until the end of the scope and joins those that
are finished, and `hire` puts its handle in a list that `run` joins. `heather_k1::nesting::spawn` could have
`#[must_use]`, so that the next place doesn't forget it.

## Done when

No `heather` thread is detached: `strace -f` can't show it, but a breakpoint on `pthread_detach` in a check of `lib/native` is never hit.
