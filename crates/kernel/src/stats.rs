//! Inert observational counters (`docs/infrastructure/instrumentation-design.md` §2).
//!
//! Thread-local `Cell<u64>`s that say how much work the checker did — how
//! many conversion queries the syntactic shortcut answered, how many the gate
//! memo answered, how many paid for a value-domain comparison and how each of
//! those failed, how many steps and δ-unfoldings the evaluator spent.
//!
//! Two properties are load-bearing and must stay true of anything added here:
//!
//! 1. **Nothing in the kernel ever reads a counter.** `typing`, `conv`, `eval`
//!    and `reduce` bump; only a caller outside the kernel snapshots. A counter
//!    can therefore never influence a judgment, and deleting this module would
//!    change no answer.
//! 2. **Every bump is a one-liner**, and every counter is declared, bumped and
//!    rendered through the one macro below, so the set is auditable by reading
//!    the list. A bump made per node of a traversal goes through a
//!    [`StatsBatch`], which is the same one-liner and reaches the counter
//!    once.
//!
//! Always compiled, never feature-gated: the build that ships is the build
//! that was measured. The expensive samplers — the `Tc::conv_ty` miss table,
//! its excerpts, `HEATHER_CONV_MISS_TRACE` — stay behind `value-metrics`,
//! because those format terms and these do not.
//!
//! Thread-local by design: a caller measures the checker it drives on its own
//! thread and nothing else.

use std::cell::Cell;

macro_rules! counters {
    ($($(#[$m:meta])* $name:ident),* $(,)? ; peaks: $($(#[$pm:meta])* $peak:ident),* $(,)?) => {
        struct Cells { $($name: Cell<u64>,)* $($peak: Cell<u64>,)* }

        impl Cells {
            const fn new() -> Self {
                Cells { $($name: Cell::new(0),)* $($peak: Cell::new(0),)* }
            }
        }

        thread_local! {
            static CELLS: Cells = const { Cells::new() };
        }

        /// A copyable reading of every counter on this thread.
        #[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
        pub struct Snapshot { $($(#[$m])* pub $name: u64,)* $($(#[$pm])* pub $peak: u64,)* }

        $(
            $(#[$m])*
            #[inline]
            pub fn $name(n: u64) {
                CELLS.with(|c| c.$name.set(c.$name.get().wrapping_add(n)));
            }
        )*

        $(
            $(#[$pm])*
            #[inline]
            pub fn $peak(n: u64) {
                CELLS.with(|c| c.$peak.set(c.$peak.get().max(n)));
            }
        )*

        /// Read every counter on this thread.
        pub fn snapshot() -> Snapshot {
            CELLS.with(|c| Snapshot { $($name: c.$name.get(),)* $($peak: c.$peak.get(),)* })
        }

        /// Zero every counter on this thread.
        pub fn reset() {
            CELLS.with(|c| { $(c.$name.set(0);)* $(c.$peak.set(0);)* });
        }

        /// Open a scope of the peaks: they read zero inside it, and what
        /// they were before is returned for [`peak_scope_close`]. A peak
        /// cannot be differenced like a count, so a scope that wants its own
        /// (a `--timings` row) brackets its work with these, innermost last.
        pub fn peak_scope_open() -> Peaks {
            CELLS.with(|c| Peaks { $($peak: c.$peak.replace(0),)* })
        }

        /// Close a scope [`peak_scope_open`] opened: the enclosing scope's
        /// peaks become the larger of theirs and the inner scope's.
        pub fn peak_scope_close(outer: Peaks) {
            CELLS.with(|c| { $(c.$peak.set(c.$peak.get().max(outer.$peak));)* });
        }

        /// The peaks an enclosing scope had when an inner one opened.
        #[derive(Debug, Default, Clone, Copy)]
        pub struct Peaks { $($peak: u64,)* }

        /// Add another thread's reading into this thread's counters.
        ///
        /// What a deferred kernel gate's join does with a worker's delta
        /// (`docs/kernel/parallel-kernel-gate-design.md` §7), so that a scope still
        /// open on the joining thread accounts for work done off it. Still
        /// inert: this module writes counters and reads them only through
        /// `snapshot`.
        pub fn merge(delta: &Snapshot) {
            CELLS.with(|c| {
                $(c.$name.set(c.$name.get().wrapping_add(delta.$name));)*
                $(c.$peak.set(c.$peak.get().max(delta.$peak));)*
            });
        }

        /// Run `f` with none of its bumps reaching this thread's counters:
        /// for the kernel's debug-only re-verification of a memo hit
        /// (`typing.rs` §The typing memo), which judges again what the hit
        /// skipped. Without it a debug build would count that work, and
        /// which hits are sampled (a thread-local stride, `crate::checks`)
        /// would move the counts. Still inert: the counters are restored,
        /// never read by a judgment.
        ///
        /// A bump batched outside the cells ([`StatsBatch`]) is dropped
        /// where it is made while `f` runs, since restoring the cells could
        /// not take it back once its batch flushed.
        #[cfg(debug_assertions)]
        pub(crate) fn unobserved<T>(f: impl FnOnce() -> T) -> T {
            struct Observe(bool);
            impl Drop for Observe {
                fn drop(&mut self) {
                    UNOBSERVED.with(|u| u.set(self.0));
                }
            }
            let saved = snapshot();
            let _observe = Observe(UNOBSERVED.with(|u| u.replace(true)));
            let out = f();
            CELLS.with(|c| { $(c.$name.set(saved.$name);)* $(c.$peak.set(saved.$peak);)* });
            out
        }

        impl Snapshot {
            /// The counters' column names, in the order [`Snapshot::values`]
            /// reports them.
            pub const NAMES: &'static [&'static str] = &[$(stringify!($name),)* $(stringify!($peak),)*];

            /// This snapshot minus an earlier one: what happened in between.
            /// A peak is not a difference: it is this reading's, which is the
            /// scope's own when the scope opened with [`peak_scope_open`].
            pub fn since(&self, earlier: &Snapshot) -> Snapshot {
                let _ = earlier;
                Snapshot { $($name: self.$name.wrapping_sub(earlier.$name),)* $($peak: self.$peak,)* }
            }

            /// Two readings added column-wise — one row's own numbers plus
            /// what a worker did for it. Peaks take the larger.
            pub fn plus(&self, other: &Snapshot) -> Snapshot {
                Snapshot { $($name: self.$name.wrapping_add(other.$name),)* $($peak: self.$peak.max(other.$peak),)* }
            }

            /// The counters in [`Snapshot::NAMES`] order.
            pub fn values(&self) -> Vec<u64> {
                vec![$(self.$name,)* $(self.$peak,)*]
            }
        }
    };
}

counters! {
    /// Calls to the gate entry point `typing::check_term` (and its profiled
    /// twin) — one per proof obligation the kernel was actually asked to
    /// judge. The one counter here that is about the *caller's* schedule
    /// rather than the checker's internals: a verdict the serial replay
    /// reused (`docs/kernel/parallel-kernel-gate-design.md` §5.2) is a call that did
    /// not happen, and this column is how a test says so.
    check_terms,
    /// `Tc::conv_ty` queries answered by the syntactic reflexivity test.
    conv_shortcut_hits,
    /// `Tc::conv_ty` queries answered by the gate's cross-head memo.
    conv_memo_hits,
    /// `Tc::conv_ty` queries that paid for a value-domain comparison.
    conv_misses,
    /// Misses that failed for **exhausted fuel or depth** rather than for a
    /// real mismatch. Kept apart from `conv_not_convertible` because the two
    /// call for opposite responses: more budget against a better spelling
    /// (`issues/generated-proof-cost-diagnostics.md`).
    conv_out_of_fuel,
    /// Misses that failed on a genuine mismatch.
    conv_not_convertible,
    /// Fuel units the evaluator spent — one per reduction step.
    eval_steps,
    /// Definition unfoldings (δ-steps) the evaluator performed.
    eval_delta_steps,
    /// Re-entries of the evaluator's trampoline.
    eval_drives,
    /// Projections of an application `k y` answered by the value a sibling
    /// projection of the same application already computed
    /// (`Eval::eval_projected`): a tier-2 function child's tree and proof
    /// sharing one evaluation of the child.
    shared_apps,
    /// Nodes the `shift_global` traversal visited — every rescoping of a
    /// global's body, type or context into the ambient Ψ pays one per node
    /// (`issues/refl-theorem-step-cost.md`: the copying a fuel pin cannot
    /// see).
    shift_global_nodes,
    /// Nodes the local shift and the local substitutions (`shift_local`,
    /// `apply_local`, `inst_top`) visited, skipped and memoized ones
    /// included. Its growth against the shared size of what they were given
    /// is the tree/DAG gap `issues/subst-shared-node-memo.md` closes.
    local_subst_nodes,
    /// Shared nodes a substitution traversal answered from its per-call memo
    /// (`subst.rs` §Keeping a shared DAG shared): one per second (or later)
    /// path into the same node at the same depths.
    subst_memo_hits,
    /// Pairs of distinct nodes that `==` on `Term`/`Type` compared
    /// (`syntax_eq.rs`): the structural equality behind the conversion
    /// shortcut and the elaborator's `refl` test, pointer-equal children
    /// not counted. Its growth against the shared size of the two sides is
    /// the tree/DAG gap `issues/kernel-equality-walks-dags-as-trees.md`
    /// closes.
    syntax_eq_nodes,
    /// Second (or later) paths into a pair of shared nodes that one `==`
    /// call had already found equal, answered from its memo (`syntax_eq.rs`).
    syntax_eq_memo_hits,
    /// Judgments the kernel checker answered from its typing memo
    /// (`typing.rs` §The typing memo): one per second (or later) path into
    /// the same node in the same scope, the node's whole subtree unvisited.
    typing_memo_hits,
    /// Definition bodies rescoped by `Defs::body` — one per `GlobalCache`
    /// body fill, i.e. per (definition, gate call) pair that unfolded it.
    delta_body_rescopes,
    /// Sealed proofs unsealed at a stuck elimination (`crate::unseal`): one
    /// per unsealing, so a theorem a check projects twice counts twice.
    sealed_unfolds,
    /// Lazily kept sealed proofs loaded from their source (a module image's
    /// encoding: `term::SealedProof`): one per proof per run, on the thread
    /// that first needed it.
    sealed_loads,
    /// Occurrences of `u^δ` / `U^δ` whose typing or conversion rule read the
    /// binding's declared context and type rescoped into the ambient Ψ. One
    /// per **occurrence**: the rescoping itself is memoized per (Ψ,
    /// `GlobalVar`) in `reduce::GlobalCache`, so this is demand and
    /// `shift_global_nodes` is the work it caused.
    global_ref_rescopes,
    /// Binding signatures actually rescoped — one per `GlobalCache` signature
    /// fill, i.e. per (binding, Ψ) pair some occurrence demanded. The work
    /// behind `global_ref_rescopes`, which is the demand.
    global_sig_rescopes,
    /// `pair@` / `inl@` / `inr@` / `fst@` / `snd@` nodes the checker judged —
    /// the **checked spellings** of `docs/elaborator/intro-by-type-design.md`, whose
    /// annotation is the un-reduced type the elaborator had rather than the
    /// reduct's components. One per typing rule fired, so it counts the
    /// forms a gate actually met and not the ones a source happens to
    /// contain.
    ///
    /// Zero on a run whose elaborator emits none of the forms, so
    /// `scripts/perf ab --marker intro_at_nodes` can tell a binary that emits
    /// them from one that does not.
    intro_at_nodes,
    /// `ITy::Sel` nodes the value machine evaluated
    /// (`docs/elaborator/intro-by-type-design.md` §3.3, §3.7). Every conversion miss
    /// and every view of a selection re-evaluates the description's chain in
    /// a fresh per-query arena — linear in the nesting, against the
    /// rewriter's `3.5ⁿ` per query, but paid again per query. Read beside
    /// `conv_misses`: if the re-evaluation dominates, the fix is a
    /// declaration-scoped memo.
    sel_evals,
    /// Selections **spelled** — `Tc::materialize` calls
    /// (`docs/elaborator/intro-by-type-design.md` §3.5). This is the rewriter running
    /// on an `@`-derived type, the exponential object descriptions avoid,
    /// so a workload reaching it is seen and not guessed. Called from
    /// `Tc::tm_infer_syn` (the λ inference arms), `Tc::whnf` of a
    /// description, and the refusal note.
    ity_materialized,
    /// Steps of the substitution reducer (`reduce::step_term_delta`,
    /// `step_type_delta`), whoever asked: the elaborator's `whnf` after the
    /// value probe, `omega`'s reduce-and-name, the kernel's reference
    /// domain. Each step rewrites the term, so a workload that takes many is
    /// paying by substitution for what the value machine shares
    /// (`issues/small-step-reducer-on-computed-terms.md`).
    reduce_steps,
    /// Native frames those steps stood on (`reduce::Frames::enter`): one per
    /// blocked head or scrutinee a step walked through to reach its redex,
    /// each of which the step then rebuilds. `reduce_frames / reduce_steps`
    /// is the mean depth of the redex; steps times depth is the reducer's
    /// quadratic term.
    reduce_frames,
    ;
    peaks:
    /// The most bytes one query's value arena held when it was released
    /// (`ValueArena::bytes`): the memory a single conversion or evaluation
    /// took, which [`crate::eval::ARENA_BYTES_LIMIT`] bounds. A peak, not a
    /// count: a scope's is the largest of its queries', so a `--timings`
    /// row names the declaration that came near the limit
    /// (`issues/kernel-memory-outruns-fuel.md`).
    arena_peak_bytes,
}

#[cfg(debug_assertions)]
thread_local! {
    /// Whether this thread is inside [`unobserved`].
    static UNOBSERVED: Cell<bool> = const { Cell::new(false) };
}

/// One counter's bumps, kept beside a hot loop and added to the counter
/// once, when the batch is dropped: a traversal that visits millions of
/// nodes holds one of these in its state instead of touching a thread-local
/// per node.
///
/// A batch outlives the calls that bump it, which is the trap it exists to
/// close. A debug build's self-checks derive again what the kernel already
/// acted on, *through the same traversal state*, and must leave every
/// counter as a release build would ([`unobserved`],
/// `crate::checks::rederive`); restoring the cells afterwards does nothing
/// for a bump still sitting in a batch. So [`StatsBatch::bump`] itself
/// counts nothing inside [`unobserved`], which every re-derivation runs
/// under, and a counter batched this way cannot leak a check's own walk
/// whatever its owner does (`deep_terms::
/// verifying_every_skip_is_flat_shared_and_uncounted`).
///
/// Inert like the counters: nothing reads a batch but its own flush.
pub(crate) struct StatsBatch {
    pending: u64,
    counter: fn(u64),
}

impl StatsBatch {
    /// An empty batch for `counter`, one of this module's bump functions
    /// (`stats::local_subst_nodes`).
    #[inline(always)]
    pub(crate) fn new(counter: fn(u64)) -> StatsBatch {
        StatsBatch { pending: 0, counter }
    }

    /// Count one, unless this thread is inside [`unobserved`]: every
    /// re-derivation of the kernel's self-checks is
    /// (`crate::checks::rederive` runs its closure under it), so a batch
    /// needs no second question to stay out of one. Release builds have no
    /// self-checks and no test here.
    #[inline(always)]
    pub(crate) fn bump(&mut self) {
        #[cfg(debug_assertions)]
        if UNOBSERVED.with(|u| u.get()) {
            return;
        }
        self.pending += 1;
    }
}

impl Drop for StatsBatch {
    #[inline]
    fn drop(&mut self) {
        if self.pending != 0 {
            (self.counter)(self.pending);
        }
    }
}

/// How often each global was read by the evaluator on this thread, by its
/// place in Ψ, while a profile is on: which definitions an evaluation
/// spends its references in (`HEATHER_READ_PROFILE`, a compile's reads).
/// Off, a reference pays one relaxed load.
static PROFILING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

thread_local! {
    static PROFILE: std::cell::RefCell<Vec<u64>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Start counting global references, from zero.
pub fn profile_start() {
    PROFILE.with(|p| p.borrow_mut().clear());
    PROFILING.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// Count one reference to the global at `place`, where a profile is on.
#[inline]
pub fn profile_global(place: impl FnOnce() -> Option<usize>) {
    if !PROFILING.load(std::sync::atomic::Ordering::Relaxed) { return; }
    let Some(place) = place() else { return };
    PROFILE.with(|p| {
        let mut counts = p.borrow_mut();
        if counts.len() <= place { counts.resize(place + 1, 0); }
        counts[place] += 1;
    });
}

/// Stop counting, and the counts: each global referenced, most first.
pub fn profile_take() -> Vec<(usize, u64)> {
    PROFILING.store(false, std::sync::atomic::Ordering::Relaxed);
    let mut counts: Vec<(usize, u64)> = PROFILE.with(|p| p.borrow().iter().copied().enumerate().filter(|(_, n)| *n > 0).collect());
    counts.sort_by(|a, b| b.1.cmp(&a.1));
    counts
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A batch reaches its counter once, when it is dropped, and what a
    /// self-check's re-derivation bumps through it never does, although the
    /// batch outlives the re-derivation.
    #[test]
    fn a_batch_counts_nothing_of_a_rederivation() {
        let before = snapshot().local_subst_nodes;
        let mut batch = StatsBatch::new(local_subst_nodes);
        batch.bump();
        batch.bump();
        assert_eq!(snapshot().local_subst_nodes, before, "nothing reaches the counter before the flush");
        #[cfg(debug_assertions)]
        for claim in [crate::checks::Claim::Skip, crate::checks::Claim::Kept] {
            crate::checks::rederive(claim, || {
                batch.bump();
                // Nested, as a check met inside a check is.
                unobserved(|| batch.bump());
                batch.bump();
            });
        }
        batch.bump();
        drop(batch);
        assert_eq!(snapshot().local_subst_nodes, before + 3);
        // An empty batch flushes nothing.
        drop(StatsBatch::new(shift_global_nodes));
        assert_eq!(snapshot().local_subst_nodes, before + 3);
    }
}
