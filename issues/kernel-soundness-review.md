---
title: Review the kernel for proofs of False and judgments accepted without being what they say
status: open
labels: [kernel,soundness]
area: kernel
created: 2026-12-07
updated: 2026-12-16
---

A review of `crates/kernel` for the two failures that matter most in a
kernel: a closed proof of `False`, and a judgment that is accepted without
being what it says (a verdict that depends on sharing, a cache replayed where
it does not hold, an acceleration that computes another function than the
term it stands for). Asked for by Minus, 2026-12-07.

The method that found things: take one shortcut at a time (a memo, a skipped
premise, an accelerated class), state what must be true for it to be sound,
and build by hand the term on the boundary where that is false. Every finding
below was a shortcut whose justification was true in the common case and
unstated about the rest. Hand-built terms matter: none of the three fixed
findings came with a surface repro (one was searched for and not found, one
is out of the elaborator's reach today, one was not tried), and the kernel's
claim is about what `check_term` accepts.

## Found so far

- [[conv-verdict-memo-crosses-scopes]]: conversion's verdict memo was keyed
  without the scope; two binder bodies sharing one node gave a closed
  inhabitant of `Empty`. Fixed.
- [[checked-lambda-domain-skips-code-layer]]: the checking λ took its domain
  from the expected Π unjudged at layer c and under `box`; a layer-p type
  variable in code gave a closed proof of `0 = 1`. Fixed.
- [[transducer-dependent-state-enumeration]]: the bit-transducer tabulated a
  dependent state argument by position in the wrong enumeration; `refl`
  proved a false equation between bits. Fixed.
- [[natlit-in-code-is-not-its-unary-spelling]]: `NatLit` in a box payload is
  read as `Succ` by the recursor and told from it by code equality; subject
  reduction fails. Open; no route to `False` found.
- [[conv-elim-squash-congruence-motive-scope]]: the congruence arm for two
  stuck `elim_squash` inferred their type with the motive opened one binder
  too deep, so the motive's `z` read a fresh variable and not the scrutinee
  (and the rewriter's arithmetic underflowed). Reached on well-typed input by
  the machine; the wrong type has no reader today, so no verdict changed.
  Fixed, with a scope assertion in the value domain's `inst_ty`.

## Owed by the fixes

- [[soundness-fixes-x86-fuel-regression]]: with the fixes in,
  `lib/std/arch/x86_64/x86_64.hthr` ran out of kernel fuel in several
  `decode_*_complete` proofs because `Env::push_entry` minted a fresh
  `scope_id` per push. Fixed by interning `(parent_scope_id, vty.scope_key(),
  level)` in `ValueArena::push_scope_id`. Closed.

## Covered, nothing found

Read against their soundness arguments, with probes where a boundary could
be built:

- typing's memo tables and their keep-alives (no address reuse), the
  closed-type memo against `wk` tails, level well-formedness and `ω`, the
  local substitution rule, the layer gates of `U^δ` / `u^δ` / the modal
  formers, the draining of deferred premises, the prefix a definition is
  checked in;
- every code-recursor β-rule against its branch telescope, at two motive
  shapes (now `recursor_beta_preserves_types_*` in
  `crates/kernel/tests/modal_fragment.rs`);
- the affine, window and synchronous fold classes at their boundaries
  against the rewriter (`crates/kernel/tests/eval_acceleration_boundaries.rs`);
- at the surface: axiom reporting (`--deny-axioms`, `heather axioms`), the
  `partial fn` encoding, positivity and termination refusals, the library's
  `SquashOut` instances.

Second session (2026-12-08), read the same way:

- **the rest of conversion**: the verdict memo's keys (scope ids, `Ψ` by
  length) and the closed-pair caches, the provisional and deferred memo
  entries (`premises.rs`), `unseal.rs` / `withheld.rs` / `recording.rs`,
  every `tm_nf` arm (the η arms, the irrelevance arms at `sEq`, `sEmpty`,
  `Squash`, `Empty` and their side conditions) and every `tm_ne` congruence
  arm against its typing rule — the `elim_squash` finding above is from this
  pass, and the scope arguments of the other thirty motive instantiations
  were read against the same contract;
- **the squash and strict-proposition rules** in `typing.rs` (`J`, `SRefl`,
  `Squash`, `elim_sEmpty`, `elim_squash` into `∥M∥` only, `unsquash_empty`)
  and their β-rules in the machine;
- **the sealed-proof boundary**: `GlobalCtx::commit_sealed`,
  `Defs::sealed_body`, and the elaborator's `gate_bodied` — the proof that is
  sealed is the term the gate checked, against the statement, at layer c;
- **bit packing**: `eval/bits.rs` (the bit criterion, `bit_of`,
  `pack_bit_prefix`) and `bit_vec_eq` in the Σ-η arm;
- **the core kernel** (`crates/core-kernel`, all of `expr`, `subst`,
  `reduce`, `conv`, `check`, `wire`): binder counts in the two traversals,
  the `loose_bvars` early exits, every ι-rule against its step telescope,
  the irrelevance arms, `check_env`'s scoping, fuel skips and dependency
  poisoning, the wire decoder's depth cap. Nothing found. One thing to know
  about its untrusted bridge (`crates/cli/src/export_k0.rs`): without
  `--strict`, `export-k0 --check` succeeds when nothing was *rejected*, so a
  requested root that was skipped for fuel, or that depends on a skipped
  declaration, still exits 0 (the counts are printed). `--strict` is the
  mode that means "every root was verified".

## Seen on the way, not the kernel

- [[library-fails-from-source-bitvec-signed-omega]]: at master 2d528e6 the
  library does not check from source (`omega` stuck in
  `lib/std/bitvec/bitvec_signed.hthr`). A kernel change invalidates every
  cached image, which is how a `--fast` run on this review's branch met it;
  the same failure reproduces with the kernel sources restored.

## Fuzzers added

Two differential fuzzers now stand behind the evaluator's accelerations. Each
generates well-typed closed folds with one meaning, computes it with an
interpreter that shares nothing with the kernel, and asks conversion to
accept the true value and refuse a false one in both orders; small instances
also go to the rewriter (`conv::oracle`), so a disagreement names which of
the three is alone. Failures print a seed and the program in the test's own
notation.

- `crates/kernel/tests/eval_fold_fuzz.rs`: `Nat` folds — affine trees,
  windows, synchronous two-counter folds, peeled steps, nested folds, the
  near misses of each — closed, and open (two spellings of one function must
  get the same verdict in both orders, and a refused pair must differ at some
  instance). Hunts at 150× the default: 360K closed programs and 675K open
  pairs, no disagreement.
- `crates/kernel/tests/eval_bitfold_fuzz.rs`: width folds over bit vectors —
  random truth tables over one to three peeled vectors, up to two finite
  states and a carried `Nat`, producing a word, a finite value or a number,
  in each of the wrapper spellings a word has; steps that are *not* Mealy
  machines (a bit that depends on the width's parity, permuted or constant
  tails, a post-processed or doubly-called recursive result); and
  `bitvec::ofNat`'s shape, a word read off a number through random window
  folds and their near misses (`probe_nat_state`, `NatRead`). A third test
  there checks by cost that the generated shapes are ones the classifier
  takes, so the sweeps cannot pass vacuously. The default
  run compares 2.3K width folds and 2.2K words off a number. A hunt at 60×
  (`BITFOLD_FUZZ_SCALE=60`): 139K width folds (59K of them also by the
  rewriter) and 134K words off a number (20K also by the rewriter), no
  disagreement.

`BITFOLD_FUZZ_SCALE` / `FOLD_FUZZ_SCALE` multiply the seeds, `*_SEED` replays
one, `*_TRACE` prints each program.

## Not yet covered

Each is a unit of work for this issue:

- **Substitution, bounds and syntactic equality**: `subst`, the cached
  free-variable bounds in `rc.rs` / `bounds.rs` (a wrong bound makes a
  substitution skip a subterm), `syntax_eq.rs`'s `PairMemo` and head check,
  `level.rs`'s canonical one-word levels. Of these, `rc.rs`, `bounds.rs`,
  `shape.rs` and `syntax_eq.rs` were read in the second session with nothing
  found, without boundary probes — for `syntax_eq.rs`: no field is skipped,
  the head check only refuses, and the one `PairMemo` that outlives a single
  comparison (`Conv::syntax_memo`) is only ever given closure bodies, which
  the arena keeps for the whole query (a closure's forced value is written
  beside its syntax, not over it; the one comparison of a temporary uses a
  local memo). `subst` and `level.rs` are still owed.
- **Replay without the kernel**: the semantic image and `decl-cache` paths
  ("kernel-rechecked or vouched for"), whether a crafted or stale image can
  stand in for a checked declaration, and whether the axiom audit sees every
  axiom-like entry. The sealed-proof half of this boundary is covered above.
- **The run arithmetic itself**: `value/algebra.rs` and `value/program.rs`
  (`AffineTree::iterate`, `ContextProgram`) and `eval/runs.rs` were fuzzed
  through the folds above but not read line by line; numbers past `2^40`
  are outside what the fuzzers' interpreters follow.
- **Second pass over "skipped because presupposed"** sites in `typing.rs`
  against `typeof(i) ≠ i` and `under_box`, the pattern of the λ finding.
- **Image hash-consing as a source of sharing**: the image writer shares
  structurally equal subterms; any kernel fast path keyed on node identity
  should be checked for "equal syntax in two typing contexts".
- **The less-travelled formers**: `M` / `out` / `corec`, `IWf`, `DVec` were
  read at their conversion arms only. The `elim_squash` finding was a slip in
  exactly such an arm, one that no test reached with a consumer.

## Log

- 2026-12-16: Trust audit (`docs/kernel/trust-audit-2026-12.md`, finding 10) confirmed three points on the "Replay without the kernel" item, none yet reviewed for a route to `False`: (1) `recheck_extension` (`crates/elab/src/module_delta.rs`) rechecks a replayed theorem's statement and not its proof, so under `--accept-stale-images` a proof was judged by the build that wrote the image, while `crates/cache/src/module_image.rs` and `docs/infrastructure/semantic-module-images-design.md` say replay rechecks every kernel binding; (2) the skip self-checks in `crates/kernel/src/checks.rs` are compiled only under `debug_assertions`, so `HEATHER_KERNEL_SELF_CHECKS` does nothing in the release binary the root `CLAUDE.md` prescribes; (3) `SharedClosedPairs` (`crates/kernel/src/conv.rs`) shares conversion verdicts across gates and threads and is not described in `DESIGN.md`, whose parallel-gate section says nothing is shared across workers but immutable terms.
