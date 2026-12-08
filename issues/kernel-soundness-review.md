---
title: Review the kernel for proofs of False and judgments accepted without being what they say
status: open
labels: [kernel,soundness]
area: kernel
created: 2026-12-07
updated: 2026-12-07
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

## Not yet covered

Passes that were started and stopped before they reported; each is a unit of
work for this issue:

- **Substitution, bounds and syntactic equality**: `subst`, the cached
  free-variable bounds in `rc.rs` / `bounds.rs` (a wrong bound makes a
  substitution skip a subterm), `syntax_eq.rs`'s `PairMemo` and head check,
  `level.rs`'s canonical one-word levels.
- **The elaborator–kernel trust boundary**: what reaches a `.hthr` user
  without the kernel judging it: sealed proofs, the semantic image and
  `decl-cache` replay paths ("kernel-rechecked or vouched for"), whether a
  crafted or stale image can stand in for a checked declaration, and whether
  the axiom audit sees every axiom-like entry.
- **The rest of conversion**: `ClosedPairs` / `shared_closed`, provisional
  and deferred memo entries, the irrelevance arms' side conditions, `Ψ` keyed
  by length in memo keys.
- **The rest of the evaluator**: `eval/runs.rs`, `eval/bits.rs`,
  `value/algebra.rs`, `value/program.rs` beyond the three boundary tests.
- **Second pass over "skipped because presupposed"** sites in `typing.rs`
  against `typeof(i) ≠ i` and `under_box`, the pattern of the λ finding.
- **Image hash-consing as a source of sharing**: the image writer shares
  structurally equal subterms; any kernel fast path keyed on node identity
  should be checked for "equal syntax in two typing contexts".
