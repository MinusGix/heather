# Theorem witnesses compute: sealed proofs, unsealed where they are eliminated

Status: landed 2026-10-16; deciders checked and kept as `fn`s 2026-12-01
(§7); the consumers outside the kernel's checks 2026-12-02 (§6). Owner:
`issues/theorem-witness-unfolding.md` (option D, closed).
Tests: `crates/kernel/tests/sealed.rs` (both machines, the
checking position, the negative controls), `crates/elab/tests/slice_replay.rs`
(the edit firewall, in a module and across a module image),
`crates/cache/tests/end_to_end.rs` (the verdict store),
`lib/_tests/std/num/creal_tests.hthr` (`modulus`, `trans_start`) and the
`creal` showcase (the client); for §6, `crates/run/tests/sealed.rs`,
`crates/cli/tests/eval.rs` (`a_theorem_witness_is_run_by_the_untrusted_evaluator`,
the `HEATHER_READS=check` cases), `lib/_tests/std/core/match_sealed_scrutinee_tests.hthr`
and `lib/_tests/std/tactic/tactic_tests.hthr` (`nine_witness`, `nine_unfolded`).

## 1. What a client sees

A `theorem` is still an opaque global: its Ψ binding has no body, its
interface hash leaves the proof out, and nothing compares or unfolds it. What
changed is that a theorem whose statement **carries data** keeps its proof
*sealed* beside the binding, and an elimination stuck on the theorem opens
it:

```heather
theorem zero_below_one(): CReal::zero() < CReal::one() { … }
theorem one_gap(): zero_below_one().witness = 2 { refl }   // computes
```

No keyword changes. The author of a proof does not guess whether anyone will
compute with it; the client that projects a witness or matches on a branch
is the one that opens it, and the opening is recorded against that client.

## 2. Which proofs are kept

Keeping every proof costs peak memory (the issue's probe: +10–31% over the
corpus), and almost none of it can ever matter: no elimination is usefully
stuck on a proof of an equation, a negation or a bound that reduces to
`True`. `crates/elab/src/sealing.rs` keeps a proof only when the statement,
under its parameters, reduces to a former with a component a client could
compute with:

- **no data:** `Id`, `SEq`, `SEmpty`, `Squash`, `Unit`, `Empty`;
- **what its parts carry:** `Π` (its codomain: `∀ n. ∃ m. …` is a modulus),
  `Σ` (either side), `Vec` (its element);
- **data:** `Nat`, universes, `Sum`, `W`, `Wf`, `Fin`, codes, opaque types;
- **a stuck decoding** `El(t)`: data only when `t`'s head is a variable (a
  type parameter could be instantiated at anything); a recursion into
  `Type` stuck on an open argument (`n <= m`) is a family of propositions.

The test walks the statement in the value domain, entering `Π` and `Σ`
under fresh variables, with one fuel budget and a bound on the formers it
visits; nothing is spelled and no definition body is copied. It is a
function of the statement and the definitions before it, so it is fixed by
the interfaces, which §4 relies on.

**A family that never carries data is not run.** Where the walk's answer is
final (not under a `Σ`'s first component), a statement `El(F(a⃗))` with `F` a
global family is first tried at fresh variables in a walk of its own with a
small fuel of its own: `F(x⃗)` unfolds once, and when it is one of the
no-data formers, or a `match` stuck on a variable whose every arm is (say
`x.IsTrue()`, whose arms are `True` and `False`), no instance can carry
data and the answer is opaque without forcing `a⃗`. Without this, the walk
ran `a⃗` to learn which arm it was in, to the whole fuel when `a⃗` is a large
closed computation (every `{p}_checked_` statement of a write-elf
certificate is one), only to reach the same verdict. A "not shown" from the
family walk falls back to the full test, so the classification is unchanged:
an audit over every library theorem found the two tests agreeing on all of
them (2026-10-29).

**Unknown means opaque.** A statement the walk cannot settle keeps its
proof out, which is what every theorem was before. The other default looked
like a memory cost only, but a kept proof is *run* wherever an elimination
is stuck on it, and the statements too big to classify are the ones whose
proofs are expensive to run. `CodeResident` over a generated program's bytes
(a conjunction per byte) decided it: classifying it by spelling ran the wc
certificate build out of memory.

## 3. Where the kernel opens a proof

Ψ carries the proofs in a side table, `GlobalCtx::sealed` (persistent
chunks, like the bindings; `prefix` and `extend` keep it aligned). Bindings
are unchanged, so every structural comparison of Ψ bindings — slice replay's
"same contribution", the module image's dependency prefix — is unchanged.

A proof is opened only at an elimination whose scrutinee's head is the
sealed theorem (`Elim::unseals`: projections, `Case`, the `Nat`/`W`/`Wf`/`J`
recursors and `ElimEmpty`/`ElimSquash`; never an application, `transp`, or
the code and box eliminators):

- **syntax reducer** (`reduce.rs::step_scrut`): the scrutinee spine
  `u a⃗` becomes `proof[a⃗]` and reduction continues;
- **value machine** (`eval.rs::Eval::unseal`): the neutral `u a⃗` is glued to
  the proof applied to `a⃗` exactly as a definition's neutral is, so the
  elimination being pushed extends a pending unfolding. Until then the
  neutral carried no unfolding, so `u 2 ≡ u 2` and `u 2 ≡ u 3` are decided
  on the spine and no proof is run;
- **conversion's δ stage** (`conv.rs::delta_head_in`): a sealed head counts
  as unfoldable only under an eliminator.

Layer c, `Defs::opaque`, and the Ψ-free entry points never open anything.

## 4. Recording, and the firewall

`heather_kernel::unseal` records, per thread and in nested frames, the
absolute Ψ indices of the proofs opened. The value machine records a proof
when its glue is **forced** (`ValueArena::mark_sealed`), not when it is
glued: a comparison decided on the spine opened nothing. Every consumer that
reuses a judgment consults the record:

- **The verdict store** (`KernelGate::accepted(…, unsealed)`): a verdict
  that opened a proof is not stored. A check that opened none took the same
  path whatever the sealed proofs are, because which theorems carry one is
  fixed by their statements (§2), so its key stays sound.
- **The kernel pool** carries each deferred check's record back to the join
  (`pool::Outcome::unsealed`), and a serial replay of a pooled verdict
  re-reports it (`unseal::observe`).
- **Slices** (`ItemSlice::unsealed`): each declaration's whole pass —
  elaboration and gate — is recorded. A theorem's proof edit leaves the
  prefix exact as before, and additionally marks that theorem's index
  *changed*; a later slice that opened a changed index is elaborated, every
  other slice still replays.
- **Module images** (`HTHMOD` 13) store the module's own sealed proofs and
  copies of the dependency proofs it opened. Whole-image replay refuses with
  `ModuleReplayError::OpenedProofChanged` when an opened dependency proof
  differs (an ordinary miss: the CLI falls to the slice path, which
  re-elaborates exactly the openers).

So the acceptance holds by construction: editing a proof nobody opened
replays every later declaration; editing an opened one re-checks the
declarations that opened it, and only those.

## 5. What it costs

On today's corpus outside `creal`, no declaration opens a proof, so
evaluation counters move only by the classification walk (a fraction of a
percent). Memory is the kept proofs. The native libraries are where that
shows: their run triples (`LinuxRuns`, `Runs`, the fetched-steps facts)
carry their end state and trace, so they are kept, and the wc certificate
build holds a few hundred of them at peak — a peak RSS increase on the
order of a tenth there, against about a fifth for keeping every proof.
Nothing computes with those witnesses today (clients consume a run through
`runs_elim`/`runs_into`). Since [[sealed-proof-memory]], a proof read from a
module image is kept as its encoding (`term::SealedProof`, a `ProofSource`)
and decoded only when an unsealing needs its term, so a warm run pays the
encodings plus what it opens; a cold run still holds the proofs it
elaborated.

## 6. Outside the kernel's checks

Three consumers read terms without going through §3's machines, and each
was left seeing no proof ([[sealed-proof-consumers-outside-kernel]]). They
follow the same rule: a proof is opened where an elimination is stuck on a
call of its theorem, and the opening is recorded (§4).

- **The untrusted evaluator** (`crates/run`, `Machine::body`) runs a sealed
  theorem's call by its proof. It erases types, not proofs: a proof term is
  a call like any other, and a call is run only when its value is forced.
  The machine has no neutral, so it has no stuck call to leave a theorem
  as, and needs none: a value is forced by an elimination, or by a caller
  reading data out of the answer, never by being passed along, so a proof
  that is only an argument or an unread component is never run
  (`a_proof_only_passed_along_is_not_opened`). The only place it answers
  where the kernel would not is a read whose answer is itself a bare call
  of a theorem (data read straight off `t(a)`), which the kernel leaves
  neutral and so cannot read either. The erased proof is wrapped in
  `Code::Opened`, which notes the theorem's position each time it runs;
  `Session::run` hands the run's set back to the caller's thread with
  `unseal::observe`, so a tactic or a read that branched on a proof is
  recorded against the declaration it served, as the kernel evaluator it
  used to fall back to recorded it. `HEATHER_READ_TRACE=1` on a witness
  read shows no fallback, and `HEATHER_READS=check` agrees with the kernel.
- **Goal-motive synthesis** (`MotiveSynthesisElab::motive_candidate_converts`).
  A definition in the goal that cases on `t(a)` reads, reduced, as the
  *opened* proof (the reducer's `step_scrut` steps into it), so the goal's
  stuck position is the proof's own `match`, not the call: `bitz(n)`, which
  cases on the theorem `zdec(n)`, reduces to a case on `zdec`'s
  `match n { … }`. A definition's call converts to its unfolding by δ, but
  a bare sealed call converts to nothing, so a `match zdec(n)` did not find
  its scrutinee in the goal. The `match` being elaborated is an elimination
  stuck on the call, so a candidate that misses the call as written is
  compared with the call opened (`reduce::unseal_eliminated`, recorded).
  Nothing else in the rungs changes: the motive abstracts the goal's
  positions, the kernel then checks the arms' types under an elimination
  of the call and opens it itself. With this, `Nat::le_dec` as a theorem no
  longer breaks `Nat::ldiv_bit_parts` (probed 2026-12-02: `nat` checks).
- **`unfold`/`body` tactic primitives** (`host.rs`) still refuse a
  theorem, by decision, with a reason that says how to reach the proof:
  `whnf` of an elimination of the call (`t(a).fst`, a `match`) opens it as
  the kernel does (`nine_witness`). Handing out the proof itself is the
  exposure the seal exists to prevent. `unfold` replaces a call by
  something convertible to it, and a proof is not convertible to its
  theorem's call outside an elimination, so a tactic that put the unfolded
  term where the call stood would build what the kernel refuses; and a
  tactic that copied the proof's spelling into a declaration would make that
  declaration depend on the proof without any elimination recording it. The
  native runtime's reflection (`Body`, `rt_tests`' `theorem_refused`) reads
  a program, which a theorem is not.

**Not done here.** Lazy proofs on a cold run
([[sealed-proof-cold-and-glue]]): a cold run's own proofs stay in memory,
and the value machine loads a lazy proof when it glues it, before a
comparison may decide on the spine.

## 7. Deciders stay `fn`s

`le_dec`, `or_pick` and the library's other deciders (about forty
`…_dec` functions, `Decide::dec`, `DecEq::eq_dec`) are `fn`s by a rule
written when a theorem never unfolded (docs/library/nat-order-design.md §2,
docs/language/classes/decide-class-design.md §4). A decision's statement
carries data, so as a theorem a decider would now be kept and opened where
it is matched on. Checked 2026-12-01 whether that makes the rule obsolete;
it does not.

**Not every use is an elimination.**

- A *picker* is compared by the value it picks: `max_of(2, 5) = 5` converts
  `or_pick(le_dec(2, 5), 2, 5)` with `5`. That is an application, never
  opened (§3), so a theorem picker still fails with `NotConvertible` (probed
  with a theorem `or_pick` over a theorem decider: rejected; the decider
  alone as a theorem: `refl` holds, the match in `or_pick` opens it).
- A decision is compared as a value: `Bool::is_true_dec_yes` states
  `b.is_true_dec() = Inl(p)`, whose arms are `refl` at a constructor `b`;
  the call is not under an eliminator there.

**The elaborator and the run machine did not open sealed proofs** when this
was checked; since 2026-12-02 two of the three do (§6).

- Goal-motive synthesis reads the goal reduced and abstracts the stuck
  positions that are the scrutinee. With `Nat::le_dec` a theorem,
  `Nat::ldiv_bit_parts` (`match (h + h + 1).le_dec(n)` under a goal that
  mentions `ldiv_bit(n, h)`, which cases on that call) no longer found the
  call, its arms were checked against the unrefined goal, and the 17 later
  errors in `nat` followed from that one. Closed (§6): `nat` checks with
  `le_dec` a theorem, and the minimal probe is
  `match_sealed_scrutinee_tests.hthr`.
- The untrusted evaluator (`crates/run`) read only bindings with a body,
  so a theorem decider was `Stuck("a declaration without a body")` and the
  read fell back to the kernel's evaluator. That machine also runs every
  tactic (`simp` and `derive` branch on deciders while they run) and
  `compile-x86`'s reads of the verified lowering, which branches on
  `Nat::eq_dec`/`le_dec` throughout `lib/native/function_ir/`. Closed (§6).
- `unfold`/`body` refuse a global without a body, and refuse a theorem's
  sealed proof by design (§6); the native runtime's reflection reads an
  operation through its definition with `unfold` (`rt_transfer`), which a
  theorem decider would break. This one stays.

**Nothing is bought.** What sealing gives is the edit firewall for a proof
nobody opens. Every client of a decider opens it, by design, so the firewall
never applies, and each opener instead pays what an opened proof costs: its
verdict is not stored (§4), its slice is re-elaborated on any edit of the
decider, and its module image carries a copy of the decider's proof.

So the deciders and their pickers stay `fn`s, and the rule in both library
docs is restated on these grounds. The gaps above were real for proofs that
*are* opened (a `creal` witness read by a tactic or `heather eval`, a case
split on a theorem call reached through a definition);
[[sealed-proof-consumers-outside-kernel]] closed two of them and kept
`unfold`'s refusal (§6), which removes most of the second group of reasons
and none of the first or the last.
