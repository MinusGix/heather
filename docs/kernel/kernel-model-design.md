# The kernel reduction model in Heather

The model answers a specific question. When the production evaluator takes a
shortcut over a long sequence of successors, can its answer and the ordinary
one-step-at-a-time fold reduce to the same term? For the affine and synchronous
folds below, the answer is yes, under explicit conditions on the step and its
arguments. The proof uses a small untyped language written in Heather.

Use the [type theory ledger](type-theory-ledger.md) for the full typing and
conversion rules. Use [trust and bootstrap status](trust-and-bootstrap-status.md)
for K0 and K0.5, which check certificates for a different, typed fragment.
Neither the model nor its tests certify the implementation of the Rust evaluator.

| Start here | Question | Main result |
|---|---|---|
| [`kernel_reduction.hthr`](../../lib/kernel_model/kernel_reduction.hthr) | Can we classify a step using fresh variables? | `whnf_inst` and `whnf_inst_settled` let us substitute into a probe at the same fuel (§3). |
| [`kernel_runs.hthr`](../../lib/kernel_model/kernel_runs.hthr) | Can we replace repeated steps with a single computation? | `fold_affine`, `fold_affine_peeled` and `fold_sync` prove joinability (§7). |
| [`kernel_whnf.hthr`](../../lib/kernel_model/kernel_whnf.hthr) | What if reduction has no fuel bound? | `whnf_co_sound` proves partial correctness when the computation returns (§8). |

## Worked example

Consider the step `s = λ k ih. Succ(ih)`, where `ih` is the recursive result.
The probe supplies fresh atoms for both arguments. It sees one successor
around the second atom, so the reader returns `Leaf(1, PHere)`. Three
compositions give `Leaf(3, PHere)`. For an arbitrary locally closed tail
`x`, take `r = NRec(z, s, x)`. Both sides reach the same term.

```text
reference    NRec(z, s, NRun(3, x))  ↠  Succ(Succ(Succ(r)))
accelerated  NRun(3, r)              ↠  Succ(Succ(Succ(r)))
```

The tail may itself be stuck. The argument only needs the three exposed
successors. If the step first inspects `k`, the initial probe can get stuck
instead. The peeled probe tries `k = Succ(x)` and leaves the step at the
innermost predecessor to ordinary reduction. See `add_reads`,
`split_does_not_read` and `split_reads_peeled` in the
[run tests](../../lib/_tests/kernel_model/kernel_runs_tests.hthr).

## 1. Why

A large literal may represent millions of successors. The evaluator
[probes the step](../../crates/kernel/src/eval/probe.rs), computes a
[compact description](../../crates/kernel/src/value/algebra.rs) and
[applies it to a run](../../crates/kernel/src/eval/runs.rs). Two arguments
justify those operations. The first says when a symbolic computation survives
substitution. The second shows that iterating the resulting description
agrees with ordinary reduction. An optimization can satisfy the first
property and still implement the iteration incorrectly.

## 2. The model

**Fragment.** Untyped terms with functions and `Nat`'s eliminator, which is
what a fold's step is made of:

```
Tm ::= Bv(i) | Fv(a) | Lam(b) | App(f, a) | NZero | NSucc(t) | NRec(z, s, n)
     | SPair(a, b) | SProj(p, t) | NRun(c, t)          (p ::= PFst | PSnd)
```

The second round added the last line: pairs and their projections, which
the affine class's course-of-values windows are made of, and runs.
`NRun(c, t)` is `Val::NatRun`, `Succ^c(t)` held as one node. It means what
its unpacking says: `NRun(c+1, t)` reduces to `NSucc(NRun(c, t))` and
`NRun(0, t)` to `t`, so a run is never a weak head value of the model, and
the model's unary fold over a run takes one successor at a time.

**Locally nameless.** Bound variables are de Bruijn indices. The probe
variables are free atoms `Fv(a)`, which no binder captures. This matches the
kernel, whose probes are `Head::Var` at reserved levels that no real context
reaches. The implementation allocates a distinct block per nested probe.
The model takes freshness as a premise. It also removes all shifting:

- an instantiation `t.inst(σ)` replaces atoms by locally closed terms, so it
  never shifts;
- reduction only opens a binder with a locally closed argument (call by name
  on locally closed terms), so `open` never shifts either.

**Reduction.** ch. 06's untyped weak-head reduction, call by name, as a
fuelled function. `Tm::whnf(fuel, t) : Option<Tm>`, where `None` means out of
fuel. Fuel bounds recursive depth. Both the head evaluation and the
continuation receive the predecessor budget. It does not count total calls
or predict the Rust checker’s cost. The function is written as
`step(ev, t)`, parametric in its recursive call, like `ir_v1`'s evaluator.
That makes the induction on fuel a two-line wrapper around a lemma about one
step. Weak-head evaluation can also return a stuck elimination, for example `App(h, a)` with `h` not a `Lam`, or
`NRec(z, s, h)` with `h` neither `NZero` nor `NSucc`.

**Blocked.** A result is *blocked* when it is an elimination whose spine is
headed by an atom (`Tm::blocked`, via `Tm::rigid`). This is `probe.rs`'s
"stuck case split on a probe variable". It is the only place an instance can
take a different path from the probe: the atom's image may be exactly the
introduction form that the eliminator was waiting for.

## 3. What is proved

- **`Tm::whnf_inst`**: let σ send every atom to a locally closed *value*
  (`Fv`, `Lam`, `NZero`, `NSucc`, `SPair`). If a run is not blocked, then at the same
  fuel the instance's run is the instance of the result. This holds for an
  out-of-fuel run too. If the probe returns `None`, the instance also
  returns `None` at that fuel.
- **`Tm::whnf_inst_settled`**: the same for σ into **any** locally closed
  terms, on runs that are *settled*: neither blocked nor a bare atom. This is
  the form the kernel needs, because its `ih` is a thunk of the recursive
  call and not a value. The value hypothesis is used at one place only: a run
  that ends at a bare atom, where the instance would go on to reduce the
  atom's image. A σ whose image mentions another atom is also allowed. That
  gives the "peeled" reading (`k := Succ x`) for free.
- **`Tm::probe_step` / `Tm::probe_step_settled`**: the corollaries as the
  kernel uses them. A closed (atom-free) step is applied to atoms `0` (`k`)
  and `1` (`ih`). The first version requires value arguments and an
  unblocked probe. The second accepts locally closed arguments when the
  probe is settled.

The tests vary the four axes of `docs/testing-generated-terms.md`:

- the model runs at literal terms by `refl`;
- the lemma is applied at an **open** `ih` in checking position, for values,
  thunks and the peeled reading;
- an instance runs out of fuel where the probe did;
- three negative controls show that each hypothesis is needed:
  - a step that cases on `k` is blocked, and its instance at `k := 0` really
    differs from the instance of its probe;
  - an instance by a non-value really differs when the probe ends at a bare
    atom;
  - the lemma cannot be applied to a blocked probe.

Weakening `blocked` to ignore applications breaks the proof. I checked this
by hand during the round, as a mutation of the module.

The module checks quickly (its proofs are one arm per constructor, with no
search) and exports to Lean with no refusals (the export test). `scripts/export-recheck` now also
hands `KernelModel.hxk` to Lean's kernel, so the proofs can be checked by a
kernel that is not the one they are about (§5).

## 4. What it does not prove, yet

The model and the kernel are still different machines. Closing that gap is
the rest of the milestone (§6).

- **The kernel is not ch. 06 by substitution.** It evaluates into a value
  domain with closures, glued neutrals, thunks memoized in an arena,
  δ-unfolding of globals, and run values. The theorem is about the reference
  relation that the kernel claims to implement. So the claim "the
  classifier's step is sound" now rests on "the kernel implements ch. 06 on
  this fragment", which is the differential suites' job, and no longer on an
  unproved sentence.
- **The fragment is small.** There are no globals (δ), no types or levels,
  and no `Vec`/`W` eliminators (Σ, projections and runs came with the
  second round, §7). Extending the syntax is mechanical. Every lemma here is
  one arm per constructor.
- **Classification is not iteration.** This section's lemma proves that a
  class read off a probe holds at every instance. That iterating the class
  over a run computes the unary fold is the second round's (§7).

## 5. Who checks the checker

Using Heather's kernel to justify an optimisation in Heather's kernel is
circular in one specific way. If the optimisation (or anything else in the
kernel) were unsound in a way the model's proofs happen to exercise, a false
lemma could be accepted. There are two mitigations, and both are cheap here:

- **The theorems do not lean on the optimisation they justify.** They are
  proved at an open fuel and open terms, so their proofs never fold over a
  literal run. Only the tests' literal runs of the model can, and they are
  examples, not lemmas.
- **The probe and fold proofs export.** They are layer-free and use only `Nat`, `Bool`,
  `Option` and the module's own inductive, so `scripts/export-recheck` hands
  them to Lean's kernel, which shares no code with Heather's. That is the
  roadmap's reason for wanting export more than import (`heather-in-lean-coq`).

The metatheory of the calculus itself (that ch. 06's rules are sound for
DeLaM) stays heather-coq's job. This model takes the reference relation as
given and proves implementation-level facts relative to it.

## 6. The ladder

Each rung is a fact some part of the kernel or the caches relies on, stated
against this model, in roughly increasing cost. The first one is this round.

1. **Probe soundness** (`hih-km-probe`, done here).
2. **Run-fold adequacy** (`hih-km-runs`, done in the second round, §7):
   iterating an affine or synchronous class over a run is the unary fold.
   It needed a deep reading, Σ and projections, and runs as a value
   representation with their unpacking; reduction as a relation took the
   place of fuel additivity. With it, `Val::NatRun`'s acceleration is
   proved rather than argued, up to the gaps in §7.4.
3. **Bit transducers**: rung 1, plus a finite enumeration of head bits and
   state.
4. **Strategy changes**: two evaluation strategies (δ-lazy unfolding,
   same-head spine comparison, single-step on the newer head) agree on
   verdicts. This needs conversion in the model, not just reduction.
5. **The evaluator itself**: an environment machine with sharing, as the
   kernel builds it, proved to compute what `whnf` computes. Its native
   compilation (`hih-program-logic`'s compiler) is then the compiled
   evaluator of `docs/infrastructure/testing-architecture-design.md` §3.3.9, with this as
   its adequacy theorem.
6. **Caches and invalidation** (§3.3.10, early cutoff). What a model can
   prove here is narrower than it looks. It can show that a checker
   *defined in Heather* reads only a module's interface. The risk in the Rust
   loader is that it reads more than its hash covers, and no model of the
   kernel reaches that until the loader is itself the modelled code. So this
   rung waits for rung 5, and until then the sentinel's comparison is the
   guard.

## 7. Run-fold adequacy (second round)

`eval/runs.rs` folds over a run by the class of its step. An affine step's
tree is iterated over the run's program and built at the fold over the tail;
a synchronous fold applied to a run cancels the two runs' common prefix.
This round proves both against the model: what the kernel builds is
convertible with the fold the reference reduction takes one successor at a
time.

### 7.1 Reduction as a relation

The probe lemma is about `Tm::whnf` and needs its runs unblocked, because it
claims that a probe's weak head value *is* the instance's. A run fold is a
statement about deep values: the kernel reads a tree by forcing a probe's
components, and builds its answer under pairs and successors. So this round
states everything with one-step reduction `t.Red(u)`: β, `elim_Nat`'s two ι
rules, a projection out of a pair, a run's unpacking, and their congruences
in head position, under `NSucc` and `SPair`, and in an application's
argument. `t.Reduces(u)` is its reflexive-transitive closure (a count of
steps and an existential), and `a.Joins(b)` says both reduce to one term.
Every step of `Red` is a conversion of the calculus, so joinable terms are
convertible; no confluence is needed for that direction, which is the one
soundness wants.

Two facts connect the relation to round 1's evaluator and probe:

- **`Tm::whnf_sound`**: whatever `whnf` returns is a reduct of its input.
- **`Tm::reduces_inst`**: reduction is closed under instantiating atoms by
  closed terms. Unlike `whnf_inst` this needs no unblocked or settled
  hypothesis. A reduction says where a term goes, not that it stops there,
  and an instance may go on further.

### 7.2 The readings

The kernel reads a probe value as an affine tree (`read_affine`) or a
synchronous increment (`probe_sync`). The model's readers do the same over
`whnf`, sub-term by sub-term:

- **`Tm::read`**: a pair reads as a pair of readings, successors are
  stripped, and what they sit on must be `NZero` or atom `1` (`ih`) under
  projections. The tree is `Aff` (`Leaf(inc, path)`, `Lit(inc)`,
  `Branch`), with increments as counts. Run against the uniform probe
  `s(k, ih)` or the peeled one `s(Succ x, ih)`.
- **`Tm::read_sync`**: the probe's weak head is a `Lam`, and applied to
  `Succ x` it strips to `q` successors on `ih x` exactly.

Their soundness (`Tm::read_sound`, `Tm::read_sync_sound`) says that a term
read as a tree reduces to the tree's term at `ih`. Instantiated, a ground
step at any closed `k` and `ih` reduces to the tree at `ih`
(`Tm::probe_affine`, `Tm::probe_peeled_affine`, `Tm::probe_sync`).

The tree arithmetic follows `value/algebra.rs`: `Path::at` (descending
through a successor-free leaf extends its path, anything else ill-typed is
declined), `Aff::compose` (outer at inner, increments added, successors on a
pair declined), and `Aff::iter`. `Aff::compose_sound` is the substitution
lemma: the outer tree's term at the inner tree's term reduces to the
composite's term.

### 7.3 What is proved

With `s` ground and closed, `z` and the tails closed, and `Aff::term` the
tree with its successors spelled out (`Aff::build` is the same tree with
every increment a run, as `eval/runs.rs` builds it):

- **`Tm::fold_affine`** (uniform): if the probe reads as `tree` and
  `tree.iter(c) = Some(r)`, then `NRec(z, s, NRun(c, x))` joins
  `r.build(NRec(z, s, x))`.
- **`Tm::fold_affine_peeled`**: if the peeled probe reads as `tree` and
  `tree.iter(c) = Some(r)`, then `NRec(z, s, NRun(c+1, x))` joins
  `r.build(s(x, NRec(z, s, x)))`: the innermost step is taken as written.
- **`Tm::fold_sync`**: if `read_sync` gives `q`, then
  `NRec(z, s, NRun(a+m, t))` applied to `NRun(b+m, x)` joins
  `NRun(q·m, NRec(z, s, NRun(a, t)) applied to NRun(b, x))`: the common `m`
  cancelled, `q` successors per pair, residuals as runs.

Each has a `_unary` form that is the induction: the fold reduces to `r`'s
term. The kernel's value reduces to the same term by unpacking its runs
(`Aff::build_unpacks`, `Tm::run_unpacks`).

The probes in `lib/_tests/kernel_model/kernel_runs_tests.hthr` evaluate the
readings at the kernel's own example steps (`add`, `half`'s window, a step
that matches on `k`, `min`, and a counter that cancels without
successors), check that too little fuel reads nothing and that successors under
a pair are declined, and apply each theorem at an open run and tail. During
the round, six hand mutations of `kernel_runs.hthr` were each rejected: an
extra successor in `graft`, `at` extending a path in the wrong order or
ignoring the projection, a reader that drops a successor or accepts any
atom as `ih`, and a synchronous reader that accepts any argument.

The export test loads `kernel_runs` and its dependency `kernel_reduction`.
Section 9 gives a separate replay through the two K0 implementations.

### 7.4 What it does not prove, yet

- **Programs and powering.** Increments are counts. The kernel's increments
  are `ContextProgram`s, its `iterate` is binary powering over a program's
  DAG with identity short cuts and compaction, and the model's `iter` is
  one composition per step. That they compute the same tree is
  `value/algebra.rs`'s randomized reference test. A proof needs
  composition's associativity and identity laws; it is model arithmetic,
  with no reduction in it.
- **The kernel's other synchronous heads.** `probe_sync` also accepts a
  `WfIh` or `WIh` probe value (a fold whose motive's functions come from
  the W route); the model reads only a `Lam`.
- **The evaluator.** As in §4, these are facts about the reference relation
  that the kernel claims to implement, not about the kernel's machine.

## 8. Weak-head reduction without a fuel parameter

[`Tm::whnf_co`](../../lib/kernel_model/kernel_whnf.hthr) is a `partial fn`.
It describes a computation in `Partial(Tm)` that can keep taking silent
steps. The elaborator turns its recursive calls into events interpreted by
`CoTree::rec`. The theorem has the following shape.

```text
Returns(Events::none(), Tm::whnf_co(t), v) → t.Reduces(v)
```

Each recursive call promises that its result is a reduct of its argument.
For an application, the proof first lifts the head reduction through
application. If the head is a lambda it appends the β step and the recursive
reduction of the opened body. Otherwise it returns the stuck application.
`whnf_co_body_safe` checks this contract for the generated body, and
`CoTree::rec_sound` discharges it for every returning run.

The theorem gives neither termination nor a bound on the number of steps.
It also leaves equivalence with the fuelled evaluator open. The
[partial evaluator tests](../../lib/_tests/kernel_model/kernel_whnf_tests.hthr)
observe a self-application for 60 steps. That finite observation alone
cannot prove divergence.

## 9. Checking a change

From the repository root, run the three examples and their expected failures
with a release build of Heather.

```sh
for file in lib/_tests/kernel_model/*_tests.hthr; do
    target/release/heather check --cache --expectations "$file" || exit 1
done
```

The [Rust refusal test](../../crates/elab/tests/lib_kernel_model_reduction.rs)
covers applying the probe theorem without the required hypothesis.
[`kernel_model_exports`](../../crates/export/tests/library_sweep.rs) exercises
the export of `kernel_runs` and its dependencies. The independent Lean replay
in [`scripts/export-recheck`](../../scripts/export-recheck) is a separate
step. Neither export test covers the coinductive evaluator.

### Replaying the model in K0

With `heather`, `k0_check` and `k0_lean` built, export the two probe and
three fold theorems and their dependencies. On 2026-12-12 this produced 244
declarations. Both checkers verified all 244 at level 3 with identical lists,
zero axioms and zero skips. This checks the exported theorems in the K0
fragment. It leaves the translation from Heather and the correspondence to
production Rust outside the proof.

```sh
target/release/heather export-k0 --cache -o target/kernel-model.k0 \
  --root kernel_reduction::Tm::probe_step \
  --root kernel_reduction::Tm::probe_step_settled \
  --root kernel_runs::Tm::fold_affine \
  --root kernel_runs::Tm::fold_affine_peeled \
  --root kernel_runs::Tm::fold_sync lib/kernel_model/kernel_runs.hthr
scripts/k0-crosscheck --max-level 3 target/kernel-model.k0
```
