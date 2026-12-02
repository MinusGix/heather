# Termination measures: `decreases e`

How a `fn` or `theorem` whose recursion the structural checker declines is
elaborated from a **`Nat` measure** (`issues/termination-measures.md`,
layer 1). The customers are Euclid's `gcd`, `merge` on two lists, and the
parser shape — a recursive call on a suffix some callee returned, decreasing
by that callee's lemma (layer 2, the separate-lemma route).

## 1. The idea: strong induction on a bound, spelled at the surface

```
fn f(x̄) -> T decreases e { body }
```

becomes, before any elaboration, the ordinary program

```
match Succ(e) as λ z => (x̄) -> nat::Lt(e, z) -> T {
    Zero        => λ x̄ h => match h {},
    Succ(k, ih) => λ x̄ h => body[ f(ȳ) ↦ ih(ȳ, nat::le_trans(Succ(e[ȳ]), e, k, obligation, h)) ],
}(x̄, nat::lt_succ_self(e))
```

and is checked against `T` like anything else (`crates/elab/src/measure.rs`,
`measure::lower`). Read it from the outside in — but note that the three
layers are now **named** rather than nested inline: `f#body` is the `Succ`
arm, `f#rec` the eliminator, `f` the application
(`docs/language/recursion/decreases-unfolding-design.md` §2, which amends this section and §5).
Nothing else changes: a `fn` is transparent, so closed arguments still
compute through the indirection.

- The recursor is on the bound `Succ(e)`, a `Nat`, so it is one `elim_Nat`
  and **closed arguments compute**: `gcd(12, 8) = 4` is `refl`, and the
  fuel-shaped `Zero` arm is unreachable by construction — `h : e < 0`
  reduces to `False`, and `match h {}` is its elimination.
- The motive quantifies every parameter and the bound hypothesis, so the
  `Succ` arm's ih is `Π x̄. e < k → T`: the value of `f` at any argument
  whose measure is below the bound. That is the induction hypothesis a
  well-founded recursion wants, and the written-motive `match` with the
  explicit-ih arm — both older than this round — is all it takes to bind it.
- Inside the arm the parameters are re-bound under their own names, so
  `body` reads exactly as written; only its self-calls are rewritten.
- A self-call `f(ȳ)` becomes the ih at `ȳ` with a proof that `e[ȳ] < k`. The
  arm has `h : e < Succ k`, which **is** `e <= k` by reduction (`Lt` is
  `Le ∘ Succ` and `Le(Succ a, Succ b) ⇝ Le(a, b)`), so `le_trans` from the
  call's own obligation `e[ȳ] < e` closes it. No lemma about the measure is
  ever needed beyond that one obligation per call.

Nothing here is trusted. The rewrite reads *names* — the declaration's own
for a self-call, the parameters' for `e[ȳ]` — and where a name misleads it
the emitted program fails to check: the ih's hypothesis is at the
elaborated measure, so a wrong obligation is refused where the call is
written, never accepted. The kernel checks the whole recursor afterwards.

## 2. Obligations: named holes, `omega` by default

Each recursive call, in source order, owes `e[ȳ] < e` under the name
`decN`. The writer discharges it with `on ?decN := …;` at the end of the
body, as any goal; where no `on` names it and the `omega` and `int` modules
are in scope, the obligation is `omega`, and where `omega` is stuck on an
obligation over the `toNat` of a word and `bitvec_omega` is imported,
`bv_omega` (`measure::CLOSER`; a measure such as `(64 - i).toNat()` is two
unrelated atoms to `omega`). `omega`'s refusal stays the diagnosis, with
`bv_omega`'s appended. Where they are not, the hole is
reported as an ordinary unsolved goal with its statement.

The obligation is not raised at the call: it is lifted into a generated
declaration of its own, `f#obl_N`, which the body and both unfolding
companions reference (`docs/language/recursion/decreases-unfolding-design.md` §4). Nothing the
writer sees changes — the hole is still `?decN`, the `on` is still written at
the end of the body, and it travels to `f#obl_N` with its obligation.

An `omega` failure is reworded to name the obligation and the `on` that
would discharge it: "this recursive call must decrease the measure, and
`Succ(Succ(k)) < Succ(k)` was not proved automatically (…). Discharge it by
hand: `on ?dec1 := …;`". The negative controls in
`crates/elab/tests/termination_measures.rs` pin that message.

So that measure obligations — which are full of pattern successors — reach
`omega` at all, an **open** `Succ(t)` now reflects as `t + 1`
(`omega_cert.rs`, `nat_affine_syntax`). `nat::add(t, 1)` reduces to
`Succ(t)`, so a certificate stated over the sum checks at the goal.

## 3. Refinement: the obligation is stated at the pattern

The obligation a reader expects inside `match b { Succ(k) => gcd(…, mod(a,
Succ(k))) }` is `mod(a, Succ(k)) < Succ(k)`. The ih's hypothesis, though, is
at the *parameter* `b`, and a `match` does not refine the context — inside
the arm `b` is still `b`. Stated naively the obligation is
`mod(a, Succ(k)) < b`, which nothing can prove.

The rewrite therefore **convoys the refinement**: a `match` on a variable
the (already refined) measure mentions is given a hidden equation binding,
`match __dec_eqN: b { … }`, so each arm has `__dec_eqN : b = Succ(k)`. The
obligation is stated at the measure with every enclosing arm's pattern
substituted — `e_i = e_{i-1}[patᵢ/vᵢ]` — and transported back to the ih's
own statement through the equations, innermost first:

```
j(sym(__dec_eqᵢ), λ y _ => nat::Lt(e[ȳ], e_{i-1}[y/vᵢ]), acc)
```

turns a proof at `e_i` into one at `e_{i-1}`. Nested matches chain
(`n = Succ(k)`, `k = Succ(l)` give `l < Succ(Succ(l))`, which `omega`
closes), and a `match` whose scrutinee is not a variable, or whose pattern
has no expression form (`_`, a named field), refines nothing and sees the
measure as the enclosing arm did.

The equation binders and the wrapper's own binders are spelled `__dec_…`,
not `#`-hygienic names, on purpose: `omega` renders its certificates as
source text and re-parses them, and a context local it cannot spell is one
it cannot use. The names are unspellable by convention, not by the lexer.

## 4. What it composes with, and what it does not

- **Any body shape.** The rewrite walks every expression form and every
  block statement; a self-call under a nested `match`, a `let`, a lambda or
  a spill (`f(ȳ)(more)`) is rewritten in place. Named arguments on a
  self-call are refused, as the structural guard refuses them.
- **Implicit parameters** are quantified explicitly by the motive, so a
  self-call passes them: it must be `@`-marked, and a plain call meets a
  message saying so. Solver parameters are refused for now — the
  recursion re-binds every parameter explicitly, and a solver parameter is
  filled another way.
- **Methods** (*amended 2026-11-12*, issues/decreases-self-parameter.md).
  A member may recurse by measure, with or without a `self` marker, and
  `mut self` included. A self-call may be written as a method call on the
  receiver, `x.f(ā)`: before the lowering, `measure::method_calls_as_calls`
  respells it as the call `f(…, x, …)` it desugars to, since the
  elaborator's own desugaring comes after the lowering, where `f` names
  nothing. A receiver typed at another type is that type's member of the
  same base name and is left alone; one the pass cannot type is read as the
  self-call. A `mut self` call on a mutable local, `let p = x.f(ā);` or the
  statement `x.f(ā);`, is spelled out as the call bound once, `x` rebound
  to its `after` and `p` to its `value`. Under today's statement rules the
  receiver changes only in statement forms, so a `mut self` loop recurses
  from a statement `if`/`match`, which binds the call once however many
  locals it assigns (issues/statement-form-join-copies-calls.md). A self-call in a `let` or
  statement position declines the unfolding equation, as it does for a
  function.
- **A `theorem` by measure** works the same way: `even_or_odd_wf` recurses
  at `l` under two matches, and is the one shape course-of-values recursion
  would also reach; a measure reaches further (`halve_steps` at `mod`, or
  any lemma-fed descent).
- **Unfolding at open arguments is not definitional.** A recursive
  occurrence inside the unfolded body is the recursor at the bound's
  predecessor with a transported proof, not `f(ȳ)`, so a proof *about* a
  `decreases`-defined function by induction cannot rewrite `f(ȳ)` with its
  hypothesis. Every well-founded-recursion story owes an unfolding equation
  here; ours is generated — `f_unfold(x̄): f(x̄) = body`,
  `docs/language/recursion/decreases-unfolding-design.md`, which also says which body shapes the
  generator declines (a computed `match` scrutinee, a self-call under a `λ`).
- **Mutual recursion** (the showcase parser's three functions) is not this
  round: it needs declaration groups before a shared recursion, and has its
  own issue, `issues/mutual-recursion-declarations.md`.
- **The refined-return-type route** for layer 2 (`{rest | rest.len() <
  ts.len()}`) was not built; the lemma route covers the customer
  (`a_callee_postcondition_feeds_the_decrease`), and a refined return is a
  record whose proof field is exactly that lemma.

## 5. Where it lives

- `crates/syntax/src/ast.rs`, `parser.rs` — `Decl::decreases`, parsed after
  the result type (`fn f(…) -> T decreases e { … }`); the module image
  format carries it (magic bumped to `\x03`).
- `crates/elab/src/measure.rs` — the wrapper, the self-call rewrite, the
  refinement convoy, the obligation diagnostics, the lifted obligations, and
  the unfolding companions (`docs/language/recursion/decreases-unfolding-design.md`).
- `crates/elab/src/lib.rs`, `elab_measure_decl` — the hook: a declaration with
  a measure is replaced by the family of declarations that lowering names,
  each elaborated as an ordinary declaration; `ctor_fields_of` is the one
  question the syntactic generator asks back (what an arm binder is typed at,
  for a lifted obligation's parameters).
- `crates/elab/src/surface.rs`, `count_holes` — the obligation holes are
  counted into the declaration's goal reservation.
- `crates/elab/src/omega_cert.rs` — open successors as sums.
- `crates/elab/tests/termination_measures.rs` — acceptance for the lowering;
  `crates/elab/tests/decreases_unfolding.rs` for the companions.

No kernel change.

## 6. Stable manual proof handles

A recursive call may now carry a source label: `f(args) decreasing tail`,
with `on decreasing tail := proof;` at the end of the declaration body.
Labels are local to a declaration and independent of ordinary goal names.
They select the call directly across insertions and reorderings; existing
unlabeled `?decN` discharges remain supported. Automatic local evidence
still applies when no manual proof is supplied. See
`docs/language/recursion/stable-termination-labels-design.md` for attachment, scoping and
validation rules.

## 7. A structural `fn` that is compiled by measure (2026-09-25)

The structural lowering compiles a recursion at its `match`: a self-call is
the eliminator's hypothesis, which is *the `match` at the smaller value*, and
everything outside the `match` runs once, in the top call. That is the
function only when the recursive `match` is the body's result, under no
branch that depends on its parameter, and its arms do not read the parameter
from outside. Until 2026-09-25 the other shapes compiled silently to
something else (`sum(2) = 4` by `refl` for a source that means 3;
`issues/recursive-arm-reads-outer-scrutinee.md`).

`recursion::plan` now decides, on the surface and before anything
elaborates, which lowering a `fn` without `decreases` gets
(`issues/fn-recursion-means-the-function.md`):

- **Structural**, as before, when the lowering means the source.
- **By measure**, when a recursive `match` reads its own parameter, or a
  `let` or `have` bound from it above the `match`. The declaration is
  lowered exactly as if it had been written `decreases p` (`decreases
  p.len()` for a `List`), with the obligations left to `omega` (§2). That
  has the source's meaning, and a usable `f_unfold`: every such shape was
  probed with its equation cited at a symbolic argument. What it costs is
  definitional unfolding at symbolic arguments, and a `recursion-by-measure`
  note says so and names the spelling that keeps the structural lowering.
  Without `nat`, `int` and `omega` in scope, or at a parameter that is
  neither `Nat` nor `List`, the read is refused, with what to import or
  write instead.
- **Refused**, when the recursive `match` is not the body's result, or sits
  under a branch on its parameter. §3 of the unfolding design excludes
  exactly those shapes from `f_unfold`, so a measure fallback would give a
  function nobody can reason about at a symbolic argument. The refusal is
  raised at the first self-call the elaborator actually lowers under a guard
  on that parameter, because the surface cannot tell a member of another
  type (`contents.len()` in `Box::len`) from a self-call.

A `match` is the recursion when a self-call in its arms passes, at the
scrutinized parameter's position, anything but that parameter, so a branch
on a parameter passed along unchanged is not one. Theorems are not
planned: their meaning is their statement, which the kernel checks.

## 8. A measure nobody wrote: inference (2026-12-02)

`issues/measure-inference.md`. A `fn` or `theorem` with no `decreases`
whose self-call the structural lowering refuses, and which recursion at
the top cannot take either, is not refused yet: it is tried as if it had
been declared `decreases m` for each candidate `m`, in order, and the first
that elaborates is the declaration (`DeclarationsMut::infer_measure`, beside
`elab_at_top_on_refusal` in `crates/elab/src/declarations.rs`; the
candidates in `crates/elab/src/measure_inference.rs`).

**Candidates**, read off the explicit parameters' written types, at most
twenty-four:

1. each parameter alone: a `Nat` itself, a `List`'s `len()`, a word's
   `toNat()`;
2. the distance between two of one kind, both ways round: `n - i`,
   `(n - i).toNat()` — a loop counting up to a bound, as most of the
   library's written measures are;
3. the sum of two: `xs.len() + ys.len()` — `merge`;
4. two of them lexicographically, both ways round: `(m, n)` — §9.

At a shape the planner calls misplaced — Ackermann's, an inner `match`
under an outer one whose parameter the calls change — a candidate is taken
only with its `f_unfold`, which a lexicographic measure has (§9), so
Ackermann with no `decreases` is inferred at `(m, n)`.

**Nothing is trusted.** A candidate is a guess the ordinary `decreases`
route checks call by call, with its ordinary closers (`omega`, `bv_omega`,
local evidence, an `on ?decN` the body wrote), and the kernel re-checks.
Every attempt that fails is rolled back with its warnings and unfolding
refusals, and gated inline (pool width one), as recursion at the top's
fallback is, so a kernel refusal fails the attempt rather than the module's
join. Any measure that checks defines the same function, since every call
terminates under it; which one wins changes only how the function unfolds.

**Where it runs.** Only on what would otherwise be refused, so nothing
accepted before is lowered differently, and an explicit `decreases` costs
nothing extra. A `match` the planner calls misplaced (§7) takes a measure
only together with its `f_unfold`: §7 refuses those shapes rather than give
a function nobody can reason about at a symbolic argument, and an equation
answers that. Without `nat`, `int` and `omega` in scope the search does not
run and the refusal says what to import.

**The refusal** keeps the structural one first and adds the search's
account: each measure tried and the obligation it could not prove (or why
else it was refused), e.g.

```
(no termination measure was found either. Tried: `n` (`Succ(Succ(k)) < Succ(k)`
was not proved); `m` (`m < m` was not proved); … Declare one with `decreases` …)
```

**Cost.** Each failed candidate is a whole declaration elaborated and rolled
back, so a refusal now costs up to twenty-four attempts; an accepted inferred
declaration costs the attempts before its measure. A written `decreases`
skips all of it, which is why the library keeps its own.

`crates/elab/tests/termination_measures.rs` (the "inferred measures"
section) pins `gcd` (with its `on ?dec1`), `merge` and `merge_unfold`, a
count-up loop, the listed refusal, a misplaced shape refused for want of its
unfolding, and the missing-import note.

## 9. Lexicographic measures: `decreases (a, b, …)` (2026-12-02)

`issues/lexicographic-measures.md`. A measure may be a tuple of `Nat`s,
ordered lexicographically: each recursive call keeps the components before
some `i` from growing and decreases the `i`th. Ackermann:

```
fn ack(m, n: Nat) -> Nat decreases (m, n) {
    match m {
        Zero => n + 1,
        Succ(k) => match n { Zero => ack(k, 1), Succ(j) => ack(k, ack(Succ(k), j)) },
    }
}
```

A lexicographic pair with an unbounded second component has no `Nat`
flattening (the mutual-recursion rank of
`docs/language/recursion/mutual-recursion-design.md` §4 flattens because it is
bounded), so this is not a `Nat` measure in disguise but one bound per
component, nested — §1's strong induction once per component
(`crates/elab/src/measure_lex.rs`, `Lex::family`):

```
f#body(c̄, g : (ȳ) → Lex(a(ȳ), c̄) → T(ȳ), x̄, hc : a(x̄) <= c̄) : T
  = body[ f(ȳ) ↦ g(ȳ, f#mono1(a(ȳ), a(x̄), c̄, obligation, hc)) ]
f#lexcall_i(k̄, īh, c̄, h̄, ȳ, l₁ … l_{i-1}, o, d) : T(ȳ)     -- the decision at component i
f#rec_i(k₁, ih₁, …, k_{i-1}, ih_{i-1}, z) : (x̄) → a₁ < Succ k₁ → … → aᵢ < z → T
  = match z { Zero => …absurd…,
              Succ(kᵢ, ihᵢ) => λ x̄ h̄ => f#rec_{i+1}(…, kᵢ, ihᵢ, Succ(a_{i+1}), x̄, h̄, lt_succ_self(a_{i+1})) }
  -- the last level's arm: f#body(ā(x̄), λ ȳ o => f#lexcall_1(k̄, īh, ā(x̄), h̄, ȳ, o, le_dec(…)), x̄, le_refl…)
f#gc(x̄, ȳ, o) = f#lexcall_1(the bounds f(x̄) reduces to, …)
f(x̄) = f#rec(Succ(a₁), x̄, lt_succ_self(a₁))
```

`ihᵢ` is `f` at any argument whose first `i - 1` components are within
their bounds (`aⱼ[ȳ] <= kⱼ`) and whose `i`th is below `kᵢ`. The hypotheses
are stated with `<=` for the earlier components, not `=`, which is what
makes them transitive down the nesting.

`f#body` takes the recursion as **one function** `g` of the arguments and
the obligation, over bound components `c̄` that the arguments' components
are within (`hc`), as §1's `f#body` takes `ih` over the bound `k` with
`h`. That shape is what the unfolding companions need
(docs/language/recursion/decreases-unfolding-design.md §9): `g`'s type
mentions only `c̄`, so the walk that proves them can re-match on a
parameter and generalize `hc` with it. `f#mono_i` carries an obligation
from the caller's components to `c̄`: `Lex(p̄, q̄)` and `q̄ <= c̄` give
`Lex(p̄, c̄)`.

**The obligation** of each call is the order itself, with `<=` where the
textbook order has `=` (the same order: a non-strict step that is not
strict is an equality):

```
a₁[ȳ] < a₁ ∨ (a₁[ȳ] <= a₁ ∧ (a₂[ȳ] < a₂ ∨ (… ∧ aₙ[ȳ] < aₙ)))
```

It is raised, numbered, lifted, refined through the enclosing `match`es and
transported back exactly as a `Nat` obligation is (§2–§3): only the order
type differs (`lt_ty` builds the disjunction when both sides are tuples;
the transport's motive spells it as the type application `Or<…>` so the
refinement substitutes into it). The default closer is the `Nat`
measure's own, since `omega` proves propositional goals over linear
relations (docs/tactics/omega-measure-reduction-design.md §29; until then
a marker tried each side in turn); the message states the whole order. A
hand discharge picks its side: `on ?dec1 := Inl(Nat::lt_succ_self(k));`.

**The decision**, `f#lexcall_i`, decides `aᵢ[ȳ] < cᵢ` with `Nat::le_dec` —
which computes, so closed arguments evaluate (`ack(2, 3) = 9` is `refl`) —
and calls `ihᵢ` where it says yes; where it says no it takes the `<=` of
component `i` from the obligation's right side and decides at `i + 1`. One
declaration per component, each taking the decision as an argument, so
that the companions prove things about it by a case split on a variable.

**Nested calls.** A self-call whose argument holds one
(`ack(k, ack(Succ(k), j))`) is rewritten first, before any lowering
(`measure::hoist_nested_calls`), to bind that argument by a `let`:
`{ let __dec_nest1: Nat = ack(Succ(k), j); ack(k, __dec_nest1) }`. The
outer call's obligation then names a variable, which a lifted obligation
quantifies, rather than the inner call's rewriting, whose own obligation
transports are stated about the unrefined measure. `f_unfold`'s right-hand
side keeps the `let`.

**Not built.** A lexicographic measure on a mutual group, or beside
`depth`, is refused as not built.

`crates/elab/tests/termination_measures.rs` ("lexicographic measures") and
`lib/_tests/std/core/lexicographic_measures_tests.hthr` pin Ackermann
(computed, unfolded, `ack(1, n) = n + 2` by induction, and inferred),
three components, list lengths under a type parameter, a theorem, a hand
discharge, the refusal, the mutual refusal, and an inferred pair.
