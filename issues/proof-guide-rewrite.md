---
title: Write the proof guide anew
status: open
labels: [docs,k1]
area: infrastructure
created: 2026-12-23
updated: 2026-12-24
---

The part of `docs/proof-guide.md` about the previous toolchain was removed on 2026-12-23: 530 dense lines, many about
things that K1 doesn't have. Minus wants a detailed guide, written completely anew and easy to read.

- One task at a time, such as rewriting with an equation or proving something for every list. Each has a short program
  that checks, what the goal looked like, and what happens when it goes wrong.
- The examples are files that the test suite checks, so that the guide can't fall behind.
- Longer explanations go to the design documents.

**The old guide as a list of what was lost** is below. `git show 4f56c441b:docs/proof-guide.md` has it from line 237 on.
Each form was tried in K1. A lost one has an issue with the label `lost-in-cutover`. The short list of what to bring back is in
[the review of December 2026](../docs/infrastructure/issue-review-2026-12.md).

## When

After the notation settles (`docs/library/surface-plan.md`), together with [[k1-book-revision]].

## What became of each old form

Tried with the checker of 2026-12-24. A few rows, marked, were only read.

### Works as before

`0xff`, `0b1010`, `1_000` · `(7: u8)`, `def a: u8 = 7` · `b'H'`, `'a'`, `"a\n\u{41}"` · `"a" == "b"` ·
`&`, `|`, `⊕`, `<<` on words · `if c = 7 { … }`, `if h: n < 3 { … }`, `if b { … }` · `if let Some(x) = o { … }` ·
`x ^ 2`, `∑ i < n, f(i)`, `|x| <= e` · `m + 1`, `0`, `1` as patterns of a `Nat` · `for x in xs`, `for i in range(n)`,
`while … decreases i` · `xs[0]`, `[1, ..xs]` · `λ x => e`, `λ (x: Nat) => e` · `(a, b)`, `⟨a, b⟩` as value and pattern ·
`let (a, b) := p;` · `R { a: 1, b: 2 }` in any order · `r with { a = 1 }` · `q.x := 1` on a `let mut` · nested patterns, `_` ·
default arguments, `h: P := by omega` · `g::<Nat>(1)`, `f<Nat>` · `calc` · `rw(h); rest` · `≠ != > ≥ && !b` ·
`priv fn`, `///` · `section<A> { fn … }` · `axiom` · `flip(h)`, `chain(h, g)`, `sym(x, y, h)` · `o.map(f)` ·
`instance({ n: Nat }) D<B(n)>`, `class Mo<M: Type → Type>` · `if Small(n)` for a named statement · `generate ext(P);`.

- `match` with nested patterns, `Succ(Succ(k))`, number patterns up to about 1000, `_`, pairs `(a, b)`, `⟨a, b⟩`
- arms left out if they can't happen, for a type indexed by one number (`Vec(Succ(n))`)
- `if h: P { … } else { … }`; `if let Some(x) = o { … } else { … }` without evidence
- `f::<A>(x)`, `f::<_, Bool>(…)`, a number or a type passed to the same generic function
- `decreases m` on a function, with `&mut` parameters too; `f_eq(…)` is its equation
- recursion on a part of a parameter, with other parameters changing on the way
- defaults that mention type parameters; `f(rest, k = k)` in a recursive call
- `rw(h)`, now in any goal, and `rw(h) in p`
- a function as a type argument, `app::<Option>(…)`
- `mutual { inductive … inductive … }`; one member as the index of another; fields that are functions
- `interface fn`
- `let f := …;` in front of a claim (the proof doesn't know `f`)
- tactics: `omega`, `ring`, `linarith`, `bv_decide`, `decide`, `calc`, `have h: P := …`, `?goal`, `apply f(…)`, `generate decidable_eq(T)`, `generate ext(T)`. Some are weaker, see below

### Another spelling

| Old | Today |
|---|---|
| `r with { a := 1 }` | `r with { a = 1 }` |
| `h: P := infer`, `h: P := omega` | leave the proof out, or `h: P := by omega` |
| `i: D<A> := infer` | `inst i: D<A>` |
| `instance(n: Nat) D<B(n)>` | `instance({ n: Nat }) D<B(n)>` |
| `7u8` | `(7: u8)` |
| `cast<B>(e)`, `↑n` | `OfNat(n)` for `Int`, `K.of_nat(n)` in a class. `↑` is to come back |
| `trans(h, g)`, `sym(h)` | `chain(h, g)`, `flip(h)` |
| `cong(f, h)` | `cong_fn(λ k => f(k), h)` |
| `theorem t: P { }` | `theorem t: P { Refl() }` |
| `⟨h \|⟩`, `⟨\| h⟩` | `Inl(h)`, `Inr(h)` |
| `·` for a hole in a call | `λ x => …` |
| `suffices h: Q by p; q` | `have h: Q := q; p` |
| `record` | `struct` |
| `match h { Refl() => … }` | `rw(h)`, or `J` |
| `spec fn` | `fn`. Every function can be used in a proof |
| `match n { Succ(k, ih) => … }` | the same, or `Succ(k) with (ih) => …` |
| `f::step`, `f::True` | `f_eq(…)`, then `Condition::taken(h)` or `Condition::skipped(h)` |
| `on ?p := e;` | `?p := e;` |
| `f(a, b)(c)` through a default | `f(a)(c)` |
| `squash(h)` | `Squash::mk(h)` |
| `Point(1, 2)` for a record | `Point { x: 1, y: 2 }`, `Point::mk(1, 2)`, `⟨1, 2⟩` |
| `Point { x, y } =>`, `let { x, y } := p;` | `⟨x, y⟩ =>`, `let ⟨x, y⟩ := p;` |
| `[] =>`, `[a, ..r] =>` | `Nil =>`, `Cons(a, r) =>` |
| `(A, B)` as a type | `Pair<A, B>` |
| `rewrite(h, p)`, `rewrite h;` | `rw(h); p` |
| `rewrite(…, in := h)` | `rw(h) in q; …` |
| `rewrite(-h)`, `sym` by hand | `rw(-h)` |
| `cong(h)`, `cong_fn(f, h)`, `subst(h, e)` | `rw(h); Refl()` or `by ground()` |
| `absurd(h)` | `by ground()`, for numbers `by omega` |
| `trivial`, `refl` | `Refl()`, `by ground()` |
| `split_all; all_goals { t }` | `match x { _ => t }`, `match (a, b) { _ => t }` (Minus's decision) |
| `bool_taut` | `match (a, b) { _ => Refl() }` or `by bv_decide` |
| `simp_show` | `unfold_eq`, `expose` (not tried) |
| `relation rules` | `register rw name;` |
| `known` | leave the proof out: it is found in scope |
| `bv_omega` | `by omega`, for simple sums of words; the rest: [[bv-omega-definition-summaries]] |

### Better now

- A proof that is left out is looked for in the scope.
- `x + x ≈ 2 * x` with numerals in any ring, and `^`, `∑` and `|x| <= e` for any class.
- `300` at `u8` says "300 is too large for `u8`: the largest is 255".
- `if h: P` for any statement that can be tested, also one with a name. No generator is needed for that.
- A struct equals its fields put together, without a theorem.
- If `expected` and `found` would look the same, the hidden arguments are shown.
- `Option`, `List` and other types are ordinary functions from types to types
- types with any shape of fields and any index can be declared, without special forms for each
- a lemma about a `match` applies to a call that unfolds to one
- `h: P := by omega` runs at each call, and the message says what is missing
- `by decide` proves `∀ b: Bool, …`
- proofs in one file are checked on several threads; the reals check in 2 s, not 88
- `have ⟨x, p, q⟩ := lemma(…);` checks the call once
- `by ground(f, theorem)`: computes, splits, rewrites, uses `omega` and facts. Used about 2,000 times
- proofs left out of a call: found in scope or by the default of the parameter
- `rw`: any goal, along `=` and `≈`, under a binder of the goal
- `match x { _ => t }`: takes the place of three old tactics

### Lost

| Form | Issue |
|---|---|
| `match h: e { … }`, `if let h: p = e` | [[match-arm-equation-k1]] |
| arms that change the hypotheses by themselves | [[match-eqbind-generalizes-passed-hypotheses]] |
| recursion under a `let`, in an argument, in a second `match` | [[fn-recursion-means-the-function]] |
| the check that a recursion satisfies its equation | [[recursion-meaning-check]] |
| measures that are found | [[measures-found-again]] |
| `decreases (m, n)` | [[well-founded-order-combinators]] |
| `decreases` on a theorem | [[decreases-on-theorems]] |
| functions that call each other; a `match` with the arms of one member | [[mutual-recursion-measure-synthesis]] |
| `toL(xs)` on an indexed type; impossible arms at two indices | [[indexed-families]] |
| children in a container field | [[nested-inductives-container-fields]] |
| `f::True`, `f::False::True`, `f::C`: the equation of one branch | [[definition-branch-equations]] |
| `r with { … }` at other parameters | [[record-update-indexed-records]] |
| naming an ordinary argument in a call | [[named-argument-checking-context-loss]] |
| `have h := e;` without a type | [[have-destructuring]] |
| patterns by field name; `C(h := x)`, `C(x, ..)`, `let { a, b } := p;` | [[named-and-partial-patterns]] |
| fields without names, two or more; several unnamed fields: `N(T, Nat, T)` | [[unnamed-fields-and-big-records]] |
| a plain proof for `∥P∥` | [[strict-conditions]] |
| `op as ∙` for an operation that is a parameter | [[operation-indexed-classes]] |
| `code { … }`, `$x`, `match code`, `meta fn` | [[programs-that-build-code]] |
| `xs ++ ys`, `⊓ ⊔ ∙`, `~x`, a symbol for a parameter (`op as ∙`) | [[append-and-other-operators-k1]] |
| `e?` | [[question-mark-leaves-early]] |
| `f?(x)` | [[guarded-to-option-adapter]] |
| `break`, `return`, `for i in a..b`, `xs[lo..hi]` | [[pure-imperative-statements]] |
| `x / y`, `x⁻¹` | [[k1-math-notation]] |
| `1.5`, `1e3`, `0xffu32` | [[decimals-suffixes-and-word-patterns]] |
| `[A; n]` | [[methods-on-the-vector-type]] |
| `[x, ..rest]` as a pattern, `[…]` at one's own type | [[collection-literal-spread]] |
| `↑n` | [[casting-standard]] |
| `xs.len()`, `xs.map(f)` | [[names-into-namespaces]] |
| `.. := t` in a record update | [[record-update-proves-the-rest]] |
| `→ (lo: u64, hi: u64)` | [[return-tuple-follow-ups]] |
| `fn` in a class or an instance | [[class-members-written-as-functions]] |
| `import m as c;` | [[import-with-another-name]] |
| `def x = e;` | [[def-without-a-type]] |
| `generate decidable(P);` for a recursive `P` | [[test-a-recursive-statement]] |
| `generate decidable_eq(T);` that makes an instance | [[decidable-equality-for-own-types]] |
| `nlinarith`, `positivity`, denominators | [[ring-for-any-class]], [[positivity-evidence]] |
| `norm_num`, `norm_num_real` | [[norm-num-float-values]] |
| `intervals` | [[interval-evaluation-budget]] |
| `mono`, `mono_with` | [[mono-failure-under-upcast-cost]] |
| `sets` | [[sets-tactic]] |
| `wlog`, `wlog_sign`, `wlog_within` | [[wlog-tactic]] |
| `cast_from`, `cast_to`, `cast_push`, `cast`, `reflect(h)` | [[cast-carrier-reader]] |
| `cases h`, `invert h` | [[cases-on-hypothesis-tactic]] |
| `induct f(x)`, `advance`, `auto_induct`, `induct_grind`, `f::induct` | [[induct-through-result-matches]] |
| `cs_grind`, `cdcl_cc`, `hgrind`, the `solver_…` tactics | [[grind-port]] |
| `push_inv`, `frame_from`, `frame_…`, `write_fact`, `preserve`, `witness`, `verify_loop` | [[loop-and-invariant-tactics]] |
| `simp_only` with `then`, `discharge`, `using`; `simp_check` | [[simp-tactic]] |
| `rel_cong`, `rel_derive` | [[setoid-auto-lifting]] |
| rewriting along `Eutt`, `eutt_simp` | [[eutt-tactics]] |
| `within Dne`, `within Eventually`, `within Squash` | [[proof-worlds]] |
| `cutsat` as a search | [[omega-dark-grey-shadows]] |
| a counterexample after any failed tactic | [[heather-disprove]] |
| `register def`, `registered(T)`, `register simp` | [[automation-lemma-registries]] |
| quotation, `snapshot_query`, `first`, `attempt`, `focus`, `exact`, `intro`, `assumption`, tactics with parameters | [[host-elaboration-interface]] |
| `generate injections`, `disjointness`, `congruences`, `decidable` | [[generators-in-the-language]] |

### There, but weaker

| Tactic | Today | What is missing |
|---|---|---|
| `omega` | `by omega` on `Nat` and words | no `omega(h)`, no `<` on `Int`, no `leb` tests, no contradiction to any goal: [[omega-closes-arbitrary-goal-by-contradiction]] |
| `ring` | `by ring`, `ring(h)` in a class | on `Nat` only variables and no `ring(h)`: [[k1-ring-opaque-atoms]] |
| `linarith`, `linarith(h)` | the same, also in a plain `Order` | no products, no `¬(a < b)` goal: [[ring-for-any-class]] |
| `bv_decide` | the same | [[bv-decide-goal-shapes]] |
| `decide` | small numbers, `Bool`, enums | doesn't use `Decide<P>`, fails on `7 < 40`: [[decide-uses-decide-instances]] |
| `generate decidable_eq(T)`, `generate ext(T)` | the same | other generators: [[generators-in-the-language]] |
| `simp` | only equations named in the call, with their types written | [[simp-tactic]] |
| `grind` | much weaker; use `ground` | [[grind-port]] |

### Never there, though one may expect it

`x :: xs`, `1 | 2 =>`, `m if c =>`, `let … else`, `x |> f`, `enum`, `type X = …`, `where`, number patterns on words, `'a'` as a pattern.

### Accepted, and means something else

`C(h := x, w := y)`, `import m as c;`, `while … invariant …`, `partial fn` and `codata`: [[forms-that-are-read-and-ignored]]. Don't use them in a text for users.

### Dropped on purpose

`split_all`, `all_goals`, `give`, `evidence`, `meta fn`, `import M for tactics`, quoted code, `rewrite(at := [0, 2])`: write a step of `calc`.
