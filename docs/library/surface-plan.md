# Making Heather code read well again

The library used to look better than it does. The move to K1 left behind most
of the notation, `calc`, `≈`, method calls and class bounds that made it
readable. This page lists every piece to bring back or improve, and where each
one stands. The rules for code people write now are in
[the style guide](../style-guide.md) and
[definitions, data and proofs](program-and-proof-style.md).

`scripts/surface` counts the old and new spellings in the library, so progress
is a number. The library before the move is at the tag
`legacy-final-2026-12`.

**A missing language feature is work to do. It is never a reason to write
around it, and never a reason to keep a worse spelling.**

## Where we are going

One theorem from `lib/std/analysis/calculus/derivative.hthr`. Before the pilot:

```
theorem DerivOn::sub<A>(o: RingOps<A>, eq, lt, le: A → A → Sort, k: OrderedField<A>(o, eq, lt, le), d: A → Sort, f, g, p, q: A → A, hf: DerivOn(o, lt, le, d, f, p), hg: DerivOn(o, lt, le, d, g, q)): DerivOn(o, lt, le, d, |x: A| Ring::sub(o, f(x), g(x)), |x: A| Ring::sub(o, p(x), q(x))) { DerivOn::add(o, eq, lt, le, k, d, f, |x: A| o.inv(g(x)), p, |x: A| o.inv(q(x)), hf, DerivOn::neg(o, eq, lt, le, k, d, g, q, hg)) }
```

What it should be:

```
theorem Deriv::sub<K: OrderedField>(hf: Deriv(d, f, p), hg: Deriv(d, g, q)): Deriv(d, f - g, p - q) { hf.add(hg.neg) }
```

## Decided

| Question | Answer |
|---|---|
| Lambdas | `λ x => e` only. `\|x\| e` and `fun x => e` go. |
| Theorems | `theorem t(…): P { proof }` only. `= proof;` goes. |
| Equality in a statement | `a = b`. `a == b` is then only the test that gives a `Bool`. |
| `let` and `have` | `:=` only. `let` keeps the value. `have` keeps only the statement, so its proof is checked once however often the name is used. |
| Assigning in a loop | `:=` too. |
| Propositions | `∧ ∨ ¬ ↔ ∃`. `&& \|\| !` are for `Bool`. |
| Long signatures | `{` on its own line when the signature is broken over lines. A signature on one line keeps `{` at its end. |
| Line width | No limit. A very long line is a sign that something makes us write it, and that is what to fix. The formatter keeps the author's line breaks. |
| Blank lines | The formatter keeps one where the author left one. |
| Trailing commas | Present when there is one item per line, and absent otherwise. |
| Constructors | `SquashOut::mk(x)` or `SquashOut { out: x }`. `MkSquashOut` doesn't exist any more. Pairs are `(a, b)`, and proofs of `∧`, `↔` and `∃` are `⟨p, q⟩`. |
| Names | `Trunc::exit`, not `Trunc_exit`. What belongs to a type or a construction is in its namespace. |

The notes from July that give `let x = …` are out of date.

## The pieces

Each row is one of: **done**, **building**, **next**, **open** (agreed, not
started) or **discuss**.

### Operators and notation

| Piece | State | Issue |
|---|---|---|
| `+ - * < <= ≈`, prefix `-`, `0` and `1` for any class that declares them | done | [[operators-for-any-class]] |
| Operators declared with the class: `add as +: K → K → K` | done | [[operators-for-any-class]] |
| `P ∧ Q`, `P ∨ Q` and `P ↔ Q` as propositions | done | [[proposition-operators]] |
| `P ↔ Q` and `Iff<P, Q>` are one type, with `.mp` and `.mpr` | done | [[proposition-operators]] |
| The library's own classes declare their operators, and no class names are built into the elaborator | with the pilot | [[operators-for-any-class]] |
| `[a] ++ xs` | open | [[list-literal-left-of-append]] |
| `⟨a, b⟩` for a witness or a conjunction, as a value and as a pattern | done | [[k1-anonymous-constructor-literals]] |
| `x ^ n`, `∑ i < n, f(i)`, `2` and `\|x\| <= e` for any class, declared as in `fn pow as ^(…)` | done, see [the design](../language/class-notation-design.md). Used all through `std/algebra` and `std/analysis` | [[k1-math-notation]] |
| `⊕` for exclusive or, and `^` only for powers | done | [[bitvec-xor-complement-symbols]] |
| `ℕ` as a second way to write `Nat` | done. Goals print `Nat` | [[k1-math-notation]] |
| `x / y` and `x⁻¹` for an ordered field, and `by positivity` | done, see [the design](../language/division-design.md). Used all through `std/algebra` and `std/analysis` | [[k1-math-notation]] |
| `*` on `ℕ` computes: `3 * 5 = 15 { Refl() }` | done | [[nat-times-sealed-in-refl]] |
| `d ∣ n` for "divides", on any type with an instance of `Divisibility`. `a ≡ b (mod n)` is open | done | [[divides-and-congruence-notation]] |
| `λ => e` for a function of `Unit` | done | |
| `A * B` for two types and `Aᵀ`, as a library declares them | done, see [the design](../language/class-notation-design.md). The matrices themselves are [planned](matrices-design.md) | [[matrix-symbols]] |
| `A[i, j]` for an entry. Today it is `A[(i, j)]` | built, and waits for question 233 | [[matrix-symbols]] |
| The body of `∑ i < n` knows that `i < n` | done. Whether `∑ i < len(xs), xs[i]` should write its own `else 0` is a question for Minus | [[sum-body-knows-its-range]] |
| `(a, b)` for `Pair<A, B>` | open | [[k1-anonymous-constructor-literals]] |
| `∃ x, P(x)` without writing the type | open | [[proposition-operators]] |

### Proofs

| Piece | State | Issue |
|---|---|---|
| `calc` with a tactic as a step, over any relation, mixing `=`, `≈`, `<=` and `<` | done | [[k1-calc-step-tactics]] |
| `ring` over `≈`, for any class with the laws, using equations | done | [[ring-for-any-class]] |
| `apply f(…); rest`, and goals by name: `f(?h); ?h := p;` | done, see [the design](../language/working-on-goals-design.md) | [[k1-open-goals]] |
| One tactic in every case, `match x { _ => t }`, with every failure listed | done | [[k1-open-goals]] |
| An arm of `match x` changes every fact that mentions `x`, without `generalizing` | done. Taking the word out of `lib/` is part of [the spelling pass](spelling-pass.md) | |
| `induct f(x)`, one goal for each branch of `f` | later, with verified programs. Refused until then | [[k1-open-goals]] |
| A tactic for bounds: `\|x\| <= a` and `\|y\| <= b` give `\|x * y\| <= a * b` | open | [[k1-math-notation]] |
| `linarith` for any ordered ring, using what is in scope and `linarith(h, g)` | done | [[ring-for-any-class]] |
| `linarith` for a plain `Order`, without `+` | done | [[ring-for-any-class]] |
| Theorems that find their arguments and proofs in scope | done, see [the design](../language/proofs-from-scope-design.md); used in `derivative.hthr` | [[proofs-from-the-context]] |
| `rw(h); p` in any goal, and along `≈` with `register rw` | done. Used in `std/algebra`; each part of a call changes along the `≈` of its own type, and `by rw(h)` closes `x ≈ y`; the other uses of `J` go folder by folder, see [the spelling pass](spelling-pass.md#not-in-the-pass) | [[rewrite-on-any-goal]] |
| Goals print in the spelling we write | after the formatter pass | [[one-spelling-pass]] |

### Classes and arguments

| Piece | State | Issue |
|---|---|---|
| One hierarchy from `Add` and `Setoid` to `OrderedField`, with the operations in the class | done, see [the design](algebra-hierarchy-design.md). Nothing uses `RingOps` any more | [[one-algebra-hierarchy]] |
| A class's laws can use its own operators, and leave arguments out | done | [[classes-share-parents]] |
| Two parents share what they have in common | done, by [needing a `Setoid`](algebra-hierarchy-design.md#parts-share-one-) | [[classes-share-parents]] |
| `OrderedField { zero: …, add: … }` gives the fields of the parents too | done | [[one-algebra-hierarchy]] |
| `K.le_of_close(h)` for a theorem about the class, like a law | done | [[one-algebra-hierarchy]] |
| A class bound no longer copies the whole file | next, being looked at with the import work | [[class-bounds-copy-the-file]] |
| Library theorems over a class bound | done | [[class-bounds-in-the-library]] |
| `section<K: OrderedField> { … }` shares parameters, and `namespace Bound<K: OrderedRing> { … }` does so under a name | done | [[k1-section-parameters]], [[parameters-on-a-namespace]] |
| A theorem's name where a `∀` is expected, also when calls leave some of its arguments out | done | |
| Method calls on a hypothesis: `hf.add(hg)` where `hf: Deriv(…)` | done, see [the design](../language/calls-and-bundles-design.md) | [[method-calls-on-propositions]] |
| `f * g`, `c * f`, `-f`, `f ^ n` and `g ∘ f` for functions | done, see [the design](../language/calls-and-bundles-design.md#2-operators-on-functions) | [[functions-written-pointwise]] |
| Structs for arguments that travel together | begun: two points and their distance are a `Step` in `analysis/nearby.hthr`. The others: discuss, with examples | [[structs-for-repeated-arguments]] |

### Names

| Piece | State | Issue |
|---|---|---|
| `Thing::mk(…)` and `Thing { … }` in place of `MkThing(…)` | done 2026-12-23 | [[constructors-without-mk]] |
| Names that should be in a namespace | open, needs reading | [[names-into-namespaces]] |
| `camelCase` names | discuss | [[names-into-namespaces]] |

### Formatter and tools

| Piece | State | Issue |
|---|---|---|
| One spelling: `λ`, `∧`, `∃`, `:=`, `=`, `{ proof }` | planned in detail, see [the spelling pass](spelling-pass.md). Done in `std/algebra` and `std/analysis` | [[one-spelling-pass]] |
| Keep the author's line breaks and blank lines, and place `{` | done | [[formatter-keeps-line-breaks]] |
| Trailing commas when there is one item per line | open | [[formatter-keeps-line-breaks]] |
| A page for browsing the library and marking what is wrong: `scripts/library serve` | done | [[library-browser]] |
| Examples and code in docs checked by the formatter | open | [[one-spelling-pass]] |
| Comments that say what a file is for | discuss | [[stdlib-doc-comment-audit]] |

## Minus's reading of the pilot, 2026-12-23

The verdict: a lot better, and still clearly work to do. What came out of it:

| Note | State |
|---|---|
| `RingOps` and `RingLaws` go, also inside `ring`, which should read `CommRing` itself | done, [[one-algebra-hierarchy]] |
| `MkThing` goes everywhere in one move, and structs stop generating it | done 2026-12-23, [[constructors-without-mk]]. `scripts/drop-mk` brings a branch along |
| One indentation level for a namespace with parameters | done: `namespace Bound<K: OrderedRing> { … }` |
| `x⁻¹` and `a / b` find the proof that the number is apart from zero, in statements too. The previous library did, in `field_division.hthr` | done, [[k1-math-notation]] |
| `x ^ n`, `∑`, `e / 2` | done, [[k1-math-notation]] |
| Most of these proofs should be one tactic: `linarith` and an order tactic for any `Order` | `linarith` done, the order tactic is open: [[ring-for-any-class]] |
| `calc` over `<=`, `<` and `≈` of a class. It only needs eight instances of `Trans`, such as `instance Trans<K>(K.lt, K.le, K.lt) { rel_chain := K.lt_of_lt_of_le }` | done |
| `hx.add(hy)` on a `Bound` and a `Nearby` | done, [[method-calls-on-propositions]] |
| `m + 1` as a pattern | done |
| A theorem that joins `Bound(x, e)` to `\|x\|` | agreed. `Bound` itself can stay |
| Files about `Rat` in `lib/std/num/rat/` | begun, with `rat/field.hthr` |
| The part of `Semiring` that is only about `+`, and the order apart from the ring | done, [parts share one `≈`](algebra-hierarchy-design.md#parts-share-one-) |
| The bounds bundled into the derivative | discuss, tried and works |
| One name for the seven arguments of a step in `Nearby` | done: `Step(d, x, y, h)`, with the points outside |
| `f * g` for functions | done, [[functions-written-pointwise]] |

## Order

1. Operators for any class, `≈`, and `∧ ∨ ↔`.
2. `calc` (done).
3. The pilot: `lib/std/analysis/calculus/derivative.hthr`, over the new classes and
   with sections. Bounds are in `lib/std/algebra/bound.hthr`. The other files
   of the analysis and the algebra followed on 2026-12-23.
4. [The spelling pass](spelling-pass.md) over the library, once the pilot looks right.
   It touches nearly every file, so `lib/` is frozen for it, for about an hour. It changes
   only the spelling, and every file must give the same terms.

Names can move at any time, a family at a time, with the `rename` tool.

## To talk about

- **Structs.** `lib/std/data/hash/swiss_table.hthr` passes `m, p, c, s, n, e` to 42
  declarations. `lib/std/algebra/pcm.hthr` passes `same, op, valid, d` to 19.
  Which of these are one thing with a name?
- **Long parameter lists.** 329 of about 15,000 declarations take 12 or more.
  `DerivOn::chain_close` took 41. Its proof needed a new shape and not a struct: as
  `Deriv::chain` it takes 12.
- **`camelCase`.** About 450 names in `lib/std`.
