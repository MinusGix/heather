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
| Trailing commas | Present when there is one item per line, and absent otherwise. The last arm of a `match` too. |
| Where a long signature breaks | By what the parameters are, and not by the length of the line: values, plain facts about one value, and each condition on its own line (Minus, 2026-12-24, [[formatter-keeps-line-breaks]]). |
| `if` over several lines | All branches are open, or none. |
| `calc` | `_ = b := h`. The left side stays, since something else that computes to it can stand there. |
| Brackets that do nothing | The formatter takes them out: `f(x).left`. |
| Constructors | `SquashOut::mk(x)` or `SquashOut { out: x }`. `MkSquashOut` doesn't exist any more. Pairs are `(a, b)`, and proofs of `∧`, `↔` and `∃` are `⟨p, q⟩`. |
| Names | `Trunc::exit`, not `Trunc_exit`. What belongs to a type or a construction is in its namespace. |
| Calls | A function that is called has its `()`: `it.next()`, `xs.partition()`, `xs.len()`. A field has none: `p.fst`. A proof has none either: `h.symm`, `hf.neg` ("Proofs are effectively non-data/non-computed", Minus, 2026-12-24). `fn origin → Point` is declared without, so it is a value: `origin`, and types alike, `Scope`. `heather check` warns, and it becomes an error once `lib/` is through ([[parentheses-of-a-call]]). With nothing before the dot it is the same: `Vec::new()`. |
| Before the dot | What a function is mostly about: `xs.map(f)`, `n.range()`, `x.dot(y)`. `gcd(a, b)` and `a.gcd(b)` are both fine. `max(a, b, c)` stays flat if it takes any number of them. What makes a value is named after its type: `Matrix::of(rows)`. |
| Turning and joining equations | `h.symm` and `h.trans(g)`, one name each. Where `b = a` is expected and both sides are known, a proof of `a = b` is enough: the elaborator writes the `h.symm` (Minus, 2026-12-24, [[equality-orientation-ergonomics]]). |
| Pairs | `(a, b)` has the type `A × B`. `Pair<A, B>` goes away, in goals too (Minus, 2026-12-24, [[product-type-sign]]). Where the order says too little, the parts have names: `(left: List<A>, right: List<A>)` ([[tuples-with-names]]). |
| After a bound | What follows `i < n` knows that `i < n`, after `∀`, `∃`, `∑` and `∏` alike. So `xs[i]` is allowed there (Minus, 2026-12-24, [[bounded-forall]], [[sum-body-knows-its-range]]). |
| "For all `i` below `m`" | `∀ i < m, …` ([[bounded-forall]]). |
| A test in a statement | `g.edge(a, b)` where a proposition is expected means that it is true ([[bool-as-proposition]]). |
| Parameters of a type | What it holds comes before the sizes, all in `<…>`: `Matrix<K, m, n>`, `Buffer<A, n>`, `Lanes<u32, 4>`, `Array<A, n>`. Round brackets are for a type that only has a number, `BitVec(8)`, and for one that says something, `Distance(g, s, a, d)`. |
| Lists with a length | A `Vec<A>` grows. An `Array<A, n>` has exactly `n` items, and `[A; n]` is its short form, as in Rust. A `Matrix<K, m, n>` is one block, `items: Array<K, m * n>`, for proofs and for programs (2026-12-24). A `Vector<K, n>` belongs to linear algebra, with `x + y` and `x.dot(y)` (Minus, 2026-12-24). |
| What belongs to a function | It stands below its name: `lower_bound::native` for its code, `lower_bound::time` for the theorem about its time, as `lower_bound::loop` already does (Minus, 2026-12-24). Done everywhere on 2026-12-24, with [scripts/native-names](../../scripts/native-names). |
| An entry | `A[i, j]`, and `x[i]` in a vector. |
| Code in documents | Follows the same rules as the library, also in sketches: `a * b` and `1`, not `M.mul(a, b)` and `M.one`. |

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
| `[a] ++ xs`, and `[a] + m` for a multiset `m` | done | [[list-literal-left-of-append]] |
| `⟨a, b⟩` for a witness or a conjunction, as a value and as a pattern | done | [[k1-anonymous-constructor-literals]] |
| `x ^ n`, `∑ i < n, f(i)`, `2` and `\|x\| <= e` for any class, declared as in `fn pow as ^(…)` | done, see [the design](../language/class-notation-design.md). Used all through `std/algebra` and `std/analysis` | [[k1-math-notation]] |
| `⊕` for exclusive or, and `^` only for powers | done | [[bitvec-xor-complement-symbols]] |
| `ℕ` as a second way to write `Nat` | done. Goals print `Nat` | [[k1-math-notation]] |
| `ℤ`, `ℚ` and `ℝ` for `Int`, `Rat` and `CReal` | done, declared with the type: `struct Rat as ℚ { … }`. Goals print `Rat`, as they print `Nat` (question 417). `lib/` uses them with the spelling pass | [[signs-for-the-kinds-of-numbers]] |
| `x / y` and `x⁻¹` for an ordered field, and `by positivity` | done, see [the design](../language/division-design.md). Used all through `std/algebra` and `std/analysis` | [[k1-math-notation]] |
| `*` on `ℕ` computes: `3 * 5 = 15 { Refl() }` | done | [[nat-times-sealed-in-refl]] |
| `∀ i < n, P`, `∃ i <= n, P` and `∀ x ∈ s, P` | done in the language, and in `ring/sums.hthr` | [[bounded-forall]] |
| `h: g.edge(a, b)` for `h: g.edge(a, b) = true` | done in the language. The library still writes `= true` | [[bool-as-proposition]] |
| `∈ ∉ ∪ ∩ ∖ ⊆`, `∑ x ∈ s, f(x)`, and `[1, 2]` where a set is expected, as a library declares them | done, for lists, `FinSet` and `Multiset`. `lib/std/finite` and `lib/std/graph` use them | [[finite-set-notation]] |
| `d ∣ n` for "divides", on any type with an instance of `Divisibility`. `a ≡ b (mod n)` is open | done | [[divides-and-congruence-notation]] |
| `λ => e` for a function of `Unit` | done | |
| `A * B` for two types, `Aᵀ` and `A[i, j]`, as a library declares them | done, see [the design](../language/class-notation-design.md). The matrices themselves are [planned](matrices-design.md) | [[matrix-symbols]] |
| The body of `∑ i < n` knows that `i < n` | done. Where `∑` is declared with terms `(i: ℕ) → i < n → K`, they get the proof, so `∑ i < len(xs), xs[i]` works. `Semiring::sum` isn't declared that way yet | [[sum-body-knows-its-range]] |
| `A × B` for the type of a pair, and `(a, b, c)` for `(a, (b, c))` | done, and what goals show. `lib/` still writes `Pair<A, B>` | [[product-type-sign]] |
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

## Minus's reading of matrix.hthr, 2026-12-24

The verdict: it mostly looks good, with a ton of small things that are wonky, and it could do with more comments. This
is the whole list, in three parts.

- Before: [matrix.hthr](../../lib/std/linear/matrix.hthr), as Minus read it.
- After: [5-after.hthr](matrices/5-after.hthr), the whole file as it would look by these rules. What is open is in
  [one type for a matrix](matrices-design.md#one-type-kept-as-it-is-in-memory). It is a trial, from before that type was decided. It **can't be checked yet**, since three things in it aren't built: `∀ i < m`, a test as a statement, and `h.symm`. `lib/std/linear` has the order of the parameters, `x.dot(y)`,
  `A.rows()` and the comments now, and no `K.add_assoc(_, _, _)`. The names of the list functions are left ([[names-into-namespaces]]).

Three pieces of it:

```heather
// before
struct Matrix<m: ℕ, n: ℕ, K> { entry: ℕ → ℕ → K }

fn all_long<K>(rows: List<List<K>>, n: ℕ) → Bool {
    match rows {
        Nil => true,
        Cons(row, rest) => same(len(row), n) && all_long(rest, n),
    }
}

fn of<K: Semiring>(rows: List<List<K>>, equal: all_long(rows, width(rows)) = true := by ground) → Matrix<len(rows), width(rows), K> {
    Matrix { entry: λ i j => or_pad(nth(or_pad(nth(rows, i), Nil), j), 0) }
}

// after, and `all_long` is gone
struct Matrix<K, m: ℕ, n: ℕ> { entry: ℕ → ℕ → K }

fn of<K: Semiring>(rows: List<List<K>>, equal: rows.all(λ row => row.len() == rows.width()) := by ground) → Matrix<K, rows.len(), rows.width()> {
    Matrix { entry: λ i j => rows.get(i).unwrap_or([]).get(j).unwrap_or(0) }
}
```

```heather
// before
theorem Matrix::mul_at<K: Semiring>({ m, n, p: ℕ }, A: Matrix<m, n, K>, B: Matrix<n, p, K>, i, j: ℕ, row: i < m, column: j < p):
    (A * B).at(i, j) = dot(A.row(i), B.column(j))

// after
theorem Matrix::mul_at<K: Semiring>({ m, n, p: ℕ }, A: Matrix<K, m, n>, B: Matrix<K, n, p>, i, j: ℕ, row: i < m, column: j < p): (A * B)[i, j] = A.row(i).dot(B.column(j))
```

```heather
// before
≈ ∑ k < n, ∑ l < p, A.entry(i, k) * (B.entry(k, l) * C.entry(l, j)) := K.sum_congr(n, λ k _ => K.sum_congr(p, λ l _ => K.mul_assoc(_, _, _))),

// after
≈ ∑ k < n, ∑ l < p, A[i, k] * (B[k, l] * C[l, j]) := K.sum_congr(n, λ k _ => K.sum_congr(p, λ l _ => K.mul_assoc)),
```

### Only in this file

| Where | What | Instead |
|---|---|---|
| [23](../../lib/std/linear/matrix.hthr#L23), [56](../../lib/std/linear/matrix.hthr#L56), [67](../../lib/std/linear/matrix.hthr#L67), [177](../../lib/std/linear/matrix.hthr#L177) | `Matrix<m, n, K>`, `Vector<n, K>`, `identity<n, K>` | `Matrix<K, m, n>`, `Vector<K, n>`, `identity<K, n>` |
| [27](../../lib/std/linear/matrix.hthr#L27) | `Matrix::at`, a second way to ask for an entry | It goes. `A[i, j]` asks for the same proofs and keeps them out of the term, so it works in a sum too |
| [32](../../lib/std/linear/matrix.hthr#L32) | `Matrix::width(rows)`, which isn't about a matrix | `rows.width()`, a function on a list of lists: how long the first row is |
| [39](../../lib/std/linear/matrix.hthr#L39) | `all_long`, a loop written by hand | `rows.all(λ row => …)`. `List::all` exists, in [distinct.hthr](../../lib/std/finite/distinct.hthr#L193), and belongs with the lists |
| [82](../../lib/std/linear/matrix.hthr#L82), [129](../../lib/std/linear/matrix.hthr#L129), [149](../../lib/std/linear/matrix.hthr#L149), [182](../../lib/std/linear/matrix.hthr#L182) | `A.entry(i, k)` where `i < m` and `k < n` are known | `A[i, k]`. Only definitions need `entry`, since they say what comes for all numbers |
| [212 to 221](../../lib/std/linear/matrix.hthr#L212) | Ten fields copied from the parents | They are found. Already done on `claude/matrices` |
| [189](../../lib/std/linear/matrix.hthr#L189), [203](../../lib/std/linear/matrix.hthr#L203) | `(Refl(): i = i)` | `Refl(i)`. Also done there |
| [260](../../lib/std/linear/matrix.hthr#L260), [267](../../lib/std/linear/matrix.hthr#L267) | `.rows` for a function that computes | `.rows()` |
| [47](../../lib/std/linear/matrix.hthr#L47), [89](../../lib/std/linear/matrix.hthr#L89), [147](../../lib/std/linear/matrix.hthr#L147), [179](../../lib/std/linear/matrix.hthr#L179), [210](../../lib/std/linear/matrix.hthr#L210) | No word about what the reader has to know | Comments: what a wrong `of` says, that a row stands upright, the idea of each longer proof |

### The same in many files

Counted in `lib/std`, 584 files, without comments. "By itself" says what could do it: `fmt` sees only the text, `rename` knows which declaration a
name means, and "try" needs types, so a script changes it and the check decides. After `rename`, [dot-calls](../../scripts/dot-calls) puts the first argument
before the dot.

| Written | How often | Should be | By itself | Works today? |
|---|---|---|---|---|
| `len(xs)` | 2,524 in 169 files | `xs.len()` | `rename` | Needs `len` in `namespace List`, and nothing in the language ([[names-into-namespaces]]) |
| `map(xs, f)`, `filter`, `take`, `drop`, `rev`, `foldr` | 1,752 in 130 | `xs.map(f)`, … | `rename` | The same |
| `nth(xs, i)` | 662 in 78 | `xs.get(i)`, an `Option`. `xs[i]` where `i` is inside | `rename` | The same |
| `or_pad(o, d)` | 48 in 16 | `o.unwrap_or(d)` | `rename` | Yes. `or_pad` is a second copy of `Option::unwrap_or` |
| `append(xs, ys)` | 1,020 in 105 | `xs ++ ys` | `rename` | Yes, and it is the same term |
| `same(a, b)` as a `Bool` | up to 964 in 151. Some are a local name | `a == b` | `rename` | Yes, and it is the same term: the instance that decides `a = b` on `ℕ` has `same(a, b)` as its answer ([condition.hthr](../../lib/std/core/condition.hthr#L8)) |
| `same(a, b) = true` in a statement | 72 in 25 | `a = b` | by hand, it says something else | Yes |
| `s.has(a) = true`, `g.edge(a, b) = true` in a statement | about 840 of 1,970 `= true` | `a ∈ s`, and `g.edge(a, b)` | by a script, since it is the same term | Yes. Done in `lib/std/finite` and `lib/std/graph`. [[bool-as-proposition]] sorts the rest |
| `(f(x)).left` | 654 in 119 | `f(x).left` | `fmt` | Yes |
| `K.add_assoc(_, _, _)` | about 700 with two or more `_` | `K.add_assoc` | try | Yes for theorems, where a proof is expected |
| `sym(_, _, h)`, `flip(h)` | 1,103 and 229 | `h.symm`, or nothing where both sides are known | `rename` | No, see below |
| `trans(_, _, _, h, g)`, `chain(h, g)` | 1,920 and 566 | `h.trans(g)` | `rename` | No, see below |
| `cong(f, _, _, h)`, `cong_fn(f, h)` | 827 and 714 | one name, and `rw(h)` where that does it | `rename` | Both work, for one thing |
| `fn empty → T` | 224 declared so, 402 as `fn empty() → T` | `fn empty() → T`, and `T::empty()` where it is used | `rename` finds the uses | Yes, and it is the same term |
| `inst fn` around a dictionary | 253 | `instance`, unless its name is used | `rename` | Yes, the style guide says so already |

`Buffer<A>(n)` and `Matrix<K, m, n>` are two ways to give a type its size, and an older type named `Buffer` has a third, `Buffer(A, n)`. All become `Buffer<A, n>` (Minus, 2026-12-24), as `Lanes<A, n>` is already. The list `Vector<A>(n)` is `Array<A, n>` now, with `v[i]` and `v.push(x)`, in [array.hthr](../../lib/std/data/vec/array.hthr).

The newer files have less of this, but not none. What the "files that show the style" have of it:

| | `len(` | Other list functions | `(f(x)).y` | `sym(_, _`, `trans(_, _` |
|---|---|---|---|---|
| [merge_sort.hthr](../../lib/std/cost/merge_sort.hthr) | 49 | 28 | done | 1 |
| [shortest.hthr](../../lib/std/graph/shortest.hthr) | | | done | 19 |
| [paths.hthr](../../lib/std/linear/paths.hthr) | 11 | 3 | | 3 |
| [multiset.hthr](../../lib/std/finite/multiset.hthr) | 4 | 2 | done | 3 |
| [write.hthr](../../lib/std/world/write.hthr), [hgrep.hthr](../../examples/world/hgrep.hthr), [vec.hthr](../../lib/std/memory/vec.hthr) | 6 | 7 | done | |
| [gcd.hthr](../../lib/std/number/gcd.hthr), [derivative.hthr](../../lib/std/analysis/calculus/derivative.hthr), [Hello.hthr](../../lib/x86/Thread/Programs/Hello.hthr) | | | 10 | |

`chinese.hthr`, `exp.hthr`, `sin_cos.hthr` and `growth.hthr` have next to nothing of it.

"Done" is from 2026-12-24, with `let x := …`, `xs ++ ys` and `T::empty()` in the same files. `gcd.hthr` waits for the number theory, which is changing it.

### Needs something first

| What one wants to write | Instead of | How often | What it takes |
|---|---|---|---|
| `∀ i < m, ∀ j < n, A[i, j] ≈ B[i, j]` | `∀ i, j: ℕ, ∀ row: i < m, ∀ column: j < n, …` | about 230, in three spellings | [[bounded-forall]] |
| `h.symm` and `h.trans(g)`, for `=` and `≈` | `flip(h)`, `chain(h, g)`, `K.symm(h)`, `K.trans(h, g)` | about 4,270 for `=` | [[special-forms-as-declarations]]: a method on an equation |
| `by omega` in a case that can't happen, whatever the goal is | `false_elim(by omega)`, `match (by omega: Empty) {}` | 29 and 39 | [[omega-closes-any-goal]] |
| The side of an `if` that is known | `rw(Condition::skipped(apart))` | 141 | Needs a design. `rw(h)` with `h: i = k` means something else already |
| `rows[i]` where nothing proves that `i` is inside | | | Nothing. `rows[i]` is the item and needs the proof, `rows.get(i)` is an `Option` |
| Goals that say `xs.len()` | Goals say `len(xs)` | | The printer, in the commit that moves the names ([[names-into-namespaces]]) |

### What comes next

1. The answers to 400 to 409 are all there (2026-12-24). 404 is one type for a matrix, `struct Matrix<K, m, n> { items: Array<K, m * n> }`.
2. `∀ i < m`, a test as a statement, and `h.symm`. Then the trial can be checked.
3. The repair of `lib/std/linear`, after `claude/matrices` is merged: that branch changes the same lines and has four more files in the same style.
4. Lists as a whole: `rename`, then `scripts/dot-calls`. The names and the order are in [[names-into-namespaces]]. It changes about 270 files in `lib/std`, so it needs a moment
   when few branches are open, best the one of the [spelling pass](spelling-pass.md).

## Minus's reading of six files, 2026-12-24

Three that were meant to be good, [rsa](../../lib/std/number/rsa.hthr), [clock](../../lib/std/world/clock.hthr) and [solve](../../lib/std/graph/solve.hthr), and three that aren't yet,
[seg_tree](../../lib/std/data/tree/seg_tree.hthr), [rat](../../lib/std/num/rat.hthr) and [window](../../lib/std/data/list/window.hthr).

| Remark | What came of it | State |
|---|---|---|
| `match Mod::eq_dec(x, 0)` is weird | `if zero: x = 0 { … } else { … }` | done in `lib/std/number` |
| `Mod::of_nat(a)` everywhere | `↑a`, see 411 below | done in `lib/std/number` |
| What does the theorem of RSA mean, is there a function? | `PublicKey`, `SecretKey`, `encrypt`, `decrypt` and `decrypt_encrypt` | done |
| A theorem whose statement runs a program is nice | `let time := clock.now(); was <= time` in [clock.hthr](../../lib/std/world/clock.hthr#L59). It works today, with a block after the colon | done |
| What is `Operator::Order`? Is there a proper hierarchy? | The class behind `<` and `<=`, without laws. There was no hierarchy, see 414 below | building, [[one-order-hierarchy]] |
| `Monotone(f)` should have a name | In [order.hthr](../../lib/std/algebra/order.hthr#L28), and used in `std/graph`. `Injective(f)` exists, and is written out in full at 7 places in 5 files | done for `Monotone` |
| `have absurd: Empty`, and then a `match` without arms | `False` is a name for it. `false_elim(by omega)` is one step, and later `by omega` alone | `solve.hthr` done, [[omega-closes-any-goal]] |
| An `if` with one branch closed and one open | All open, or none. 158 places in 101 files | next, [[formatter-keeps-line-breaks]] |
| `seg_` in front of every name | `SegTree::len` and `t.len()`. `scripts/prefixes` finds 115 such files with 2,301 names | open, [[names-into-namespaces]] |
| `op` needs a symbol, and shouldn't be passed everywhere | [A trial](seg-tree-after.hthr): `op` is part of the type, and is written `⋄` | the symbol is built, [[symbol-on-a-parameter]]. The tree is still to be rewritten |
| `SegMonoid` should be a monoid | `Monoid<A>(op)` in [algebra.hthr](../../lib/std/algebra/algebra.hthr), with instances for `+`, `*`, `min` and more | in the trial |
| `seg_two_le`, `seg_build_split` | They go. With `decreases xs.len()` there is no number to count down, and so no proof about it | in the trial |
| `rat.hthr` is horribly ugly | Its own instance does the rest by `ring` and `linarith` | open, [[rat-by-its-instance]] |
| `window_drop_prefix` isn't about windows | It and eight more are facts about `take`, `drop` and `-`. They go to the lists | with the list pass, [[names-into-namespaces]] |
| `append(take(xs, start), …)` reads inside out | `xs.take(start) ++ ys ++ xs.drop(start + ys.len())` | with the list pass |

Decided (Minus, 2026-12-24):

- **410.** `⋄` is the symbol for an operation that has none of its own, and any parameter may carry a symbol: `op as ⋄: A → A → A` ([[symbol-on-a-parameter]]).
- **411.** `↑a` works for `Mod(n)`, as for every semiring: `(↑a: Mod(n)) ^ k = ↑(a ^ k)` ([[casting-standard]]).
- **412.** Lemmas about a function live in a namespace with its name, `window::len` and `totient::pos`. The function itself belongs to the type that it is about, so that `xs.window(1, 3)` works.
- **413.** No type of its own for a window, for now. It would be nice if a window and the slice `&mut xs[1..3]` were one thing, so this can come back with [the slices](../language/ownership-k1-design.md).
- What makes a value and what works on it are written differently: `SegTree::of(op, xs)`, and then `l.join(r)`, not `join(l, r)`.
- A lemma stands in the file of what it is about. The three about primes behind RSA are in `euler.hthr` now.

- **414.** One hierarchy of orders, by type: `Preorder`, `PartialOrder`, and today's `Order` as `LinearOrder` later, with joins and meets on top ([[one-order-hierarchy]]).

- **428.** A function says in its signature what it tests: `<A: Order + Decidable(<)>`. `Decidable(R)` is the one notion for every relation, and took the place of `DecidableRel` and `DecideLe`
  ([[decidable-relations-and-comparison]], [examples](../../crates/k1-cli/tests/decidable.hthr)). Built.
- **432.** `out: &mut impl Write` for `<W: Write>(out: &mut W)`, as in Rust. In a result it is refused, since nobody would learn the type. [The type of an open file](../../issues/type-of-a-file-follows-from-the-disk.md) could then go away, too
- **433.** `test gcd(1071, 462) = 21;` for a theorem about one value that nobody uses. It has no name and is not in the interface of its module. Without a proof Heather computes, and it can have variables, statements and a proof

Other things that exist twice are listed in [[classes-made-twice]].

## Minus's reading of cat.hthr, 2026-12-24

"Overall this is good, to be clear, it shows the breadth of what we can do but there's also a lot of elegance we can improve upon."
[As it is now](../../examples/world/cat.hthr), and [as it could look](cat-after.hthr) once the rest of this table is built. Since 24 December 2026 most of it is the same.

| Remark | What to do | State |
|---|---|---|
| How are errors done, as in Rust? | `Result` and `?`, also for `write` and `print`. "We don't want panics. Result. Println should give result too." | `?` works, and `return`, `break` and `continue` ([proof guide](../proof-guide.md#leaving-early)). `write` and `print` return a `Result` too, and `main` says `cat: no space left` ([how](../language/outside-world-design.md#16-a-write-says-whether-it-worked)). `defer` is open: [[defer-and-results-that-nobody-looks-at]] |
| `complain` asks for format strings | `f"cat: {name}: {why}\n"`, in the program and in the theorem | done |
| `show` and `one` are questionable names | One function, `print_file`, that returns a `Result`. Then `cat` is a loop with one `match` | done |
| `map(files, shown)` | `files.flat_map(λ file => file.text)`. For `map` alone, `files.map(shown)` comes with the list pass, [[names-into-namespaces]] | done |
| `joined` by receiver? | `xss.flatten` and `xs.flat_map(f)` in `std::data::list::flatten`. The other `joined`, `Regex::concat` and `list_concat_monoid` are gone | done, but for the `concat` in the tactic `omega`, and `lib/native` |
| `drained(Input::new(file))` | `drained` is what is left of a file after reading all of it, and `contents` what came out. A theorem about the good case needs neither: `disk.read_all(names) = Ok(texts)`. One about trouble gets one value, `Reading { name, text, trouble }`, since a file that breaks off has both | one value, `Found`, is done. `read_all` and the name `Reading` come with the new `cat` |
| What `cat_does` says is opaque | One theorem for each case that somebody asks about: `cat_joins` (all is well, "much more elegant"), and `cat_tells`, a `match` on the answer that says what each one means. What all cases share stands above the `match`. "Kinda verbose in the prop statement but also quite elegant for pinning down what each case *means*." | with the new `cat` |
| "Having to explicitly reproduce errors is kinda eh", and "can we define cat_joins in terms of cat_tells then?" | One full theorem, `cat_tells`, and small ones that follow from it and say only what somebody asks about. No syntax for it | [[theorems-say-what-changes]] |
| `let was := (out: out.text, errors: errors.text)` is "beautiful" | Tuples whose parts have names | done, [[tuples-with-names]] |
| What if one forgets to close a file? | It is an error (agreed), and `defer disk.close(file);` runs at every way out | [[defer-and-results-that-nobody-looks-at]] |
| Statements with `∧` on one long line | Each part on its own line, with the `∧` in front. A formatter rule: if a statement with `∧` breaks, it breaks at every `∧` of the outermost level | in the [style guide](../style-guide.md), and for the formatter [[formatter-keeps-line-breaks]] |
| `fn main` and `start` on one line | A signature breaks by what the parameters are, and then the body has lines of its own, too | in the [style guide](../style-guide.md), and for the formatter [[formatter-keeps-line-breaks]] |
| `disk.found(names)` | A function beside a class follows a dot, as its fields do | [[function-beside-a-class-after-a-dot]] |
| Proofs should be more programmatic, to be read naturally | They go along the program, loop by loop, in the names of the source. `follow` is a tactic that opens the program in the goal, and ordinary theorems carry facts through its loops: no second language | a design with several ways, [[proofs-that-follow-the-program]] |

`fn start` goes away when `main` gets its things by the names of its parameters (question 152).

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
