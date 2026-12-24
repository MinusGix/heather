**1. Every error in one run.** Medium. `crates/k1-modules/src/lib.rs`, `crates/elab-v2-arena/src/lib.rs`. [check-reports-every-error](../../issues/check-reports-every-error.md)

```heather
theorem a: 1 = 2 { Refl() }
theorem b: 1 = 3 { Refl() }
```

Today only `a` is reported, and likewise only the first `?hole`. It helps every person, every agent and the editor on every file.

**2. Each arm knows its case.** Medium. `crates/syntax-v2/src/parser.rs`, `crates/elab-v2-arena/src/nominal.rs`. [match-arm-equation-k1](../../issues/match-arm-equation-k1.md), [match-eqbind-generalizes-passed-hypotheses](../../issues/match-eqbind-generalizes-passed-hypotheses.md)

```heather
theorem pick(c: Bool, P, Q: Sort, yes: c = true → P, no: c = false → Q): P ∨ Q {
    match h: c { true => Inl(yes(h)), false => Inr(no(h)) } }
```

Today: "unknown name `h`". 386 old files used it. The hypotheses should change with the case too, without `generalizing`, which the new library writes over 800 times.

**3. `omega` reads ordinary claims.** Medium. `crates/k1-omega`, `crates/elab-v2-arena/src/omega.rs`. [omega-closes-arbitrary-goal-by-contradiction](../../issues/omega-closes-arbitrary-goal-by-contradiction.md), [omega-div-mod-goal-cost](../../issues/omega-div-mod-goal-cost.md)

```heather
theorem o(a, b: Nat): a < b ∨ b <= a { by omega }
theorem d(n: Nat, h: n < 256): n / 16 < 16 { by omega }
```

Today the first is "unsupported", and the second gets a counterexample that is false: `n / 16 = 16, n = 0`. A tactic that prints a false counterexample sends the reader looking for a mistake that isn't there.

**4. A function may call itself wherever it wants, and others too.** Medium. `crates/elab-v2-arena/src/{decreases,nominal}.rs`. [fn-recursion-means-the-function](../../issues/fn-recursion-means-the-function.md), [mutual-recursion-measure-synthesis](../../issues/mutual-recursion-measure-synthesis.md), [decreases-on-theorems](../../issues/decreases-on-theorems.md)

```heather
fn sum(n: Nat) → Nat { Succ(match n { Zero => 0, Succ(k) => sum(k) }) }
fn even(n: Nat) → Bool { match n { Zero => true, Succ(k) => odd(k) } }    // and odd calls even
```

Today: "unknown name `sum`", "unknown name `odd`". If the library has a function of that name, the call silently means that one.

**5. Compare values of your own type.** Medium. `crates/k1-derive`, `crates/elab-v2-arena/src/derive_wire.rs`. [decidable-equality-for-own-types](../../issues/decidable-equality-for-own-types.md)

```heather
inductive Color { Red, Green }    generate decidable_eq(Color);
fn same(a, b: Color) → Bool { if a = b { true } else { false } }
```

Today: "this proposition has no `Decide` instance". The function is generated, and nothing makes `=` use it.

**6. Join lists and strings with `++`.** Medium. The operators of the elaborator, `lib/std/num/operators.hthr`, `lib/std/data/list`, `lib/std/text`. [append-and-other-operators-k1](../../issues/append-and-other-operators-k1.md)

```heather
fn f(xs: List<Nat>) → List<Nat> { [1] ++ xs }
fn g(s: String) → String { "a" ++ s }
```

Today: "define Concat in scope to use ++".

**7. Leave a loop or a function early, and ranges.** Large. `crates/elab-v2-arena/src/{block,loops}.rs`, `lib/std/core/loop.hthr`. [pure-imperative-statements](../../issues/pure-imperative-statements.md)

```heather
for x in xs { if x = c { return Some(i); } i := i + 1; }
for i in 1..n { … xs[i] … }    xs[2..]
```

Today: "use a block tail expression instead of return". `let x := o?;` belongs to it ([question-mark-leaves-early](../../issues/question-mark-leaves-early.md)).

**8. Trees, maps and heaps that one can prove things with.** Large in all, for about three sessions side by side. `lib/std/data/{tree,map,hash,heap}`. [search-trees-and-maps-laws](../../issues/search-trees-and-maps-laws.md), [heaps-sequences-and-range-trees-laws](../../issues/heaps-sequences-and-range-trees-laws.md), [data-structures-stored-in-lists](../../issues/data-structures-stored-in-lists.md)

```heather
theorem t<V>(m: WBTree<Nat, V>, k: Nat, v: V):
    wb_lookup(wb_nat_order(), wb_insert(wb_nat_order(), m, k, v), k) = Some(v)
```

Today the functions are there and this isn't proved. Thread 148 of [parallel-work](parallel-work.md) waits for this list.

**9. Division, and real numbers with the algebra.** Medium each. The elaborator and `lib/std/algebra` for the first (built on `claude/design-division`), `lib/std/num/creal.hthr` and `lib/std/analysis/real` for the second. [k1-math-notation](../../issues/k1-math-notation.md), [real-completeness-interfaces](../../issues/real-completeness-interfaces.md)

```heather
fn half_of<K: OrderedField>(x: K) → K { x / 2 }
theorem t(x, y: CReal): x + y ≈ y + x { by ring }
```

Today: "`/` has no meaning on `K`", "`+` has no meaning on `CReal`". So no theorem of the calculus library applies to the reals. `exp`, `log`, `sin` and `cos` (thread 147) wait for it.

**10. Compiled programs made of several functions, in a file that C can link.** Large. Under way in the threads for machine code and object files. `lib/native/machine`, `lib/native/object`, `crates/k1-cli/src/build`. [x86-calls-stack-frames](../../issues/x86-calls-stack-frames.md), [elf64-structured-image](../../issues/elf64-structured-image.md)

```heather
fn twice(a, b: u64) → u64 { let c := mix(a, b); mix(c, a) }
// heather build main.hthr --export twice --obj twice.o
```

Today a call is read but gives no machine code. Tables of constants ([owned-table-after-routine](../../issues/owned-table-after-routine.md)) come right after: CRC-32, SHA-256, regular expressions and the lexer wait for them.

**11. Proofs about loops.** Large. `crates/elab-v2-arena/src/tactics/ground`, `lib/std/data/list`. [loop-and-invariant-tactics](../../issues/loop-and-invariant-tactics.md), [loop-invariant-in-source-k1](../../issues/loop-invariant-in-source-k1.md)

```heather
theorem b(xs: List<Nat>, i: Nat, h: Inv(xs, i), g: i < len(xs)):
    Inv(update(xs, i, |x: Nat| 0), i + 1) { by ground }
```

Today `ground` can't prove it as soon as a list is written to. On six old proofs such tactics cut 426 lines to 102.

**12. A check that a buffer isn't used after it was given away.** Large. The [design](../language/ownership-k1-design.md) and a prototype are there. Later `lib/native/owning`. [ownership-checker](../../issues/ownership-checker.md)

```heather
let mut ys = xs;  ys[0] := 7;
(xs, ys)
```

Changing `ys` in place would change `xs` too. Today `by read` accepts this, and the machine stage answers `ok = false` with no name, line or reason.

**13. Errors, goals and types while you edit.** Large. Under way in the editor thread. `crates/k1-cli`, `crates/k1-modules`. [lsp-from-the-meta-layer](../../issues/lsp-from-the-meta-layer.md). It needs number 1.

**14. Two small commands.** Small and medium. `crates/k1-cli`, `crates/k1-modules`. [axioms-behind-a-theorem](../../issues/axioms-behind-a-theorem.md), [heather-eval](../../issues/heather-eval.md)

```text
heather check main.hthr --axioms uses     →  uses rests on: bad
heather eval main.hthr 'halves(10)'       →  Some(5)
```

Today `check` names the axioms of everything that is imported, not of one theorem, and `run` knows only numbers, `Bool`s and lists of numbers.

**15. Proofs that Lean and Rocq can check.** Medium to large, a new crate. [heather-proof-export](../../issues/heather-proof-export.md)

```text
heather export main.hthr --theorem sort_sorted --to lean
```

The old exporter did this for 3,833 of the 3,921 definitions and theorems of the library then. Today there is none. It is the strongest evidence for somebody who doesn't trust our kernels, and the next area on the roadmap.
