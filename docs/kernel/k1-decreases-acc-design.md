# K1 `decreases` → `Acc` Lowering & Auto Unfolding Equation

**Status:** Design sketch (2026-12-20).  
**Companion docs:** [k1-language-cut-list.md](k1-language-cut-list.md), [k1-expr-tactics-design.md](k1-expr-tactics-design.md).  
**Kernel impact:** **Zero new kernel rules.** Keeps `k1`, `k1-arena`, `lean/k1/`, and `no-uip-model.md` completely untouched (predicative, no `sAcc` singleton-elim, no UIP/K).

## Implemented subset

The arena elaborator accepts a single function with a Nat measure. It
registers an opaque `f_eq` alongside the transparent `f#step` and `f`.
The registry and automatic simplifier integration below remain proposals.
For example, the generated equation works on an open argument.

```hthr
fn countdown(n: Nat) -> Nat decreases n {
    match n { Zero => 0, Succ(k) => countdown(k) }
}
theorem step(k: Nat): countdown(Succ(k)) == countdown(k) = countdown_eq(Succ(k));

fn count(mut x: Nat) -> Nat {
    var total := 0;
    while x > 0 decreasing x {
        x = x - 1;
        total = Succ(total);
    }
    total
}
```

* [Equation generation](../../crates/elab-v2-arena/src/decreases/equation.rs)
  proves pointwise congruence through generalized Nat matches and transports
  direct calls with `J`. Induction on one accessibility witness and cases on
  the other prove equality of the computed results. Cases on `nat_lt_wf`
  then expose one recursor step. If a call depends on a binder that would
  require function extensionality, the entire declaration fails atomically.
* [Block lowering](../../crates/elab-v2-arena/src/block.rs) closes the local
  helper over its environment and passes each visible mutable slot separately.
  Nat guards test positivity. Comparisons with literal zero support `x > 0`,
  `0 < x` and disequality. A Bool guard must compute to False at measure zero.
  The successor branch retains an equality for `omega()`. Both `decreasing`
  and `decreases` introduce the measure.
* [Strict code generation](../../crates/k1-codegen/src/decreases.rs) uses
  `erase_decls` with the checked declaration stream so it can audit opaque
  proofs. For unary Nat functions such as `halve` and `countdown`, it matches
  the unfolding equation and emits Nat branches and direct recursive calls.
  The ordinary runtime depth limit applies. General step expressions and
  compilation of local loop helpers are outside this specialization.

## Goal

Give K1 **clean, `fuel`-free general recursion** (`decreases measure`) and **total `while` loops** (`while cond decreasing measure`) across the **129 `lib/` files** using `decreases` and **60 files** using `while`, while keeping the elaborated kernel term small, predicative, and easy to reason about.

```hthr
fn gcd(a, b: Nat): Nat
    decreases b
{
    match b {
        0 => a,
        _ => gcd(b, a % b), // obligation: a % b < b (closed by omega() or explicit proof)
    }
}
```

Callers see `gcd: Nat -> Nat -> Nat` and an auto-generated unfolding equation `gcd_eq` — **no `fuel: Nat` parameter and no `Acc` noise ever leaks into specs or call sites**.

---

## 1. Standard Library Core (Zero Kernel Changes)

`Acc` is an ordinary nominal `IndBlock` in K1:

```hthr
inductive Acc<A, R: A -> A -> Type>(x: A): Type {
    intro(inv: (y: A) -> R(y, x) -> Acc(R, y)),
}
```

Its standard K1 recursor `Acc::rec` reduces strictly via `iota` whenever applied to `Acc::intro(inv)`:
```
Acc::rec(P, step, x, Acc::intro(inv))  ≡  step(x, inv, |y, h| Acc::rec(P, step, y, inv(y, h)))
```
For `Nat`, `nat_lt_wf: (n: Nat) -> Acc(Nat::lt, n)` is a 10-line zero-axiom proof by structural induction on `n` (and `lex_wf` / `measure_wf` lift any `m: Args -> Nat` or lexicographic tuple `(Nat, Nat)` in 15 lines each).

---

## 2. Desugaring `fn f(x: A): B decreases m(x) { body }`

Inside `elab-v2-arena`, a `decreases`-annotated function compiles into **three simple declarations**:

1. **Step functional `f#step`** (non-recursive):
   - Replaces each recursive call `f(x')` inside `body` with `rec(x', h_dec)` where `h_dec: m(x') < m(x)`.
   - If the user didn't pass an explicit proof, `h_dec` is solved inline by the **exact same expression-position tactic path** (`omega()`, local assumptions, or a crisp error showing the unproved decrease goal!).
   - *Key insight:* `body` is typechecked **once** against the expected return type `B`, capturing local branch refinements (`match`/`if`) in the obligation context.

2. **Public function `f(x: A): B`**:
   ```hthr
   fn f(x: A): B := Acc::rec(
       |a, _| B,
       |a, _, rec| f#step(a, rec),
       x,
       measure_wf(m, x),
   );
   ```
   - `k1-arena` checks `f` as an ordinary transparent definition using only `IndBlock` + `iota`.
   - For **computation inside `k1-codegen`**, `k1-codegen` recognizes the `Acc::rec(..., measure_wf(...))` wrapper (or erases the `Acc` proof argument directly!) and compiles `f` straight to a **fast tail-call loop / direct recursive C function** with zero `Acc` runtime overhead.

3. **Auto unfolding equation `f_eq`**:
   ```hthr
   theorem f_eq(x: A): f(x) = f#step(x, |y, _| f(y)) := ...
   ```
   - Proved automatically by one `Acc::rec` `iota` step + `Acc` witness irrelevance (either via `funext` for arbitrary `R`, or by a direct `Nat` strong-induction independence lemma when `f#step` satisfies a tiny `rec`-extensionality step generated automatically from the AST — **no UIP and no `sAcc` needed!**).
   - Registered on `f` in the immutable `RegistryDelta` so `simp` / `rw(f_eq)` / `omega` can unfold `f(x)` on demand without touching `Acc` internals.

---

## 3. Why Ordinary `Acc` (and Not `sAcc` / Guarded `Fix`)

| Property | Ordinary `Acc` + `f_eq` | `sAcc` + singleton elim / `Fix` |
|---|---|---|
| Kernel changes | **0** | New strict-prop former + conversion rules |
| `no-uip-model.md` / `ZFSet.{4}` | **Unchanged** | Subtle open-term & Gpd model obligations |
| `k1-arena` speed | **Unchanged** | Extra conversion checks on every term |
| `f(closed)` reduction | Via `f_eq` + `k1-codegen` erasure | Direct β under guard |
| Proof-irrelevant `f_eq` | Works via `nat_lt_wf` step lemma (zero `funext`!) | Definitional |

For `measure: Args -> Nat`, **note the nice trick**: if `nat_lt_wf` is constructed structurally (`Zero` → base, `Succ(n)` → `intro(|y, h| ...)`), evaluating `f(x)` on a concrete numeral even unfolds cleanly via `iota` — and because `f#step` only applies `rec` directly to concrete recursive arguments (never comparing `rec` closures intensionally), `elab-v2-arena` can prove `f_eq(x)` constructively without `funext` or UIP by showing `f#step` respects pointwise-equal `rec` arguments!

---

## 4. `while cond decreasing m { body }`

A total `while` loop is literally **a local `decreases` helper** over the block's live `var` slots (from [block.rs](../../crates/elab-v2-arena/src/block.rs)):

```hthr
while cond decreasing m(s1, s2) {
    // updates s1, s2
}
```
desugars to:
```hthr
fn #loop(s1: T1, s2: T2): (T1, T2) decreases m(s1, s2) {
    if cond {
        let (s1', s2') = body;
        #loop(s1', s2')
    } else {
        (s1, s2)
    }
}
let (s1, s2) = #loop(s1, s2);
```
Same single `Acc` lowering, same `omega()` decrease discharge, zero separate `while` checker!

---

## 5. Rollout Sketch

1. Put `Acc`, `nat_lt_wf`, `measure_wf`, `lex_wf`, and strong-induction `f_eq` helper in `k1-corpus` / K1 stdlib (zero axioms, zero `funext`).
2. Add `decreases` lowering in `elab-v2-arena/src/nominal.rs` (or a small new `src/decreases.rs`, ~200 LOC) emitting `f#step`, `f`, and `f_eq`.
3. Reuse the expression-position tactic hook to close `m(x') < m(x)` automatically when `omega()` succeeds; otherwise emit a crisp error showing the recursive call span and decrease inequality.
4. Desugar `while cond decreasing m { ... }` onto the same lowering using `block.rs`'s existing SSA slot list.
5. Teach `k1-codegen` to erase `Acc` witness args on lowered `decreases` wrappers so generated C99 loops have zero overhead.
6. Deferred for later: mutual `decreases` groups (reuse the same `Sum` + lexicographic `(measure, member_rank)` trick once single-fn `decreases` lands).
