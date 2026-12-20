# K1 Expression-Position Tactics (No Separate Tactic Mode)

**Status:** Design sketch (2026-12-20).  
**Companion docs:** [k1-language-cut-list.md](k1-language-cut-list.md), [k1-registry-snapshot-design.md](k1-registry-snapshot-design.md).  
**Builds directly on:** [crates/elab-v2-arena/src/tactics.rs](../../crates/elab-v2-arena/src/tactics.rs) and [crates/elab-v2-arena/src/omega.rs](../../crates/elab-v2-arena/src/omega.rs).

## Goal

Eliminate Lean 4 / Rocq's **"programming mode vs proof mode"** split. In Heather/K1, tactics are not a separate imperative DSL hidden behind `by { ... }` — they are **ordinary term producers used inline wherever an expected type is known**.

```hthr
// Today (awkward mode switch):
let x = xs.at(i, by { omega() });
theorem add_comm(a, b: Nat): a + b = b + a { by { calc { ... } } }

// Target (one unified language):
let x = xs.at(i, omega());
let h: a < b = omega();
theorem add_comm(a, b: Nat): a + b = b + a := calc {
    a + b = b + a by omega();
};
theorem foo(a, b: Nat): P(a, b) := {
    let step = rw(h1, h2);
    apply(main_lemma, step, omega())
};
```

---

## 1. Why K1 Makes This Dramatically Easier Than Legacy Heather

In K1, **every** tactic (`omega`, `linarith`, `rw`, `simp`, `calc`, `nat_ring`, `apply`, external `cs_grind`/`bv_decide`) is already a **zero-trust proof-term producer**:
- Input: current local context `ctx`, expected goal type `G`, and ordinary elaborated arguments.
- Output: a concrete K1 expression `p` verified by `k1-arena` to have type `G`.
- No mutable tactic state machine, no `format! → parse → re-elab`, no custom axioms.

Because the kernel interface is already `check(ctx, p, G)`, a tactic call is semantically **just a checking-mode expression** (`check(e, G)`).

---

## 2. Dispatch Rule (Zero New Grammar Islands!)

In `Elab::check(expr, goal)`:

1. Parse `omega()`, `simp(h)`, `rw(...)`, `calc { ... }`, `apply(f)`, `defer()` using the **exact same expression parser** (`syntax-v2` only needs `calc { ... }` as a compact expression form).
2. During name resolution of a call head `f(args...)` in **checking mode** (with known `goal`):
   - **Normal lexical/global values win first** (so a local variable named `simp` or a user function `omega` is never shadowed unexpectedly).
   - If `f` resolves to a **registered tactic producer** (builtin in `k1-tactics`/`k1-omega` or imported via the `RegistryView` tactic table), dispatch `Elab::tactic(f, goal, args)` directly — **no `by` keyword required**.
   - If the module hasn't synchronized tactic arithmetic yet, trigger the exact same cold-path `retry_tactics` path `omega.rs:54` already uses!
3. **In inference mode** (no expected type, e.g., `let h = omega();`): emit a crisp diagnostic: `"tactic `omega` needs an expected type (write `let h: P = omega();`)"`.
4. **Keep `by` as optional disambiguation / sugar:** `by omega()`, `by calc { ... }`, and `by { ... }` continue to work cleanly when a value shares a tactic's name or when chaining multiple proof steps reads better.

### What about `apply` and `defer` while programming?
- `apply(lemma, ...)` elaborates `lemma` against `goal` and leaves any unresolved premise holes as **local inline obligations** — either closed immediately by positional/named arguments (`omega()`, `h`) or left as `defer()` / `_` reported cleanly as typed holes with their exact remaining context.
- This directly realizes Minus's original goal: write ordinary program code, drop `omega()` where a bound proof is needed, drop `apply(...)` to lean on a lemma, and never jump into a separate mode.

---

## 3. Interaction with `calc` and Blocks

- **`calc { ... }`** parses as a single expression node (`Expr::Calc`), accepted both inline (`let h = calc { ... };`, `theorem t := calc { ... };`) and after `by` (`by calc { ... }`).
- **Sequencing:** Inside an ordinary `{ ... }` block, `let h: P = rw(e, rest);` and `let h: Q = omega();` are just ordinary `let` bindings — **no separate tactic-statement grammar** needed (`suffices`/`require` are literally `let h: P = ...;`).
- **Rewriting a continuation (`rw` / `rewrite`):** `rewrite(h, body)` takes a normal expression/block body in checking mode, rewrites the goal type, checks `body` against the rewritten goal, and wraps the equality transport — again an ordinary expression call!

---

## 4. Safety, Caching & Parser Cost

- **Parser cost:** **Negative** (actually *simpler* than keeping `by { ... }` + standalone `calc` + `suffices` + `require` as distinct islands).
- **Soundness:** Identical to today — every tactic output passes through `k1-arena`'s checker before publication.
- **Zero overhead for non-tactic code:** Hot path only checks the cold `tactics` branch when normal lookup misses a value and finds a tactic tag (or explicit `by`).
- **External proof producers (`cs_grind`, `grind`, `bv_decide`):** Plug into the exact same `(ctx, goal, args) -> K1 wire term` contract!

---

## 5. Rollout Sketch

1. Add tactic-head fallback in `elab-v2-arena/src/surface.rs` when in checking mode (`check_at`) and `name` matches a builtin/registered tactic (never shadowing locals/globals).
2. Allow `retry_tactics` in `omega.rs` to detect tactic-head calls (not only `Expr::By`) cleanly on cold path.
3. Add `by calc { ... }` and bare `calc { ... }` expression form in `syntax-v2` (reusing `k1-tactics/src/calc.rs`).
4. Add `defer()` typed-hole reporting with remaining goal + local context in CLI diagnostics.
5. Migrate new Wave 7+ proofs to drop redundant `by { ... }` wrappers and keep tests covering value-vs-tactic shadowing.
