# Checks Requiring Execution (`to-run.md`)

Because this audit is strictly read-only and never builds, compiles, tests, or runs Heather or Cargo, items that only a live run can settle are logged below with minimal reproducers and exact commands.

## 1. `L-13` — Dual hypothesis readings in `match` arms (`01-language.md`)

**Question:** When an outer hypothesis `h: P(x)` depends on a scrutinee `x` that is matched without `generalizing (h)`, does `elab-v2-arena` auto-generalize `h` (refining its type to `P(Zero)` / `P(Succ(k))` in each arm), or only `self.facts`?

**Minimal reproducer (`repro_l13.hthr`):**
```heather
fn is_zero(n: Nat) → Bool {
  match n {
    Zero => True,
    Succ(_) => False,
  }
}

theorem outer_hyp_refined(n: Nat, h: is_zero(n) == True): n == Zero {
  match n {
    Zero => Refl(),
    Succ(_) => match h {},
  }
}
```

**Command:**
```bash
heather check repro_l13.hthr
```
- **Expected if `L-13` holds:** fails in the `Succ(_)` arm unless `generalizing (h)` is written explicitly.
- **Expected if `L-13` is disproved:** passes without `generalizing (h)`.

## 2. `X-04` — Conversion-verdict memo (`self.vm.decided`) across irrelevant vs relevant types (`05-tests.md`)

**Question:** `crates/k1-arena/src/judge.rs:310-321` keys `self.vm.decided: HashMap<(u32, u32), bool>` on `(spell(x), spell(y))` without `ty`. Does comparing two distinct variables or closures first at `Squash(Nat)` / `Unit` and then at `Nat` in the same declaration transaction ever reuse a cached `true` verdict?

**Minimal reproducer (`repro_x04.hthr`):**
```heather
axiom a: Nat;
axiom b: Nat;
axiom p: Squash(Nat);

theorem leak_check(f: (x: Unit) → Nat, h_irrel: (λ u: Unit => u) == (λ _: Unit => Unit::Mk())): a == b {
  Refl()
}
```
*(More directly, construct a unit test in `crates/k1-arena/tests/differential.rs` building one shared closure pair `(x, y)` checked convertible at `Unit`/`Squash(Nat)` and immediately compared at `Nat` in the same `Arena` transaction.)*

**Command:**
```bash
cargo test -p k1-arena --test differential
```

## 3. `L-10` / `L-11` / `T-07` — Silent miselaboration smoke checks (`01-language.md`, `02-tactics.md`)

**Question:** Confirm at runtime that `heather check` currently accepts (with wrong semantics) reversed named constructor arguments, destructuring `let` bindings, and bogus `register simp` directives on baseline `39bdada87`.

**Minimal reproducer (`repro_dead_surface.hthr`):**
```heather
struct Rect { w: Nat, h: Nat }

fn swapped(x: Nat, y: Nat) → Rect { Rect(h := x, w := y) }

theorem swapped_is_positional(x: Nat, y: Nat): swapped(x, y).w == x {
  Refl()
}

register simp totally_nonexistent_lemma;
```

**Command:**
```bash
heather check repro_dead_surface.hthr
```
- **Expected if `L-10` and `T-07` hold:** `heather check` exits `0`, proving `Rect(h := x, w := y).w == x` (silent field swap!) and accepting `register simp totally_nonexistent_lemma` without error.
