# K1 Cutover Decisions (2026-12-20)

Settled decisions from Minus ahead of full K1 cutover:

1. **Qualified headers (`fn Nat::add`) ≡ `namespace Nat { fn add }`** — *Agreed.* Treat `A::b` headers in `elab-v2-arena` and `k1-modules` identically to nested `namespace` blocks (zero new concepts; `syntax-v2` already parses both via `HR`).
2. **Selective re-exports & visibility (`export` / `priv` / `interface`)** — *Proposed (awaiting final nod on scope):* add tiny `priv` + selective `export` name filter in `k1-modules` (zero kernel cost; enables real `common.hthr`/`data.hthr`/`numbers.hthr` facades) and module-opaque `interface fn` (reusing K1's existing opaque-vs-transparent split); defer richer `pkg`/multi-tier visibility.
3. **Class inheritance (`class X<C> extends ToNat<C>`)** — *Agreed.* Auto-emit superclass coercions/projections and default evidence fields in `elab-v2-arena` so `num`/`data`/`math` stop threading superclass dicts by hand.
4. **Core operator classes in prelude (`Not`, `And`, `Or`, `Ord`)** — *Agreed.* Add `!`, `&&`, `||`, `<=` as prelude class projections (standalone carrier designations can still be evaluated separately if ever needed).
5. **Auto-registering imported tactics & `GrindRule` groups via `.k1r` sidecars** — *Agreed.* Record typed tactic-entry and rule-group/trigger metadata in `.k1r` sidecars so `import std::tactic::bool_taut` enables `by bool_taut()` automatically with zero global mutable state.
6. **Carrier-dispatched `omega()` / `ring()` / `linarith()` on `Nat`, `Int`, and `Rat`** — *Agreed.* Wire `IP`'s `int_omega` / `rat_ring` / general `CutSat` into `elab-v2-arena` dispatch by goal carrier type.
7. **Unified `heather-k1` daily-driver CLI (`check` / `fmt` / `build` / `replay` / `gc`)** — *Agreed.* Bring `k1-cli` UX close enough to the legacy `heather` CLI that a real project can switch over cleanly and drive the full cutover.
