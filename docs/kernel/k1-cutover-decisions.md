# K1 Cutover Decisions (2026-12-20)

Settled decisions from Minus ahead of full K1 cutover:

1. **Qualified headers (`fn Nat::add`) ≡ `namespace Nat { fn add }`** — *Landed (`IT` @ `4e77ab13b`).* Identical to nested `namespace` blocks in `elab-v2-arena` and `k1-modules` (`syntax-v2` via `HR`).
2. **Selective re-exports & visibility (`export` / `priv` / `interface`)** — *Landed (`JH` @ `581365e93`).* `priv` hides names while keeping kernel slots + cutoff; selective `export` preserves identity/diamond/invalidation; module-opaque `interface fn` unfolds locally and seals on import with zero kernel changes.
3. **Class inheritance (`class X<C> extends ToNat<C>`)** — *Landed (`IT` @ `4e77ab13b`).* Auto superclass coercions/projections and default evidence fields in `elab-v2-arena`.
4. **Core operator classes in prelude (`Not`, `And`, `Or`, `Ord`)** — *Landed (`IT` @ `4e77ab13b`).* Opt-in prelude class projections for `!`, `&&`, `||`, `<=`.
5. **Auto-registering imported tactics & `GrindRule` groups via `.k1r` sidecars** — *Landed (`IT` @ `4e77ab13b`).* Typed tactic-entry and rule-group/trigger metadata in `.k1r` sidecars (`bool_taut()` and grouped rewrite rules work automatically on import).
6. **Carrier-dispatched `omega()` / `ring()` / `linarith()` on `Nat`, `Int`, and `Rat`** — *Landed (`IT` @ `4e77ab13b`).* Wires `IP`'s `le_unique()` / `int_omega` / `cutsat()` / `rat_ring` by goal carrier type.
7. **Unified `heather-k1` daily-driver CLI (`check` / `fmt` / `build` / `replay` / `gc`)** — *Landed (`IV` @ `8135096cf`).* Flexible flags, `check --cache/--deny-axioms/--json`/dirs, `gc [--dry-run]`, `fmt` dirs, multi-`--export` / `--opt` / `--target` `build`, `replay --json`.
