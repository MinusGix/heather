# Accumulative Proofs via Scope-Tagged Goal Merging

Status: **design proposal 2026-12-06** (Minus's direction, grounded in `crates/elab/src/goals.rs` and `crates/elab/src/defaults.rs`).
Companion to [`docs/library/data-structures-api-design.md`](../library/data-structures-api-design.md) and [`docs/language/when-design.md`](../language/when-design.md).

---

## 1. The Problem: Repeated Bounded Operations in One Scope

With bounded data structures and checked indexing, a straight-line scope frequently emits a chain of related preconditions:

```heather
// Bounded pushes (each `push` produces a new state xs', xs'' with len + 1):
xs.push(a);    // sidegoal g1: xs.len() < xs.cap()
xs.push(b);    // sidegoal g2: xs'.len() < xs'.cap()      ≡ xs.len() + 1 < xs.cap()
xs.push(c);    // sidegoal g3: xs''.len() < xs''.cap()    ≡ xs.len() + 2 < xs.cap()

// Or multiple reads on the same slice/array:
let x = xs[i];       // sidegoal g1: i < xs.len()
let y = xs[i + 1];   // sidegoal g2: i + 1 < xs.len()
let z = xs[i + 2];   // sidegoal g3: i + 2 < xs.len()
```

Two things go wrong if each site is checked or tested in isolation:
1. **Proof noise:** An under-specified function fails at `g1` alone, or emits three redundant obligations (`len < cap`, `len + 1 < cap`, `len + 2 < cap`) instead of one (`len + 2 < cap`).
2. **Broken atomicity & extra branches in imperative `owned fn`:** Step-by-step `?` propagation (`xs.push(a)?; xs.push(b)?; xs.push(c)?`) emits three comparisons *and* leaves `xs` partially mutated if the third push fails.

Rather than introducing a dedicated surface keyword (`when { ... }`), Minus's key insight is that **this is fundamentally about *goals* and *scopes***: collect sidegoals per scope, recognize related ones ("the same sort of thing"), and merge them automatically.

---

## 2. Where Heather Already Stands Today

Two pieces of the elaborator are directly relevant:
- **`GoalArena` ([`crates/elab/src/goals.rs`](../../crates/elab/src/goals.rs)):** Already manages declaration-local named goals (`?name`), each carrying its full local context `cx`, expected type `ty`, `level`, `span`, `origin`, and `GoalState` (`Open`, `Solved`, `Proved`, `Transparent`). Open holes can be discharged later in the declaration by `on ?name => ...` clauses or goal oracles, and substituted/lifted at the gate.
- **`Defaults::elab_param_default` ([`crates/elab/src/defaults.rs`](../../crates/elab/src/defaults.rs)):** Currently evaluates a parameter's default (`:= known`, `:= bv_omega`) *eagerly* at the call site. If the default fails, elaboration fails immediately rather than deferring the obligation as an open `Goal` in `GoalArena`.
  *(Note: Heather's `delayed-theorems-design.md` is about lazy declaration-level theorem materialization, and `pool.rs` is about parallel kernel gate checking—neither delays intra-declaration sidegoals yet. `app_unify.rs` defers arguments only within one call for implicit unification.)*

So **promoting unresolved context-search defaults into scope-tagged sidegoals in `GoalArena`** is the exact missing hinge.

---

## 3. Core Architecture: Scope-Tagged Sidegoals + Goal Merger

### 3.1 Scope Tree

During elaboration of a declaration body, maintain a lightweight **scope stack** (`ScopeId` with parent pointer and entry local-context depth `entry_depth`):
- The function/theorem body is the root scope `S0`.
- Each `if` branch, `match` arm, loop body, or nested lambda opens a child scope `Si` (`parent = enclosing`).
- Straight-line statements (`let x = ...; xs.push(a); xs.push(b);`) stay in the **same** scope, even when mutation/re-binding creates new SSA values (`xs'`, `xs''`).

### 3.2 Unified Always-Deferred Sidegoals (One Path, No Separate States)

Rather than maintaining two separate paths (an eager default check plus a fallback deferral path), omitted context-search parameters (`room: ∥xs.len() < xs.cap()∥ := known`, `inside: ∥i < xs.len()∥ := bv_omega`) are **always deferred** as named sidegoals in `GoalArena`:

1. **At the call site:** Allocate a named sidegoal `?g_k` in `GoalArena`, storing:
   - its `scope_id`, `cx`, `ty`, `level`,
   - its **default tactic** (`known`, `bv_omega`, etc.) to run in that named sidegoal position, and
   - a **linkback** `(call_span, callee, param_name)` so diagnostics stay crisp and point straight back to the call site if the goal remains unsolved.
2. **At scope close:**
   - If the scope accumulated 2+ sidegoals (or 1+ in a `When`-returning scope), run the **Goal Merger** (§3.3) first to collapse dominated/related goals into a minimal frontier `G`.
   - Run each surviving frontier goal's default tactic in its named sidegoal position (in proof-taking scopes) or hoist the frontier guard (in `When`-returning scopes).
   - For a scope with 0–1 goals, the merger is an O(1) no-op—so the single-goal case pays zero merging overhead while sharing the exact same `GoalArena` machinery.
   - Any goal still unsolved after its default tactic can be discharged by a user `on ?name => ...` clause, or reported using its linkback (listing the merged origin calls when several calls collapsed into one bound).

### 3.3 The Goal Merger Pass

At the close of each scope `S` (innermost scopes first, before exiting `S`), if `S` accumulated 2+ open sidegoals (or 1+ in a `When`-returning scope), run the **Goal Merger** (implemented as a `Tac` / elaborator pass, extensible via registered step rules):

**Phase 1 — Pull Back to Scope-Entry Expressions:**
For each sidegoal `g_k` in `S`, rewrite expressions mentioning mid-scope bindings (`xs'`, `xs''`) back toward variables live at `S.entry_depth`, using:
- Local `let` / alias definitions already in `g_k.cx`, and
- Registered monotone/preservation equations (`register def ... : StepRule`), e.g.:
  - `len(push(xs, _)) = len(xs) + 1`, `cap(push(xs, _)) = cap(xs)`
  - `len(put(xs, _, _)) = len(xs)`, `cap(put(xs, _, _)) = cap(xs)`
  - `len(set_fresh(m, _, _)) = len(m) + 1`, `cap(set(m, _, _)) = cap(m)`

Each rewrite produces a proof certificate `eq_k : P_k' → P_k` (so nothing is ever trusted).
- **Data-dependency boundary:** If `P_k` still mentions a runtime value bound *inside* `S` that cannot be eliminated back to `S.entry_depth` (e.g. `let j = xs[i]; xs[j]` where `j` is data-dependent), `g_k` is **pinned** at its birth point and does not participate in entry-hoisting.

**Phase 2 — Cluster ("The Same Sort Of Thing"):**
Bucket pull-backable sidegoals in `S` by root-atom signature (fast structural hash, O(k)):
- Arithmetic/bound goals sharing linear atoms (e.g. `(xs.len(), xs.cap())` or `(i, xs.len())`),
- Collection-membership / disjointness goals sharing the same container root.

Only goals in the same bucket are compared, avoiding quadratic blowup across unrelated goals.

**Phase 3 — Dominance Reduction (No Expensive Abduction Needed!):**
Within each arithmetic bucket `[P_1', ..., P_m']`:
- Check pairwise implication using `omega` / `bv_omega`: if `P_b' ⊢ P_a'`, then `P_b'` **subsumes** `P_a'` (and `omega` immediately gives the proof term `sub_ab : P_b' → P_a'`).
- Example 1 (`push(a); push(b); push(c)`):
  - `P_1' = xs.len() < xs.cap()`
  - `P_2' = xs.len() + 1 < xs.cap()` (subsumes `P_1'`)
  - `P_3' = xs.len() + 2 < xs.cap()` (subsumes `P_1'` and `P_2'`)
  - **Survivor:** single goal `G = xs.len() + 2 < xs.cap()`!
- Example 2 (`xs[i]; xs[i+1]; xs[i+2]`):
  - **Survivor:** single goal `G = i + 2 < xs.len()`!
- Example 3 (`xs[i]` and `xs[j]` for unrelated `i, j`):
  - Neither dominates the other; surviving frontier is `[i < xs.len(), j < xs.len()]`, merged as `i < xs.len() ∧ j < xs.len()` (or kept as two clean frontier goals, with any redundant `i < xs.len()` / `j < xs.len()` duplicates already collapsed!).

Complexity: for `m` goals in one bucket (typically `m ≤ 8`), at most `O(m²)` tiny `omega` checks—microseconds, and **zero cost** when the fast path already discharged goals.

### 3.4 Two Modes for Discharging the Merged Frontier `G`

Once scope `S` has its reduced frontier `G`:

| Context of scope `S` | What happens to `G` | Result for the user |
|---|---|---|
| **Proof-taking context** (ordinary `fn`, `owned fn`, `theorem`) | 1. Re-try `known`/`omega` on `G` (succeeds if the caller/enclosing `if` implies `G`, and `sub_*` + `eq_*` automatically solve all original sidegoals!).<br>2. If still open, replace the `k` original open goals in `GoalArena` with **one merged open goal `?bounds : G`** (pre-wiring each original `?g_i` to derive from `?bounds`). | User sees **one** clean missing precondition (`xs.len() + 2 < xs.cap()`) instead of three, and can satisfy all three with a single precondition parameter or a single `on ?bounds => ...` clause! |
| **`When`-returning context** (expected type `When<R, Q>` at scope `S`, and `Decide<G>` holds) | Hoist a **single runtime test** at the entry of `S`:<br>`if h: G { Present(body[g_i := derive(h)], h_Q) } else { Absent(contra) }`<br>(where `Q` is either stated and proved equivalent to `G`, or inferred once inferred-`When` lands). | **Zero rollback bugs** (buffer untouched if `G` fails!), **one branch** instead of `k`, and **no new keyword**! |

### 3.5 Scope Boundaries (`if`, `match`, Loops)

- **Inside an `if c { A } else { B }`:** `A` and `B` are separate child scopes. Sidegoals inside `A` merge only within `A` (with `c = True` in scope!), and sidegoals inside `B` merge only within `B` (with `c = False` in scope!). A push inside `if flag { xs.push(a) }` does *not* pollute the outer scope's unconditional requirement unless the user explicitly hoists it.
- **Nested scopes:** If a child scope `A` leaves a merged goal `G_A` that still fails locally, in proof-mode it bubbles to the declaration's `GoalArena` guarded by its branch condition (`c = True → G_A`) so `on` clauses or diagnostics show the exact branch context.
- **Loops (`while` / `for`):** A loop body is its own scope; merging within one iteration collapses multi-push/multi-index steps *per iteration* (`i + 4 <= len` for a 4-way unrolled loop body!), while cross-iteration bounds remain the loop invariant / `for` range condition.

---

## 4. Phased Implementation Plan

1. **Stage 0 (Immediate, no elaborator deferral yet):** Ensure `known` / `omega` + `owned fn` SSA steps expose `len`/`cap` equations across mutations (`len_push`, `cap_push`), so a single hand-written `if h: xs.len() + 3 <= xs.cap()` or function precondition already discharges chains of `push`/`at` silently.
2. **Stage 1 (Proof-side Goal Merger in `GoalArena`):**
   - Tag `GoalArena` entries with lexical `ScopeId`.
   - Allow unresolved context-search defaults in a declaration to defer to `GoalArena` instead of failing immediately (when in multi-goal reporting / `on`-clause mode, or always before reporting errors!).
   - Implement the pullback + dominance merger (`omega`-certified) so multiple missing bounds in one scope collapse into **one** merged goal (solvable by one `on` clause or reported as one clean missing precondition).
3. **Stage 2 (Runtime-hoisted `When` merging):**
   - In a `When`-expected scope, synthesize the entry-hoisted `if h: G { ... }` from the merged frontier of pull-backable sidegoals, keeping `?` for data-dependent sequential checks.
   - Measure compile-time impact with `scripts/perf ab`; guarantee zero overhead on scopes with 0–1 deferred goals.
