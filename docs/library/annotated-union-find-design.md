# Class analyses and speculative equality reasoning

> **Today** (December 2026) the first milestones have other names, and other proofs. A value
> per class is [`ClassValues`](../../lib/std/data/uf/class_values.hthr), pairs that must stay
> apart are [`Constraints`](../../lib/std/data/uf/constraints.hthr), and congruence closure is in
> [`uf/cc`](../../lib/std/data/uf/cc/closure.hthr), with undo in
> [`undo.hthr`](../../lib/std/data/uf/cc/undo.hthr). Those files say what is proved. The links
> to `lib/std/data/*.hthr` and `lib/_tests` below are to files of the tag
> `legacy-final-2026-12`.

## Goal

A Grind branch learns `a = b`, discovers that `f(a)` and `f(b)` have
incompatible constructors, produces a kernel-checked contradiction, and
returns to the previous branch. Terms, equality proofs, class facts and
pending work created in the failed branch all disappear. The sibling
branch can reuse the same numeric ids safely.

The first executable slice is the [EGraph test](../../lib/_tests/std/data/egraph_analysis_tests.hthr).
It uses the real graph, closure algorithm and explanation fold. Grind's
native solver now has a separate [proof forest client](../../lib/std/tactic/forest_cc.hthr).
Both clients share the forest and conflict certificate. Each has its own
format for recording the reasons behind a merge.

## Milestone 1 · Implemented

[AnnotatedUnionFind](../../lib/std/data/annotated_union_find.hthr) pairs a
[BacktrackUnionFind](../../lib/std/data/backtrack_union_find.hthr) with one
[TrailArray](../../lib/std/data/trail_array.hthr) of values. The forest owns
identity, rank, and reasons of type `J`. Clients supply a value type `V` and
a policy with signature `ClassMerge<V, out E>.combine : V → V → Result<V, E>`.
Use an instance for the default policy, a wrapper for distinct interpretations
of the same representation, or an explicit `policy := ...` for a local choice.
The base forest remains available on its own.

| Operation | Contract | Checked by |
| --- | --- | --- |
| `from_list`, `push(v)` | One value per singleton. Old reads survive growth. | `read_from_list`, `push_fresh`, `push_old` |
| `value(i)`, `seq_get` | Read the representative's slot given an erased bound. A losing root's stale slot is invisible through this API. | `root_lt`, `value_equiv` |
| `get(i)` | Return `Some(value)` for live ids and `None` for out-of-range ids. | `get_value`, `get_oob` |
| Duplicate assertion | Skip the policy and return the same state with `Ok(False)`. | `duplicate` |
| Rejected merge | Return the same state and `Err(c)`, including both original trails and all reasons. | `conflict` |
| Accepted merge | Return `Ok(True)`. Write the combined value once at the rank winner. With an open checkpoint this logs one value. Other classes keep their values. | `success`, `success_trail_len`, `link_joined`, `link_other`, `UfEffect.root_untouched` |
| Nested speculation | Every restorable frame has matched lengths. Undo includes new ids, proof trees and values. Inner commits remain reversible by an outer rollback. | `ClassAligned`, `rollback_checkpoint`, `rollback_push`, `rollback_union`, `rollback_commit` |

The arguments to `combine` follow assertion order. In the
[ordered members example](../../lib/_tests/std/data/annotated_union_find_tests.hthr),
merging 0 with 1, then 2 with 0, gives `[2, 0, 1]` at representative 1.
This permits directional analyses and non-idempotent summaries such as
cardinality. `try_union` enforces the policy. `link_value` is the lower-level
operation for installing an already computed result.

Use `get` when a caller supplies a numeric id without a bounds proof.
It follows the standardized `TrailArray.get` laws at the current root.
After rollback a discarded id reads as `None` until the next allocation
reuses that number. Clients retaining handles across branches still need
generations. Generic algorithms can read through `SeqRead`. Arbitrary
indexed writes would bypass the merge policy, so there is no `SeqPut`
instance.

### First client · EGraph

[The adapter](../../lib/std/data/egraph_analysis.hthr) seeds every node,
then folds the oldest-first `EGraph.edges` from
[`relabelled`](../../lib/std/data/egraph.hthr). It consumes both `Given`
and `Cong` edges. Full replay runs on demand. `replay_classes` also works
on a suffix given the matching prefix state and any new nodes. The
`rollback_suffix` regression exercises this path inside a checkpoint. Compare
partitions and witnesses across engines, since the graph relabels to the
left and the forest uses rank.

`check_tags` accepts a classifier for **one family of disjoint tags**.
Leave all other heads untagged. Distinct uninterpreted symbols may have the
same denotation. The payload keeps a source node, so a conflict can point
to an actual constructor even when the attempted link involves two
applications.

| Event in the regression | Result |
| --- | --- |
| Give `f(a) = C`, `f(b) = D`, `a = b` | Three accepted assertions, with witnesses for C and D in separate classes. |
| Call `close` | The graph derives a congruence edge between the two applications. |
| Replay that edge | Return the accepted prefix, rejected edge and witnesses with a proof of distinct tags. |
| Call `TagClash.explain` | The graph's `PathAlg` expands the congruence to `a = b` and includes both constructor assumptions. |

`TagClash.refutes` is an independent semantic check. Given equality in the
graph and correct observations of the two tags under a denotation, it
refutes `ClassesAgree` for that denotation. Replay does not yet prove
that every reported pair satisfies those premises. A trace alone grants
no logical authority.

### Graph client · Minimum spanning forest paths

[kruskal_paths](../../lib/std/algo/kruskal_paths.hthr) builds an optional
path index over the edges selected by [Kruskal](../../lib/std/algo/kruskal.hthr).
It uses the existing scan proof of endpoint validity, then replays only
selected edges in selection order. Each justification stores the original
weight. The proof forest already records both endpoints and direction.

* `kruskal_paths_connected` proves agreement with the algorithm's
  `UnionFind.connected_total` on every pair, including invalid ids.
* `kruskal_paths_chain` proves that every step uses a selected edge with
  its exact weight. `kruskal_paths_complete` supplies such a path for
  any reachable pair of valid vertices in a valid input graph.
* The [regression](../../lib/_tests/std/algo/kruskal_paths_tests.hthr)
  takes a cheaper parallel edge, traverses another edge backwards, then
  tentatively joins an isolated vertex and rolls back. The selected-edge
  guarantee applies to the initial index and the restored state. Additional
  speculative links do not recompute a minimum spanning forest.

Build the index once for repeated queries. The ordinary Kruskal algorithm
pays no proof-tree allocation cost. This client also exercises the paths
needed for offline dynamic connectivity.

## Milestone 2 · Explicit disequalities and conflict extraction implemented

[DiseqUnionFind](../../lib/std/data/diseq_union_find.hthr) uses equality
reasons of type `J` and disequality reasons of type `D`. Neither needs a
comparison operation. A client starts with `DiseqUnionFind::new<J, D>(n)`,
uses `push()` for branch-local terms, and threads each update's `state`
through the next assertion. Both `try_apart(a, b, reason)` and
`try_union(a, b, reason)` require in-bounds ids.

| Operation | Success | Conflict |
| --- | --- | --- |
| `try_apart` | Prepend the assertion to both incident class rows using `set_value`. | Return the new disequality and the existing path. For `x ≠ x` the path is empty. |
| `try_union` | Join rows at the rank winner. A redundant equality leaves the state unchanged. | Return a stored disequality and two existing subpaths joined by the proposed edge. |

For example, watch `0 ≠ 3`, accept `0 = 1` and `3 = 2`, then propose
`2 = 1`. The conflict path runs `0 → 1 → 2 → 3`. It uses the proposed
equality backwards and reverses the final stored equality too. The
[tests](../../lib/_tests/std/data/diseq_union_find_tests.hthr) check the
exact labels and directions, unchanged state on rejection, nested commit,
rollback, and reuse of an id after its watch disappears. The symbolic
`learn_apart` example derives `den(a) ≠ den(b)` from a rejected equality
under any interpretation satisfying the previous assertions.

### What the kernel checks

* `DiseqTracks` ties the state to the client's active equality and
  disequality predicates. It requires that all accepted equalities hold,
  all stored proof edges have an allowed reason, all indexed constraints
  are active, and each active disequality is separated and indexed at
  both ends. The predicates are proof parameters.
* `new_tracks`, `try_apart_spec`, `try_union_spec`, `push_tracks`,
  `checkpoint_tracks` and `commit_tracks` establish or preserve this
  interpretation. Use `DiseqUpdate.accepted` to continue a successful
  branch or `DiseqUpdate.rejected` to obtain exact state equality and
  `UfConflict.Valid`. The latter checks the cited disequality and the
  entire oriented equality chain against the old facts plus the proposal.
  `UfConflict.refutes` rules out any denotation satisfying these facts.
* `rollback_apart`, `rollback_union` and `rollback_push` cancel the
  corresponding edits under rollback. Compose these with
  `rollback_checkpoint` and `rollback_commit` to recover the saved
  state including both rows, proof trees and allocation history.

The index is a list per class. A proposed merge checks the first class's
row in both directions and stops at the first clash. A successful link
copies the left list spine and writes one combined row. Reasserting a
disequality adds another labeled watch. No minimality claim is made for
the chosen conflict. These costs exclude list-backed array access and
representative lookup.

### EGraph integration

[The adapter](../../lib/std/data/egraph_diseq.hthr) replays `g.edges`
against a state seeded with arbitrary disequalities. Use
`g.check_diseqs(u)` for a whole log or `replay_diseqs(suffix, u)` with a
matching prefix state. `Err(edge)` signals an out-of-bounds log entry.
`Ok(out)` contains either the completed state or the state just before
the rejected edge and its conflict. A caller that wants the whole batch
undone can checkpoint before replay and roll back the returned state.

`replay_diseqs_spec` proves that success tracks the accumulated facts
and a returned certificate uses only the initial assumptions and log.
`EGraph.diseq_refutes` shows that a denotation satisfying the initial
constraints cannot satisfy every logged edge if replay reports a conflict.
The caller still justifies each `Cong` from child equalities. The
[regression](../../lib/_tests/std/data/egraph_analysis_tests.hthr)
watches `C ≠ D` in the graph above and checks the congruence step and
both original givens.

### Remaining work for milestone 2

1. Prove that folding well-formed merge logs preserves the partition of
   `EGraph` and that every stored witness belongs to its class and comes
   from the seed. Use these facts to discharge the graph and origin
   premises of `refutes`. Test reversed edges and different rank winners.
2. Define optional laws over **observations** of values. For example, two
   equal tags with different witness nodes convey the same tag. Prove
   commutativity and associativity including agreement on failure for
   order-independent analyses. Prove invariance under changes of merge
   order for those clients. Keep ordered policies usable.

## Milestone 3 · Opt-in Grind proof replay

Use `import forest_cc for tactics;` and `by forest_cc()` for equality
and disequality goals over local facts. For example, the
[incompatible constructor test](../../lib/_tests/std/tactic/forest_cc_tests.hthr)
proves `¬(a = b)` from `f(a) = None` and `f(b) = Some(x)`. Opening the
goal adds a temporary equality to Grind's native CC input, as in
[`try_cc_contra_neq`](../../lib/std/tactic/hgrind_ematch.hthr).
The resulting congruence forces two distinct constructors together.

The [adapter](../../lib/std/tactic/forest_cc.hthr) checks complete six-word
records, bounds and orientation. The solver can emit a parent before its
premises. A pass links givens, applications whose children are connected,
and matching constructor fields whose parents are connected. It defers
unresolved edges and rejects cycles, redundant links and stalled passes.
Each link joins distinct components, preserving the unique paths already
used to justify earlier links. A local disequality clash retains the
original hypothesis and its path in `UfConflict`. Oriented steps go through
[Grind's replay_path](../../lib/std/tactic/hgrind_core.hthr), which
recursively requests child explanations from the forest.

[The soundness proof](../../lib/std/tactic/forest_cc_sound.hthr) assumes
a denotation respecting the input equalities, application congruence and
constructor projection. `forest_index_sound` proves that each stored link
preserves that denotation. `forest_explain_sound` and
`forest_conflict_refutes` lift the result to a query and a contradiction.
These theorems cover the index. The kernel separately checks the proof
terms built by the tactic. [Index tests](../../lib/_tests/std/tactic/forest_index_tests.hthr)
compare a path with `find_path`, reject circular congruence and injection,
and roll back a conflicting branch before checking a satisfiable sibling.

The public `grind` tactic is unchanged. The adapter builds a fresh index
per native answer and may scan a chain of deferred edges quadratically.
Before enabling it by default, compare replay costs on larger Grind
workloads and test sharing the index across repeated queries. The
constructor search in [`hg_find_missing_bridge`](../../lib/std/tactic/hgrind_split.hthr)
is another client for typed witnesses.

## Milestone 4 · Incremental binary congruence closure

[IncrementalCC<J>](../../lib/std/data/incremental_cc.hthr) starts with
`new(n)` for `n` distinct atoms. Add terms with `push_atom()` and
`push_app(fn_id, arg)`. Both return the updated state and the new id.
An application always gets a fresh id, even when an equivalent term exists.
Call `union(a, b, reason)` to add a fact, then `close(derive)` before
querying `forest.connected` or `forest.explain` for all consequences.
The callback `derive : CCCong → J` receives the two applications and
both pairs of children, so clients choose how much evidence to store.

* Two nested `NatMap`s index a witness by the roots of the function and
  argument. A hit triggers a check of both child equalities. Old keys
  containing a losing root stay unreachable until rollback.
* Each root records the applications that use its class. A union moves
  only the losing row and queues those parents. If both operands use the
  same root at registration, one entry suffices. After a merge there can
  be two entries for the same application, one per child.
* `round(derive)` processes the current batch. A newly merged application
  can queue its own parents for the next round. A checkpoint saves the
  persistent roots of the application, parent and signature maps and the
  work list alongside the proof forest's undo trail. An inner commit keeps
  changes reversible by its outer checkpoint. Discard ids allocated in a
  rolled-back branch.

The [proofs](../../lib/std/data/incremental_cc_sound.hthr) establish that
`close_effect` preserves every interpretation respecting the existing
forest edges and application congruence. `close_connected_sound` turns a
positive query into equality in that original model. `close_drains` shows that
closure always empties the queue. Every round that generates work merges
at least two classes. `rollback_union_close` and `rollback_app_close`
restore the entire original state, including unfinished work. The
[tests](../../lib/_tests/std/data/incremental_cc_tests.hthr) compare all
node pairs with `EGraph.close` across a merge, rollback and a cyclic
sibling, and exercise id reuse and both rank outcomes.

### Completeness

For live ids in a state built through the public operations,
[`close_reflects`](../../lib/std/data/incremental_cc_complete.hthr)
decides whether the equations and binary applications imply an equality.
`explain_complete` gives an oriented proof path for every implied equality.
On a miss, `close_countermodel` gives a model separating the queried ids.

The [index invariant](../../lib/std/data/incremental_cc_index.hthr)
accounts for each application in one of three places. It is in the
unvisited suffix of the current batch, queued for the next round, or
connected to the witness stored under its current child roots. A link
moves the losing root's use list and queues every application whose key
changes. Existing slot witnesses stay equivalent to their original keys.
Even an old slot therefore justifies a merge whenever a lookup by current
roots reaches it. `CCValid` tracks this invariant at each checkpoint.
Start with `new_valid` and use the corresponding `*_valid` theorem after
each edit, round, commit or rollback.

Once the queue drains, each registered application has a witness. Map
each id to its final root with `class_of`. Interpret application on two
roots with `apply_class`, which returns the witness's class and defaults
to zero on absent pairs. `close_model` proves that these representatives
satisfy the original forest equations and application congruence. This
one natural-number model suffices for completeness and works for cyclic
classes such as `a = f(a)`. Soundness holds for any interpretation type.

### Grind integration

Use `import incremental_grind for tactics;` for the
[opt-in tactic](../../lib/std/tactic/incremental_grind.hthr).

```heather
theorem speculate(f, g: Nat → Nat, a, b: Nat, h: f = g, ne: ¬(f(a) = g(b))):
    ¬(b = a) { by incremental_cc() }
```

The tactic builds and closes Grind's term graph once. It checkpoints that
base to assume `b = a`, propagates the affected applications and uses
`UfConflict` to replay the contradiction. The new hypothesis goes last so
the original proof indices still refer to the same givens. The tactic
shares the snapshot reader and proof constructors with `forest_cc`.
It handles uninterpreted application and explicit disequalities, with a
linear scan of the disequalities on a conflict query. Use `forest_cc`
for native constructor injection and disjointness. Both tactics leave
the default `grind` path unchanged.

The [backend completeness proof](../../lib/std/tactic/incremental_grind_complete.hthr)
works directly with the equations, applications and disequalities in
`CCGraph`. It assumes successful graph loading and in-range query and
disequality endpoints. If the conflict scan misses, `IncClosed::sat`
constructs one model satisfying every local constraint. Hence an implied
equality yields a path or a conflict. For a disequality goal, a successfully
loaded temporary equality must lead to a conflict whenever the original
graph implies the disequality. The
[regressions](../../lib/_tests/std/tactic/incremental_grind_complete_tests.hthr)
exercise both queries and rollback. These results cover graph evidence
discovery. Snapshot construction and conversion of evidence to Heather
proof terms remain separate, with the kernel checking each returned term.

## Milestone 5 · Shared proof DAGs and minimal assumptions

Use `import dag_grind for tactics;` to opt into
[`dag_cc()`](../../lib/std/tactic/dag_grind.hthr). It shares the incremental
solver's snapshot, conflict scan and temporary equality handling.

```heather
theorem diamond(f, g: Nat → Nat, p: Nat → Nat → Nat, a, b: Nat, h: a = b,
    shortcut: g(f(a)) = g(f(b))): p(f(a), g(f(a))) = p(f(b), g(f(b))) { by dag_cc() }
```

Here the forest can use both givens. Deleting the shortcut leaves a
derivation from `h` alone. Replay binds the proof of `f(a) = f(b)` once
and uses it under both `p` and `g`.

The [certificate API](../../lib/std/tactic/cc_dag.hthr) separates three operations.

* `g.proof_dag(f, a, b)` follows incremental forest explanations. A line
  proves a pair of graph ids by a given, binary congruence or transitivity.
  Reflexivity is implicit. Either orientation can reference an earlier line.
* `d.check(g, a, b)` validates the lines in order with an initially empty
  table. `d.support()` lists original equality indices. Both the ids and
  the indices belong to the snapshot that produced the certificate.
* `d.minimize(g, a, b)` tests deletion of each listed input using the same
  immutable term index. Successful deletions rebuild the proof, restore
  the original indices and restart with strictly fewer premises.
  Invalid certificates and failed trials return `None`.
  `g.minimal_dag(f, a, b)` combines extraction and minimization.

The [proofs](../../lib/std/tactic/cc_dag_sound.hthr) establish sufficiency
for every accepted certificate in the binary application model. For every
successful minimization, deleting any retained equality admits a quotient
model separating the endpoints. For a selected disequality,
`dag_conflict_minimal` shows that the core is inconsistent and dropping
any member, including the disequality itself, restores satisfiability.
This is inclusion minimality within the selected explanation. Other forest
paths or other clashes may have smaller cores. The guarantee concerns graph
inputs, which may themselves have proofs using local hypotheses.

Minimization can take quadratically many closure trials in the initial
support size. It stays opt-in. The [certificate tests](../../lib/_tests/std/tactic/cc_dag_tests.hthr)
check sharing, deletion, index restoration and malformed inputs. The
[tactic tests](../../lib/_tests/std/tactic/dag_grind_tests.hthr) replay
nested sharing, symmetry and speculative conflicts through the kernel.

## Milestone 6 · Speculative rewriting

[`EGraph::try_rewrite`](../../lib/std/data/egraph_rewrite.hthr) tries one
justified equality on a closed graph. The caller picks a root to optimize,
an operator weight, a list of labeled disequalities and a rebuild budget.
The root may be an ancestor of the rewritten node.

```heather
fn trial(g: EGraph<Nat, Nat>, guards: List<UfEdge<Nat>>) → ETrial<Nat, Nat, Nat> {
    let rule = ERewrite(0, Reuse(1), 42);
    g.try_rewrite(Nat::same, rule, guards, λ op => if op.same(0) { 5 } else { 1 }, 4, 5)
}
```

For example, take nodes `a, b, f(a), f(b), p(f(a), f(a))` in that order.
The [regression](../../lib/_tests/std/data/egraph_rewrite_tests.hthr)
gives `a` weight 5 and every other operator weight 1. Rewriting `a` to
`b` reduces the extracted tree cost at node 4 from 13 to 5. Watching
`f(b) ≠ f(a)` instead blocks the same rewrite after congruence propagation.

* Use `m.replace_by(variable, reason)` on an `EMatched` to reuse a bound
  variable, or use `MakeNode(op, kids)` to intern one right-hand node
  with existing child ids. The rule author supplies the justification.
* Inspect `trial.decision`. Only `Improved` commits through `trial.finish()`.
  A tie, a conflict, invalid ids, an inconsistent or dirty base, an
  unfinished rebuild or a missing extraction returns the original graph.
  `trial.base` also lets a caller discard a successful trial. These
  persistent snapshots include node allocation and the entire proof log.
* The [extractor](../../lib/std/data/egraph_extract.hthr) stores finite
  operator trees per class. Each round reads the previous round's children.
  It scans all nodes once per round for as many rounds as there are nodes,
  counts repeated children separately and keeps earlier terms on ties.
  The proof establishes the reported cost and denotation of any returned
  tree. Milestone 8 establishes global optimality over finite trees.
* `try_rewrite_spec` checks that a commit is closed, respects every guard
  and strictly lowers the extracted cost. A blocked guard was clear in
  the base and equal in the rebuilt graph. `try_rewrite_agrees` preserves
  the interpretation given a sound operator comparison, a valid equation
  and an interpretation for any newly allocated node.

For a blocked trial, import [`egraph_conflict`](../../lib/std/tactic/egraph_conflict.hthr)
and call `trial.minimal_conflict(eq)` with the same operator equality.
The diagnostic encodes each operator and arity as a head atom, applies
arguments in order, and re-derives congruences from the logged `Given`
edges. It returns a shared DAG, the violated guard and the original
labeled edges via `core.assumptions()`. `None` means no certificate was
produced and never changes the decision. Minimality is proved for the
emitted binary application snapshot. The translation itself is covered
by [tests](../../lib/_tests/std/tactic/egraph_conflict_tests.hthr).
The optional adapter keeps the tactic dependencies out of the data modules.

## Milestone 7 · Competing rewrites and incremental extraction

Import [`egraph_search`](../../lib/std/data/egraph_search.hthr) and call
`g.search(eq, rules, guards, weight, root, fuel)` to compare one-step
alternatives. Each candidate starts at `g` with the same fuel budget.
For pattern rules, `g.search_matches` enumerates matches once and lets an
instantiator skip a match or produce a candidate. For example, this
compares all matches of `f(x) → x` with operator 3 representing `f`.

```heather
fn simplify(g: EGraph<Nat, Nat>, guards: List<UfEdge<Nat>>, root: Nat) → EGraph<Nat, Nat> {
    let p = Pattern<Nat>([PVar(0), POp(3, [0])], 1, 1);
    let test = λ (q: Nat) (op: Nat) (s: Subst) => if q.same(op) { Some(s) } else { None };
    let result: ESearch<Nat, Nat, Nat> = g.search_matches(Nat::same, test, p,
        λ m => m.replace_by(0, m.root), guards, λ _ => 1, root, 8);
    result.finish()
}
```

`result.winner()` returns the rule, its rebuilt graph and both finite
terms. Only closed, guard-preserving improvements compete. The first
lowest-cost offer wins. `finish()` returns the winning graph or the
unchanged base. All decisions stay available in input order, so callers
can use `result.trial(i)` to request a minimal conflict for a blocked
sibling after selecting the winner. This retains the successful and
blocked snapshots for as long as the search result is live.

The [incremental extractor](../../lib/std/data/egraph_incremental_extract.hthr)
builds the base table once per search. For each branch it reads the new
merge-log suffix, transfers old choices to the final representatives and
queues fresh nodes and parents of merged classes. Even when a surviving
class keeps its cost, the other class's parents may benefit. Subsequent
waves revisit parents only on a strict decrease or a newly available
term. A node appears at most once per wave. If work remains at the wave
limit, the full extractor supplies the price.

In the [seven-node example](../../lib/_tests/std/data/egraph_search_tests.hthr)
two safe rewrites reduce the root from 22 to 12 and 6 respectively. The
first branch visits four nodes during incremental extraction. Full
extraction visits 49. These counts exclude the shared base table, graph
rebuilding, guard scans and queue maintenance.

`search_complete` proves that every improving preview yields a winner at
least as cheap. `search_winner` ties that winner to a submitted rule and
the corresponding closed, safe rebuild. `winner_sound` proves that the
committed graph and both extracted terms preserve meaning given a valid
winning rewrite. Only the winning allocation needs a denotation.

## Milestone 8 · Optimal extraction and repeated searches

The [finite-tree specification](../../lib/std/data/egraph_optimal.hthr)
uses actual nodes in each class, in child order. With natural-number
weights, revisiting a node on a path can only add cost. The proof of
`extract_optimal` uses this fact to bound the number of rounds by the
node count even for arbitrarily tall derivations through zero-cost cycles.
On a graph with idempotent `find`,
[`extract_minimum`](../../lib/std/data/egraph_extract_witness.hthr)
proves that a returned tree belongs to the class and costs no more than
any finite alternative. A missing result rules out every finite tree
(`no_tree`).

The [worklist proof](../../lib/std/data/egraph_extract_wave.hthr)
tracks a local inequality for every node outside the queue. If all its
children have prices, its class already has a choice at least as cheap
as building that node. A cheaper or newly available choice can invalidate
this inequality only at parents. Once the queue empties, induction on
trees gives optimality.
The bounded fallback also produces an exact table.

[`update_equivalent`](../../lib/std/data/egraph_extract_equiv.hthr)
proves equality of optional costs at every query, including missing
results. It takes an exact starting table and an `EExtractionStep` proof.
Both graphs must have idempotent representatives. Old nodes persist,
and classes only merge. Successful node reads must be in bounds and the
final parent index must cover every use. The endpoints of each new log
edge must belong to the same final class. Every class whose representative
moved must occur in the new edges. The
[worked proof](../../lib/_tests/std/data/egraph_optimal_tests.hthr)
discharges these obligations for a rewrite that lowers a parent's price.

Use [`ESession`](../../lib/std/data/egraph_session.hthr) to reuse prices
across searches with the same weights.

```heather
let s = g.start_search(weight);
let first = s.search(eq, rules, guards, root, fuel);
let next = first.finish();
let second = next.search(eq, more, other_guards, other_root, fuel);
second.finish().extract(other_root)
```

Each sibling starts with the same table. The round keeps the winning
delta alongside its decision. `finish()` commits that graph and table
together or returns the original session if nobody won. Use `report()`
for the usual per-trial diagnostics and `search_matches` for e-matching.
Start a new session to change weights.

The [session proofs](../../lib/std/data/egraph_session_sound.hthr)
establish exactness at initialization and preserve it across a round
given `EExtractionStep` for the winner alone. `winner_minimum` proves that the
selected rewrite strictly lowers the minimum. Equal-cost trees can differ.
The [successive search example](../../lib/_tests/std/data/egraph_session_tests.hthr)
retains `f(b)` through a rejected round and a winning allocation where
fresh extraction would select the equally cheap leaf `c`.

## Milestone 9 · Deriving extraction invariants from graph operations

Start with [`EGraph::empty_index`](../../lib/std/data/egraph_index.hthr)
and carry `EIndex` through `fresh_index`, `add_index`, `union_index` and
`close_index`. Direct construction requires existing child ids and live
union endpoints. For concrete child lists, `below_of_live(ids, size, refl)`
turns the executable bounds check into the required proof. A raw graph
with a dangling child can omit its parent entry, so the construction
premise matters.

The [merge proof](../../lib/std/data/egraph_index_merge.hthr) shows that
the representative array and parent rows move together. The
[history proof](../../lib/std/data/egraph_history.hthr) tracks an
additional fact about the snapshot. Each original class either occurs
in the new edges or still has its original representative and contains
no members from other original classes. This covers merges through
nonrepresentatives even when the same class participates several times.

[`rebuild_step`](../../lib/std/data/egraph_rebuild.hthr) derives
`EExtractionStep` from the base index and the rule's bounds. The result
holds for every fuel budget. A congruence merge requires two successful
node reads, so the proof needs no assumptions about the dirty queue or
signature buckets. The one-shot `trial_progress` and `search_progress`
proofs cover both commitment and rejection.

For [verified sessions](../../lib/std/data/egraph_session_verified.hthr),
`start_verified` pairs the graph index with an exact table.
`search_verified` and `search_matches_verified` preserve both across any
round. The winning preview supplies the bounds proof. Callers need no
per-candidate evidence, and the search performs no additional scans.
`verified_minimum` proves strict improvement of the global minimum for
the winner. The [four-round proof](../../lib/_tests/std/data/egraph_session_tests.hthr)
starts from an empty graph and proves agreement with full extraction
at every query after the final e-match.

These results concern graph structure and prices. Preserving the
interpretation of a rewrite still requires justification of the equation
and sound operator comparison.

## Milestone 10 · Learned conflicts and nonchronological backjumping

The [SAT client](../../lib/std/tactic/cc_sat.hthr) takes a fixed term
graph, a list of equality atoms and a CNF. In `CCProblem(nodes, atoms, cnf)`,
the nodes are Grind's atoms and binary applications, with children first.
Entry `i` of `atoms` is an `HGEq` naming two node ids. Its proof field
is unused. The [LRAT](../../lib/std/tactic/lrat.hthr) encoding uses
literal `2*i` for equality and `2*i + 1` for disequality. An atom becomes
a premise only when assigned. The indices stay fixed across branches.

Use `p.solve(fuel)` for a bounded run. A `CCCandidate` carries a checked
quotient model. A `CCUnsat` carries a replayable log ending in the empty
clause. `CCLimit` returns a snapshot of the CC stack and log. `CCError`
reports invalid input or failed search or evidence checks. Neither gives
a verdict. The watched search in milestone 11 is the default.

The reference solver, `p.solve_scan(fuel)`, also supports manual branching.
`p.start()` loads the term index and
`s.push_decision(l)` saves the current level before assigning a fresh
literal. Call `s.step()` until ready to branch again, following the state
returned by each propagation or jump.

* A positive assignment merges the endpoints in `IncrementalCC` and
  closes affected applications. A negative assignment watches a pair.
  On a clash, the minimized DAG supplies a [theory clause](../../lib/std/tactic/cc_clause.hthr).
  For example, a proof of `f(a) = f(c)` using `a = b` and `b = c` learns
  `f(a) = f(c) ∨ a ≠ b ∨ b ≠ c`. The clause can force any of its literals.
* The [backjump](../../lib/std/tactic/cc_backjump.hthr) selects the
  oldest saved level where the conflicting clause is unit. Restoring
  the persistent snapshot also restores assignments, watched pairs,
  signatures and the proof forest. The learned log survives. The solver
  asserts the unit at the restored level without another decision.
* If several literals disappear at one level, the conflict may have
  no unit snapshot. In that case the solver replays Boolean propagation
  from the decisions, tries dropping each decision and checks the
  resulting clause by reverse unit propagation (RUP). This also handles
  conflicts at level zero. The log is newest first. Each RUP hint names
  a clause in the database just before that addition.

[`step_jump` and `CCJump::resumed`](../../lib/std/tactic/cc_backjump_sound.hthr)
prove strict descent, retention of a checked log and agreement with
every input model extending the restored assignment.
[`solve_sound`](../../lib/std/tactic/cc_sat_sound.hthr) checks both
verdicts independently of the search heuristic. The
[regressions](../../lib/_tests/std/tactic/cc_sat_tests.hthr) include a
jump from level 4 to 2, propagation of both polarities, reuse on a
sibling and a refutation that needs both a congruence proof and RUP.

## Milestone 11 · Watched literals and first-UIP learning

[`CCProblem::solve`](../../lib/std/tactic/cc_sat.hthr) runs a
[shared CDCL engine](../../lib/std/tactic/cdcl.hthr). A theory supplies
assignment and conflict callbacks. The CC instance keeps one persistent
forest per decision level and emits proof DAGs on disequality clashes.
The [Boolean instance](../../lib/std/tactic/cdcl_bool.hthr) drives
[`by bv_cdcl()`](../tactics/bv-decide-design.md#the-heather-sat-backend),
including two [SwissTable control-byte proofs](../../lib/std/data/swiss_swar.hthr).

* Each clause with at least two distinct literals has [two watches](../../lib/std/tactic/cdcl_watch.hthr).
  Assigning a literal wakes only the bucket of its complement. If the
  other watch is not true, move the false watch to a nonfalse alternative
  or queue the remaining literal. Recheck queued literals before use.
  Empty clauses and units have their own initial notices. Repeated
  literals are removed with a RUP step citing the original clause.
* Trail entries record a stable reason id, with zero for decisions.
  [First-UIP analysis](../../lib/std/tactic/cdcl_uip.hthr) resolves
  backwards while several literals are at the conflict level, then
  discharges root reasons. Reversing the sequence of pivots gives
  forward RUP hints. For `x → y`, `y → a`, `y → b` and `¬(a ∧ b)`,
  the [two searches](../../lib/_tests/std/tactic/cc_sat_tests.hthr)
  learn `¬y` (first UIP) and `¬x` (decision deletion). The same cut
  occurs when `y` forces `a = b` and `b = c` under `f(a) ≠ f(c)`.
  Replay checks both the congruence DAG and the RUP step deriving `¬y`.
* Watch the asserting literal and a highest-level remaining literal.
  Restore that second level, or level zero for a unit, clear pending
  work and assert the literal. Buckets and clause ids survive the jump.
  Translate stable ids to the newest-first CC log only at the boundary.
* [Kernel proofs](../../lib/std/tactic/cdcl_sound.hthr) cover watch
  replacement and exhaustion, the unique conflict-level literal and
  exact jump target of an asserting result, and strict descent and
  forced assignment on successful jumps with nonzero reason ids.
  The [trace tests](../../lib/_tests/std/tactic/cdcl_tests.hthr) exercise
  skipped levels, watch traffic, reason order and replay.

Search is fuel-bounded. The verdict checks remain independent of search.
There is no global proof of watch completeness or nearest domination.
The default Grind tactic and the host SAT backend of `bv_decide` are
unchanged.

## Milestone 12 · Indexed disequalities and constructive replay

[`IncrementalCC`](../../lib/std/data/incremental_cc.hthr) now has an
optional disequality index. `watch_pair(a, b, id)` stores the id at both
current roots, once if they coincide, and queues an immediate check.
A strict link moves the losing row to the winner and queues the moved ids.
Application rounds drain their own queue independently. This matters when
`a = b` first merges `f(a)` with `f(b)` and only the following round merges
`g(f(a))` with `g(f(b))`. The queue is a list, so an id may appear more
than once. Check `apart().pending` before calling `drain_pairs()`.

[Coverage proofs](../../lib/std/data/incremental_cc_apart.hthr) reuse the
parent-index theorem for the pair rows. Every registered endpoint stays
indexed through unions and closure. A previously separated pair that
becomes equal must be queued. Checkpoints retain both rows and work.
The [SAT frame proofs](../../lib/std/tactic/cc_apart_sound.hthr) establish
coverage at startup and after either sign of assignment from a quiet
frame. `quiet_full` proves that a quiet indexed check implies a quiet
scan of all active disequalities. Multiple simultaneous clashes can give
different valid explanations. The reference solver still scans the full
list. The [nested rollback tests](../../lib/_tests/std/data/incremental_cc_tests.hthr)
and [SAT tests](../../lib/_tests/std/tactic/cc_sat_tests.hthr) inspect
the work lists, compare a conflict DAG and check restoration.

[`by cdcl_cc()`](../tactics/grind-design.md#18-disjunctions-of-equalities)
uses this solver on Grind snapshots and replays the learned theory DAGs
as constructive Heather proofs. The [XOR filter](../../lib/std/data/xor_filter.hthr)
uses it to transport a three-way slot choice through the key equality
during the proof of peeling correctness.

## Milestone 13 · Shared reconstruction across cases

[`cdcl_cc`](../../lib/std/tactic/cdcl_grind.hthr) now shares the
continuation of a case when every alternative can prove the first
leaf's equality. Otherwise it can still bind common subproofs outside
the branches. The solver, learned clauses and certificate checker stay
the same. See the [replay rules](../tactics/grind-design.md#18-disjunctions-of-equalities)
and [scope tests](../../lib/_tests/std/tactic/cdcl_replay_tests.hthr).

The [measurements](../../perf/bench/cdcl-replay.md) show where this
helps. The three slot choices in the filter lead to distinct proofs,
so the existing theorem stays at 159 expression nodes. A second,
equivalent choice of key would have duplicated all three proofs.
Sharing reduces that example from 391 to 205 nodes. In the extraction
table example, two lookups through merged representatives need only
one final congruence proof.

## Milestone 14 · Dependency-directed case selection

[`cg_schedule`](../../lib/std/tactic/cdcl_grind.hthr) prefers a split
that supplies the last missing premise of a goal or conflict. It next
considers intermediate lemmas and the number of affected rules. Each
branch carries its own remaining premises. Only derived pairs that
occur on both sides are candidates for sharing at that split.

The [preservation proofs](../../lib/std/tactic/cdcl_replay_sound.hthr)
use `CGReach`, derivability from a set of starting occurrences by a
bounded number of rounds of Horn inference. For every depth,
`cg_exclude_preserves` retains all derivations whose starting facts
avoid the excluded subtree, even if a lemma later derives an occurrence
in that subtree. `cg_supply_preserves` covers removing a supplied
occurrence from the missing premises when it is available as a fact.
`cg_leaf_branch` characterizes the shortcut that retains just one rule
waiting for the selected leaf. These results concern the rule updates.
The kernel still checks each emitted proof. No optimality of the
heuristic or global replay completeness is claimed.

The [case ordering measurements](../../perf/bench/cdcl-replay.md#dependency-directed-case-selection)
include two orders of a three-way dependency. Each now requires three
eliminations. The existing XOR filter proof still has one disjunction
and stays at 159 nodes.

## Milestone 15 · Index pending replay premises

[Replay](../../lib/std/tactic/cdcl_grind.hthr) numbers the theory rules
in certificate order. Each occurrence has a bucket of rules waiting on
it and a bucket of rules that could produce it. Supplying a proof retires
its producers and wakes its waiters. Children inherit a persistent copy
of the parent state. A retired row stays absent even if another bucket
still names it.

The [registration proof](../../lib/std/tactic/cdcl_replay_sound.hthr)
shows that every missing premise of a rule at any position in the log
indexes that rule when construction finishes. [Differential tests](../../lib/_tests/std/tactic/cdcl_index_tests.hthr)
compare subsequent updates, ordering, pruning and ready rules with
the list implementation. The [proof shape tests](../../lib/_tests/std/tactic/cdcl_replay_tests.hthr)
also check definitional equality of the two returned proofs.

The [measurements](../../perf/bench/cdcl-replay.md#pending-premise-index)
favor scanning small problems. Both paths share the input and the
initial support calculation. That accounts for most of the improvement
on the current examples.

## Milestone 16 · Ordered rule preservation through indexed updates

[The representation proof](../../lib/std/tactic/cdcl_index_sound.hthr)
relates an index to a list of certificate slots. It distinguishes an
out-of-bounds id from a retired rule. For each live rule the producer
bucket identifies its head and the waiting buckets identify exactly its
missing premises. Retired rules may leave stale ids. The [array
traversal theorem](../../lib/std/data/array_dense.hthr) connects pointwise
reads to the list that replay actually passes to DAG sharing.

Supplying a premise preserves this relation, even if a bucket visits
one row repeatedly. [Sibling exclusion](../../lib/std/tactic/cdcl_index_exclude.hthr)
queries the original snapshot for producers throughout a split. If a
rule deriving 3 requires 4, excluding 4 and 3 together can remove that
producer while retaining a rule waiting on 3. Excluding 3 again in the
new snapshot can then remove the waiter.

`cg_index_agrees` gives equality of the ordered live rule lists after
any sequence of supplies and exclusions, including repeated operations.
`cg_agenda_preserves` carries a height-bounded Horn derivation through
the production scheduler's updates when every supplied id is a seed
and each excluded tree avoids those seeds. The list equality itself
needs no assumptions about availability.

## Milestone 17 · Scheduler choices and tie-breaking

After any sequence of supplies and exclusions, the [choice
theorems](../../lib/std/tactic/cdcl_index_schedule.hthr) compare
forced indexing (`cg_index_choices`) and the production cutoff
(`cg_agenda_choices`) with the reference scan. They cover three
observations of the actual agenda.

* [Ready rules](../../lib/std/tactic/cdcl_index_choice.hthr) prefer
  closing certificates and then the smallest original id. The
  [activation invariant](../../lib/std/tactic/cdcl_index_ready.hthr)
  allows repeated ids, stale entries and out-of-order wakes.
* The [closing-leaf shortcut](../../lib/std/tactic/cdcl_index_finish.hthr)
  walks a bucket in descending id order. Its last eligible hit is the
  scan's first eligible rule. The resulting branch has the same ordered
  list of live certificates for any chosen tree and sibling.
* [Cached scores](../../lib/std/tactic/cdcl_index_scores.hthr) equal
  the sums over live slots. Removing a row subtracts its contribution
  from a total that contains it. [Waking a row](../../lib/std/tactic/cdcl_index_delta.hthr)
  accounts separately for lost hits and promotion of a last premise.
  The entire reordered queue agrees, including the order of tied cases.

The score theorem requires [ancestor paths](../../lib/std/tactic/cdcl_index_paths.hthr)
to contain the fork's boundary exactly once for its descendants and
never for other leaves. `cg_numbered_covered` derives this from a finite
check on the original trees and a subtree witness. The [nested example](../../lib/_tests/std/tactic/cdcl_index_tests.hthr)
uses two forks with the same snapshot node and proves agreement for
arbitrary rule lists and update sequences. An empty queue, a singleton
and a leading leaf require no score premise.

The proof exposed a repeated-premise bug. Supplying 2 to a rule waiting
on `[2, 2, 4]` promotes 4 once. Its second bucket visit used to promote
4 again. Replay now checks that the premise still belongs to the row
before updating the scores of a nonempty remainder.

## Milestone 18 · Full replay equivalence

[`cdcl_cc_same` and `cdcl_cc_index_same`](../../lib/std/tactic/cdcl_index_tactic.hthr)
compare the public tactic and the forced-index variant with the scan
for **every search budget**. Neither theorem requires an input invariant.
[`Tac::Same`](../../lib/std/tactic/tactic_same.hthr) compares the actual
request trees. A return has the identical expression, and each request
has the same payload and matching continuations for every possible
reply. This includes failures and their messages. The result concerns
observable requests and proofs. Internal compute time can still differ.

* The [reader](../../lib/std/tactic/cdcl_index_reader.hthr) allocates
  a half-open interval of exactly the atom count on every successful
  read. The [boundary proof](../../lib/std/tactic/cdcl_index_range.hthr)
  places the first id of a right child strictly inside the parent
  interval and outside the interior of either child. Snapshot node
  sharing does not affect this argument.
* The [queue invariant](../../lib/std/tactic/cdcl_index_queue.hthr)
  survives arbitrary filtering, rescheduling, removing a case and
  exposing either child. A leaf can occur only at the front. Every
  comparison therefore satisfies the path premise of milestone 17.
* The [agenda relation](../../lib/std/tactic/cdcl_index_sync.hthr)
  carries rule order, activation, waiting bucket order and scores
  through supplies, exclusions and closing shortcuts. The [intersection
  proof](../../lib/std/tactic/cdcl_index_sharing.hthr) covers the
  asymmetric shortcut when a singleton rule uses only givens. Even
  reflexive pairs known to an empty table contribute no shared lines.
* [Induction on replay fuel](../../lib/std/tactic/cdcl_index_replay.hthr)
  compares `cg_replay` itself. It includes theory firings, joined cases,
  [hoisting and both scoped continuations](../../lib/std/tactic/cdcl_replay_same.hthr).
  The specification helpers unfold to the production continuations.
  A change to those continuations must still pass the kernel comparison.

## Milestone 19 · Semantic soundness of reflected goals

[`cg_goal_sound`](../../lib/std/tactic/cdcl_tactic_sound.hthr) gives a
second guarantee independent of the scheduler. If `cg_goal` returns
any expression, the reflected conclusion holds under every assignment of
natural numbers to graph nodes and every binary application operation
respecting application nodes, input equalities, disequalities and the
supported local disjunctions.

The [snapshot evaluator](../../lib/std/tactic/cdcl_snapshot_sound.hthr)
reads equality and disjunction directly, without occurrence ids.
`cg_read_meaning` proves agreement with the atom list for every starting
offset. The [encoding proof](../../lib/std/tactic/cdcl_input_sound.hthr)
turns a putative countermodel into a valuation satisfying the generated
clauses. Extending the atom table preserves all earlier clauses.
[`CCProblem::solve_sound`](../../lib/std/tactic/cc_sat_sound.hthr)
rules out this valuation on a checked refutation. The other outcomes
issue a failure request, which has no possible reply. A disequality
goal opens its equality and derives a contradiction. An unreadable
goal can succeed only from inconsistent reflected premises.

[`cdcl_cc_sound`](../../lib/std/tactic/cdcl_host_sound.hthr) lifts this
result through `forest_snapshot` to the public tactic. `Tac::Under`
restricts replies by a predicate on each request and response. For each
model, `CGHost` requires that successful snapshot and reference lookups
identify the specified inputs, and that collected facts hold with no
local proof of false. The proof uses the actual graph builder. Its
interpretation must respect application nodes and the supported local
disjunctions. There is no requirement that the host accept a request.

The [tests](../../lib/_tests/std/tactic/cdcl_index_tests.hthr) instantiate
the model theorem to exclude a return on two distinct atoms at any fuel.
They also transfer public soundness to forced indexing through
`Tac::same_under`, compare the sets of returned proof terms and exercise
repeated nodes and truncated disjunctions.

## Milestone 20 · From a checked refutation to replay progress

[`cg_solve_progress`](../../lib/std/tactic/cdcl_solver_progress.hthr)
starts from the actual `CCUnsat(log)` result. It requires the initial
denied atoms to have blank proofs and the input equalities to have
proofs. It covers the production agenda and any builder satisfying
`CGBuilder`, including forced indexing.

The key invariant [`CGWin`](../../lib/std/tactic/cdcl_replay_progress.hthr)
says that no Boolean assignment can deny all conclusions, satisfy the
live Horn rules and choose a true leaf in every pending disjunction.
These assignments need no interpretation of the application graph.

1. The [log proof](../../lib/std/tactic/cdcl_log_progress.hthr) shows
   that an assignment satisfying the input and extracted Horn rules
   would satisfy every RUP addition, including the final empty clause.
   Known facts and a leaf of every omitted case can be set true
   without enabling another rule. The [input proof](../../lib/std/tactic/cdcl_input_progress.hthr)
   turns choices on the actual occurrence intervals back into true
   clauses, including both kinds of unit.
2. Supplying a positive atom pulls a hypothetical model back by setting
   that atom true. Exclusion clears only sibling atoms with no producer.
   [Disjointness](../../lib/std/tactic/cdcl_replay_cases.hthr) protects
   every surviving case. Moving the best case to the front preserves
   the rest, and a closing singleton needs only its chosen leaf.
3. With no cases and no ready rule, the all-false assignment would
   satisfy the invariant's forbidden conditions. A producer cycle
   without a starting fact is insufficient to refute this assignment.
4. [Two finite budgets](../../lib/std/tactic/cdcl_replay_budget.hthr)
   bound a path. Firing a rule retires every producer of its head.
   Installing a leaf or joining a case loses at least one occurrence.
   Descending into a fork loses at least the first leaf of the sibling.
   The [induction](../../lib/std/tactic/cdcl_replay_complete.hthr)
   covers both continuations and the join at each fork. For `n` atoms,
   `cg_begin` now uses `2n + 1` replay fuel, down from `3n + 1`.
   This bounds each path. The number of branches can still be exponential.

[`cg_run_complete`](../../lib/std/tactic/cdcl_solver_progress.hthr)
connects progress to an actual return of `cg_run` under allowed host
replies. This is a **conditional existence** theorem. In addition to the
solver result and initial atom conditions, it needs resolution of
`or_elim` and an initially valid proof environment satisfying
[`CGResources`](../../lib/std/tactic/cdcl_replay_build.hthr).
These local obligations cover the atom table length and target layout,
DAG proof construction, installing proofs, joining and opening both
scopes after hoisting. They mention no recursive replay calls or fuel.
For disjunctive goals, `cg_inject_success` constructs the injection
given successful constructor queries with two handles at each fork.
The theorem gives a successful path through the requests. Host refusal
can still prevent a particular execution from succeeding.

The [progress tests](../../lib/_tests/std/tactic/cdcl_progress_tests.hthr)
exercise a checked two-leaf refutation, a path requiring exactly three
steps, an unseeded producer cycle, injection into a nested disjunction
and a concrete reflexivity run with the proof-environment obligations
discharged.

## Milestone 21 · Constructing the replay environment

[`cg_resources`](../../lib/std/tactic/cdcl_replay_resources.hthr)
instantiates the local obligations of milestone 20. The new
`cg_run_reconstruct` theorem derives its initial invariant directly
from a successful solve. Solver startup checks the endpoints of every
atom. The incremental congruence index supplies both children of each
application. These bounds matter because the certificate checker treats
reflexivity as implicit while the emitter needs a term at that id.

1. [Proof tables](../../lib/std/tactic/cdcl_dag_replay.hthr).
   Each explicit pair in the Boolean checker table has live endpoints
   and a proof available in one orientation. Filtering consults the
   original shared table. Extending the live table preserves coverage,
   even when an entry is replaced. `cg_prove_checked` constructs a
   nonblank result through givens, transitivity, application and
   lambda-bound reuse, subject to the application and binder contracts.
2. [Pending premises](../../lib/std/tactic/cdcl_replay_premises.hthr).
   Every rule retains a checked DAG for its head. Each given it reads
   is either still pending or has a nonblank proof. Installing a proof
   preserves the endpoints checked by the DAG. Supply, exclusion and
   branch shortcuts preserve the invariant for both agendas.
   `cg_stock_fire` discharges the premise condition for a ready rule.
3. [Case trees](../../lib/std/tactic/cdcl_replay_shapes.hthr).
   Parsing identifies both child nodes of every fork and starts the
   new atoms blank. Scheduling preserves case proofs. A successful
   common join has the child nodes needed to emit its eliminators.
   [Hoisting](../../lib/std/tactic/cdcl_replay_host.hthr) can skip
   an unavailable proof or a refused binder. An accepted binder
   contributes a local reference to the shared table before the split.

[`cdcl_cc_reconstruct`](../../lib/std/tactic/cdcl_tactic_reconstruct.hthr)
lifts this to the public tactic. It handles a local proof of false
directly. Otherwise it derives the denied markers and target layout,
including the extra equality opened for a disequality goal. The
[regressions](../../lib/_tests/std/tactic/cdcl_reconstruct_tests.hthr)
include a concrete solver run, a missing premise, and a shared DAG
that exercises the binary congruence fallback and reverse reuse.

This is an existence theorem for a sequence of allowed replies. It
requires a successful snapshot, reference and fact collection. The
search path still requires proved input markers, a refutation,
`or_elim`, any required opening and constructor replies, and
`CGReplayHost`. That contract covers application emission, speculative
probes, binder creation and equation type handles. It quantifies over
arbitrary references and node pairs, a stronger condition than success
on just the requests of one run. A nonblank expression can still
contain holes, refer to an out-of-scope local or have the wrong type.

## Remaining proof obligations

1. **Reflection fidelity.** Relate `forest_snapshot`'s interning and
   local-fact collection to a well-typed host context, including its
   early exit on a proof of false. Discharge `CGHost` for the actual
   host and prove that the snapshot map faithfully represents the
   source terms, including the conditions that prevent a default id
   from conflating missing nodes. The kernel still checks the actual
   proof term against the source goal.
2. **Typed proof construction.** Derive the nonblank input markers from
   fact collection. Prove the application emitter contract for the
   ordinary binary fragment. Restrict the host assumptions to reachable,
   well-typed requests and track the types and scopes of local proofs
   through binders. Establish that the emitted terms type-check.
3. **Search completeness.** Establish a sufficient budget or a fair
   unbounded search theorem for the supported finite fragment. Soundness
   of a checked answer alone gives no guarantee of finding one.

## Specialization and cost

The current implementation is a pure, list-backed reference. One annotation
write describes the logical update. Wall time also includes indexed list
reads and copies, rank planning, the winner lookup, policy work, and any
retention of old payloads. Full graph replay adds another pass. No native
speedup is claimed.

* Benchmark base, annotated and specialized implementations on duplicate
  unions, accepted links, early conflicts, deep checkpoints, rollback after
  growth and repeated explanations. Track allocations, peak retained bytes,
  trail entries, proof size and kernel replay time alongside elapsed time.
* Share root lookups and a verified link plan between the forest and value
  update. Inspect generated code for erased bounds, specialized policies
  and absent unused columns. Refine each hot column to owned storage and
  compare the native trace with the pure model.
* Prove rank-height, trail growth and explanation traversal bounds
  separately from storage costs. Measure large payload retention before
  choosing an arena, indirection or clearing losing slots.

## Other clients and boundaries

| Client | Additional structure | First acceptance test |
| --- | --- | --- |
| First-order unification | Variable or constructor descriptor, child worklist and occurs check | Reject `x = f(x)`, undo, then solve `x = f(y)` with a checked substitution. |
| Weighted equality and parity | Group-valued **parent edge** offsets with direction-aware composition | Reverse a rank link, detect an inconsistent cycle, then undo it. |
| Enumeration | Optional trailed member lists with constant-size splice updates | Enumerate each live id exactly once after nested rollback. |
| Long-lived handles | Typed ids with generations allocated outside rolled-back state | Reject an old handle after reusing its numeric slot. |
| Offline dynamic connectivity | Segment tree of edge lifetimes and checkpointed DFS | Compare connectivity and returned paths with a fresh graph at every leaf. |

Keep parent-relative offsets and indexes in dedicated wrappers. A per-class
value alone cannot express a relative distance or maintain a queue of
affected parents. Introduce shared interfaces when two clients can state
and use the same laws.
