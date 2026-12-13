# Compositional proof automation

A library author should usually teach automation by proving the relevant
theorem. A tactic author should be able to add one useful operation without
implementing binder handling, search control and proof reconstruction again.

## A worked example

Suppose a function updates one slot and must reestablish
`SwissValid(m, ctrl, slots2, len, empties)`. The context contains a proof
`v` of the same invariant over `slots`, a definition of `slots2` as a
write, a bound on the slot index and a membership witness for the old key.

The author of `InsertResultSpec` gives its `valid` field the default
`:= by preserve()`. The defaults for `maps_key` and `maps_other` use
[`witness()`](#automatic-witness-construction) and `preserve_iff()`.
The caller writes `InsertResultSpec()`. Heather checks each proof in
the caller's context without unfolding the hash function.

1. Compare the applications of `SwissValid`. Only the slots argument changed.
2. Recognize the new slots as a write to the old slots. Specialize the
   registered length preservation theorem at this write.
3. Specialize `slot_key_preserved` using the write, bound and old key.
   This gives a key equation at every index. Use it only where a field
   observes those slots.
4. Reuse unchanged fields. For other fields, transport the old proof,
   including inputs to implications in the reverse direction.
5. Submit the resulting constructor application to Heather's ordinary
   elaborator and kernel.

Fresh insertion changes both the control words and slots. One logical write
has two physical representations. The planner derives a decision over the
group and lane from a premise of the registered read law. The negative
branch supplies the proof that an observation misses the write. The
same decision works for tag soundness and probe closure. Uniqueness compares
two locations, so the tactic applies that decision at each location.

| Field or obligation | Evidence worth looking for | Scope of work |
|---|---|---|
| Geometry and unchanged observations | Same statement | Copy the old proof |
| Length after a write | Registered observation equation | One concrete write |
| Aggregate count or new bound | Existing equality or bound, possibly in a conjunction | One matching field |
| Read away from the write | Pointwise equation and its premises | One differing read |
| Read at the write | Local proof of the new observation | The hit branch |
| Uniqueness | A hit lemma or freshness plus the equation at the write | Two observed locations |
| Probe closure | A backwards implication about empty groups, plus a key equation | One implication and its local premises |

These are descriptions of proof obligations. The implementation recognizes
types, heads, arguments and premises. It contains no test for a SwissTable
field name. The manual proof still supplies the reason insertion is fresh,
the new count, the control byte's validity and the probe argument. See
[the proofs](../../lib/std/data/swiss_table.hthr) and the independent
[small tests](../../lib/_tests/std/tactic/solver_transition_tests.hthr).

### Deriving uniqueness from freshness

The input to `swiss_insert_fresh_valid` already says the inserted key is
absent from the old table. Once the proof establishes `written`, the
equation for the new key at the changed lane, `preserve()` has enough
information to derive `no_dup`. It first tries a supplied uniqueness
lemma. If that fails and a local negation is available, it checks the
following cases.

| First read | Second read | Proof |
|---|---|---|
| Miss | Miss | Transport the old uniqueness proof through both read equations. |
| Hit | Hit | Substitute the write coordinates and prove reflexivity at each coordinate. |
| Hit | Miss | Use the second location to contradict freshness. |
| Miss | Hit | Use the first location to contradict freshness. |

In each mixed case the field premises give equal keys at the two new
locations. Orient that equation from the untouched read to the written
read and compose it with `written`. Transport the untouched read back
through its miss law. This order keeps the key inside the write itself
intact. The untouched lane's bounds and fullness must also hold in the
old table. Together these facts construct `HasKeyAt`, then `SwissHas`,
contradicting the original absence hypothesis.

Only the untouched coordinates are offered as existential witnesses.
The negated predicate must unfold to one existential per coordinate
followed by an equation or a record with independent fields. A list
needs just one witness and an equation, as shown by `replace_fresh`.
Removing the occupancy premise in `missing_occupancy` prevents the
record construction even though both misses still transport.

## Interfaces and boundaries

- [Proof context](../../lib/std/tactic/proof_context.hthr) supplies bounded
  statement inspection, typed evidence and checked rule application.
  `statement_view` opens a telescope in order. Its result lives under the
  opened binders. A caller inspecting that result keeps the original proof
  available to instantiate in another scope. `collect_facts` gathers
  zero or more typed results per candidate in priority order, while
  `any_matches` stops at the first success. `apply_matching` checks a
  conclusion before attempting to prove the premises, so an inapplicable
  candidate never starts a proof search. `under_inputs` gives the leaf
  tactic the premises it just introduced. `with_witnesses` specializes
  nested existential predicates in order. `record_ctor` and `supply_fields`
  assemble independent fields in the caller's scope, where the evidence
  can include locals introduced after the record type was formed.
- [Discovery](../../lib/std/tactic/solver_transition.hthr) takes a goal
  snapshot and finds one prior instance by global identity. It compares
  arguments, classifies locals and looks up existing
  [FrameRule](../../lib/std/tactic/solver_laws.hthr) registrations. The
  trigger must identify the write. The planner tries the actual arguments
  from its spine, including implicit parameters. It retains saturated
  observation equations relating the old and new states. Quantified local
  read laws can be supplied by a theorem applied to the concrete states
  or [derived at the write](#deriving-write-facts) with `WriteRule`.
- [Transport](../../lib/std/tactic/solver_frame.hthr) accepts the same
  prepared evidence whether the author supplied it or discovery found it.
  It matches each rule against the current obligation, checks its premises
  and rolls back incomplete applications. A one-way implication can use
  equations to transport its input. Implications never chain recursively.
- [The invariant driver](../../lib/std/tactic/solver_push_inv.hthr) tries
  the local strategy first. `within_requests(4096, …)` limits the host
  requests of this strategy. The cost of an individual conversion or pure
  computation can vary. On failure or budget exhaustion the driver
  restores the context and uses its existing general solver.
  Use `frame_auto()` to see a refusal from
  discovery alone, or `frame_rebuild` and `frame_cases` for explicit
  control. Ordinary `cs_grind()` calls keep their existing path.

A snapshot node number is meaningful within its snapshot and scope.
The same state beneath an opened binder may have another number. Compare
those terms in a shared scope through the host. Never transport a raw
node number between runs. The planner selects candidates. The kernel
checks the resulting proof.

### Deliberate limits

The planner handles one unambiguous prior record and at most one
shared decision function. It looks for changed arguments at the
top level and follows a short receiver path through reads and projections.
A nested representation change may need an explicit bridge. The fast
path does not enumerate combinations of source records, try every global
theorem or unfold every definition. Only a recognized uniqueness
conclusion triggers the four cases above.
The kernel remains the authority on each proof.

## Roadmap

T1 through T10 are implemented. The [proof defaults](#proof-defaults) use
the planning layer at selected declarations. The [algorithm benchmarks](algorithm-proofs.md)
measure six complete proofs. The SwissTable loops discover scan contracts
from guards. In the reverse direction, [`auto_path`](algorithm-proofs.md#automatic-path-evidence)
reads the guards of a later call, selects evidence from local facts and
registered records, then orders the coordinate equations. A registered
[coordinate theorem](algorithm-proofs.md#deriving-coordinates) can supply
missing equations from the prior contract and the same `EvidenceRule`
records used by write tactics. Both kinds of equations use the checked
rewrite step shared with the explicit `follow_path` tactic.
For a result with several unknown fields,
[`elementary()`](algorithm-proofs.md#scheduling-elementary-proofs) first
plans the constructor applications in a common scope. It can share a
split between nonadjacent fields and finish independent fields separately.
The insertion and removal proofs use this alongside write and preservation
defaults. [Consumer premises](algorithm-proofs.md#inferring-premises) provide
another source of goals for the same scheduler. `premises` supplies
reusable proof arguments and `discharge` supplies the applied results.
A `preserve` default can pass its chosen old record and projected facts
to a field solver via `derive_fields`. [Counter updates](algorithm-proofs.md#inferring-counter-updates)
use this to infer arithmetic obligations from corresponding fields and
one change equation per observation. The resulting proofs join the usual
field replacements before frame transport. When a write and its counters
depend on the same guard, [prepare their inputs together](algorithm-proofs.md#sharing-a-write-decision).
The field solver reuses proven steps and schedules the remaining counters.

| Wave | Useful increment | Acceptance test |
|---|---|---|
| T1. Shared tactic tools | Bounded theorem inspection, evidence preparation, rollback and request accounting | Explicit transport and discovery use the same checked operations |
| T2. Transition discovery | Recognize sources, changed parameters, local observations and relevant registered laws | Update a value without naming the old invariant or read equations |
| T3. Composition | Run the local planner before general invariant solving | All three SwissTable validity proofs use the same driver and selective checking still works |
| T4. Derive facts at the write | Build a membership witness from a full lane and its key, then use freshness to discharge the mixed case | Delete the local uniqueness proof in insertion and reuse the operation in another collection |
| T5. Quotation and planning | Elaborate scoped term patterns, separate pure planning from proof emission, compile hot algorithms | Replace manual head analysis in two solvers, measure both request count and latency |
| T6. Proof defaults | Opt in at a library's proof parameters or record fields once the solver is predictable | Omit routine preservation arguments and report a precise failed field on a broken update |
| T7. Observation preservation | Discover read laws and specialize guard theorems for a quantified equivalence | Omit other-key proofs on all three SwissTable writes and reject a guard about another index |
| T8. Derive write facts | Match nested writes in theorem statements and discharge local conditions | Derive SwissTable key preservation, packed reads and counter changes and refuse an incorrect payload |
| T9. Compositional evidence discovery | Share record fields across proof defaults and derive decisions from read premises | Remove the explicit key projection and lane decision and reject evidence for another state |
| T10. Automatic witness construction | Recover an entire existential tuple from one fact and verify the result at the new state | Close both SwissTable insert results with `InsertResultSpec()` and reject a different value |

Freshness is specific to the uniqueness obligation. A cache can
legitimately evict an entry on collision. In the small `cache_replace`
test a single decision governs both tag and value reads. The solver
accepts replacement with a proof about the new payload and refuses it
when that proof is removed.
This example models the obligation in isolation. Applying it to the
concrete K0.5 representation is a separate integration task.

## Scoped tactic quotation

Use `import tactic; import quotation;` or the umbrella `import tactics;`.
[Quotation](../../lib/std/tactic/quotation.hthr) separates recognizing a
candidate from constructing a proof. Here is the rule from
[`solver_push_inv`](../../lib/std/tactic/solver_push_inv.hthr) that finds
a fact about membership in an appended list.

```heather
fn find_mem_append_local(ls: List<LocalInfo>) → Tac<Option<Pair<LocalRef, Expr>>> {
    let pat <- quote_pat(Mem($a, List::append($xs, $ys)));
    match <- pat.scan_locals(ls, 1, 256) {
        None => pure(None),
        Some(Pair(h, m)) => {
            let p <- quote_term(m, List::mem_append($xs, $ys, $a, ${Local(h)}));
            pure(Some(Pair(h, p)))
        },
    }
}
```

The elaborator resolves fixed names where the tactic is written. Renaming
a lemma breaks the quotation at its source. A client defining a different
`Mem` cannot redirect the rule. The resulting Heather program resolves
the fixed heads to host references when preparing the pattern. The scan
shares that work and starts fresh captures at each candidate.

* **Match a term.** Use `match_pat(h, quote_pat(Cons($x, $tail)))` for a
  single handle, or `pat.match_at(h)` to reuse a prepared pattern.
  `_` ignores one subterm. `$x` binds a scoped handle. `m.get("x")`
  returns it and `m.expr("x")` wraps it for use in a proof.
  Constructors match by inductive owner and ordinal.
* **Require agreement.** In
  `quote_pat($read($write($xs, $i, $v), $i) = $v)` the repeated index
  and value must be structurally identical, including hidden arguments and
  scope. A different local with the same spelling fails. This test never
  solves holes. Use `defeq` explicitly if conversion is appropriate.
* **Emit a term.** In `quote_term(m, List::len_cons($x, $tail))`, simple
  splices look up names in `m`. A missing capture fails the tactic.
  Compound splices such as `${Local(h)}` evaluate ordinary Heather code.
  With no environment, `quote_term(sym($p))` takes `p` from the tactic's
  lexical scope. Both forms produce `Tac<Expr>`. Use `infer`, `apply` or
  `exact` as appropriate. The usual proof checks at `by` still apply.
* **Control implicit arguments.** A fixed call matches its visible
  arguments and emits blanks at implicit positions. `@List::nth($A, $xs, 0)`
  requests the complete spine. A bare global keeps its full type for
  `apply`. A captured function head matches visible arguments, but its
  emitted application needs every argument, including implicit ones.
* **Work under a binder.** Open it first with `intro_as` or inspect the
  scoped statement with `statement_view`. Keep captures and prepared
  patterns inside their host invocation. The current fragment covers
  global names, positional calls, constructor patterns, equality,
  numerals, blanks and splices. It does not quote lambdas, named arguments
  or constructor emission. Modal `code { … }` remains independent.

### Pure matching on a snapshot

After preparing a pattern, `pat.match_node(s, s.target)` inspects the
[snapshot DAG](tactic-reflection-and-snapshot-design.md) with no host
calls. `Accepted(Some(m))` gives scoped captures and `Accepted(None)`
means a definite mismatch. `Refused(why)` means the inspection could not
finish, for example when it reaches a cut or needs a live spine for
`@f` or `$f(…)`. Callers can retry that candidate with `match_at`.
The [quotation tests](../../lib/_tests/std/tactic/quotation_tests.hthr)
reconstruct a read from the snapshot within five requests including
preparation, snapshot acquisition and emission.

The [elaborator](../../crates/elab/src/registered/tactic_quote.rs)
lowers quotations to Heather combinators. Both paths run the same
matcher. The snapshot's children-first traversal now runs
[compiled Heather](tactic-reflection-and-snapshot-design.md#native-snapshot-ordering)
on Linux x86-64. Query composition and rule selection run in the tactic
interpreter.

## Planning from one snapshot

[Snapshot queries](../../lib/std/tactic/snapshot_query.hthr) give a tactic
author a pure function from a graph and a node to `Checked<Option<A>>`.
The following tactic can only select a local whose type is an equality
between two occurrences of the same term. The kernel still checks the
selected proof against the goal.

```heather
fn first_self_equality() → Tac<Expr> {
    let g <- goal();
    let s <- snapshot_for(g, 2, 128).or_fail("read: ");
    let p <- quote_pat($x = $x);
    match p.query().first_local(s) {
        Accepted(Some(Pair(h, _))) => pure(Local(h)),
        Accepted(None) => fail("no reflexive equality in scope", []),
        Refused(why) => fail(why, []),
    }
}
```

Use `import snapshot_query;` alongside `tactic` and `quotation`, or
`import tactics;`. Keep node numbers within the graph that allocated
them. A query can return a handle for the executor. It cannot service a
host request.

| Operation | Meaning |
|---|---|
| `p.query()`, `global_call(g)`, `field_receiver(name)` | Match a prepared pattern, a resolved global or a normalized field projection |
| `q.select(f)`, `q.otherwise(r)` | Map a hit or try another rule on a definite miss |
| `q.at_node(s, i)`, `q.at_goal(s)` | Read a node or the target |
| `q.first_local(s)`, `q.all_locals(s)` | Return local references paired with results, newest first |
| `s.entry(i)`, `s.inspect(i)` | Obtain a node including its handle, or require that the head was read |
| `s.arg_changes(xs, ys)` | Compare equally long spines and keep each changed position, both node numbers and both handles |
| `s.any_below(i, depth, test)` | Search the root and visible children breadth first, optionally following `hidden := True` |

`Checked` supports `let result <- …` in pure plans. The first refusal
retains its reason. A cut cannot establish absence or uniqueness. In an
ordered scan, skipping a cut could let a lower priority candidate win.
`pat.scan_locals(ls, depth, budget)` retries the supplied locals live in
their original order on an incomplete read. A depth bound on
`any_below` defines the search region. Encountering a cut inside that
region refuses the query. Breadth first traversal expands a shared node
once at its shortest distance. Node lookup and the visited set use
lists, so the intended use is bounded local inspection.

### Choosing a proof before constructing it

`plan_transition(s)` is pure. It requires a unique prior instance by
global identity, compares its visible arguments with the goal and
classifies evidence. It schedules a registered write only when the new
argument is a call whose first visible argument is the old node. A
decision requiring a binder body is deferred. The snapshot exposes the
domain alone. `execute_transition` opens those binders, checks which
decisions cover a read premise, specializes matching laws and asks
`solver_frame` to check the fields. The ordinary driver retains its
request budget and rollback.

Use `snapshot_for(g, depth, budget)` with the current `GoalInfo` under
`focus` or `intro_as`. The underlying `SnapshotAt` request weakens outer
roots into the target's scope before interning them. This lets a tactic
open a quantified law in that scope. Roots from sibling scopes are
refused. The original `snapshot` still reads the outer goal and locals
and preserves the individual scopes of extra roots.

The [tests](../../lib/_tests/std/tactic/snapshot_query_tests.hthr)
exercise selection, ambiguity from incomplete information, hidden
arguments, field receivers, shared paths and scope boundaries. A
one-request preview picks a write and returns the old invariant to
demonstrate that a correct plan alone cannot prove the new statement.

## Proof defaults

Choose a default where a proof obligation originates. Use `:= known`
for an existing fact. Use `:= by preserve()` when a change of state
requires rebuilding an invariant. Both run only when a caller omits the
argument or field. The caller can always supply the proof by name.

```heather
import logic;
import nat;
import solver_transition::{preserve};

record Small(f: Nat → Nat) { small: (i: Nat) → f(i) < 8 }
record Step(f: Nat → Nat) { valid: Small(f) := by preserve() }

fn commit(f: Nat → Nat, ok: Small(f) := by preserve()) → Small(f) { ok }

theorem update(f, g: Nat → Nat, old: Small(f),
    keep: (i: Nat) → g(i) = f(i)): Step(g) {
    Step()
}
```

The same hypotheses suffice for `commit(g)`. When there are two possible
sources, use `Step(valid := p)` or `commit(g, ok := p)` with an explicit
proof of `Small(g)`. A missing bridge reports the omitted slot, the
instantiated goal, the field `small` and the old and new read types.
See the [parameter and field tests](../../lib/_tests/std/tactic/proof_defaults_tests.hthr).

The default runs the local transition planner with a budget of 4,096
host requests. A library can tighten it with `preserve(budget := 110)`
or restrict the registered laws with `preserve(rules := …)`. Failure
stops at that boundary. `push_inv()` uses the same strategy and can
continue with the general solver. Neither tactic changes the kernel's
checks. The budget limits host requests, so it cannot bound the cost of
a single conversion or the pure planning work.

For a public default, use an ordinary selective import as above. This
puts the planner in clients' dependency worlds without asking them to
import tactic names. A tactic-only import is sufficient for proofs
run within the declaring module, but does not travel with a default.

In [SwissTable](../../lib/std/data/swiss_table.hthr), update and fresh
insertion share `InsertResultSpec.valid`. Deleting a present key omits
`RemoveResultSpec.valid`, while a miss passes the unchanged proof
`valid := v`. Updating a value also omits `HasBindingAt.key_at` because
the key projection is preserved. For a fresh key, `key_at_write`
supplies that proof from the control tag and slot equation. The [client tests](../../lib/_tests/std/data/swiss_defaults_tests.hthr)
remove the key equation and change the count without evidence. The first
failing fields are `key_eq` and `len_eq`, respectively.

Two helpers, `swiss_valid_geom` and `swiss_valid_counts_le`, use
`v: SwissValid(…) := known`. Eleven calls omit the exact proof in scope.
Code passing that final argument positionally should omit it or write
`v := proof`.

## Automatic observation preservation

A write often preserves what a client can observe at a different key.
Use [`preserve_iff()`](../../lib/std/tactic/solver_observation.hthr)
for a quantified equivalence between two applications of the same
predicate. The two sides may appear in either order.

```heather
import logic;
import nat;
import list;
import option;
import owned;
import owned_laws;
import solver_observation::{preserve_iff};

record Cell(xs: List<Nat>, i, v: Nat) { value: xs.nth(i) = Some(v) }

theorem untouched(xs: List<Nat>, a, x: Nat):
    (i, v: Nat) → i ≠ a → (Cell(xs.put(a, x), i, v) ↔ Cell(xs, i, v)) {
    by preserve_iff()
}
```

Here `owned_laws` registers `List::nth_put_other` against `List::put`.
The tactic opens up to twelve inputs and compares the predicate
arguments in one snapshot. A write must take the opposite argument as
its receiver. It specializes registered theorems at that write, including
implicit type arguments, and also tries the visible arguments for a
monomorphic read theorem. Quantified equations can leave up to eight
more inputs for the read site. Local equations must bridge a changed
pair of arguments. The same prepared laws drive witness transport in
both directions. An unchanged observation uses `iff_refl`.

### When a key is not an index

In SwissTable, knowing that the requested key differs from the written
key does not directly establish that two indices differ. Prove that
implication once and register it against the predicate being preserved.

```heather
register def swiss_maps_other: ObservationRule = ObservationRule(name_of(SwissMaps), [
    name_of(other_slot_of_key), name_of(other_lane_of_key), name_of(other_lane_of_full),
]);
```

Order a guard theorem so its first proof premise determines every
preceding parameter. For `other_slot_of_key` the equation at the write
determines the slots, index and key. The next premise can use a newly
introduced input such as `k ≠ key`. The remaining implication takes the
witness's key equation and proves that this read misses the write.
For an empty lane, the vacancy proof alone specializes the guard.
A read can use one guard to solve a side condition. Guards never chain.

`InsertResultSpec.maps_other` and `RemoveResultSpec.maps_other` use
`:= by preserve_iff()`. Fresh insertion supplies key and occupancy
evidence. Both insert and remove share the packed read law through
`CtrlWrite.other`.
Deletion keeps its separate argument that the removed key is absent.
The [client tests](../../lib/_tests/std/data/swiss_defaults_tests.hthr)
check that evidence for a different index leaves `val_eq` unresolved.

Membership follows from preservation of all bindings. Both result
records expose `r.has_other(k, ne)` as a theorem derived from
`r.maps_other`. Constructors should omit the old `has_other` field,
including its positional argument. In explicit calls to
`other_slot_of_key` and `other_lane_of_key`, pass the proof `here`
before the query key `k`.

The default budget is 4,096 host requests per equivalence. Use
`rules := []` or `guards := []` to disable either registry, or use
`frame_iff(laws, via := guards)` to choose the evidence directly.
The [independent tests](../../lib/_tests/std/tactic/observation_tests.hthr)
cover both orientations, missing premises, mismatched predicates,
one-sided evidence and unrelated writes.

## Deriving write facts

Start with the statement you would apply by hand. For a single read,
`write_fact()` recognizes existing `FrameRule` theorems such as the one
registered in `owned_laws`.

```heather
theorem written(xs: List<Nat>, i, x: Nat, inside: i < xs.len()):
    xs.put(i, x).nth(i) = Some(x) { by write_fact() }
```

A theorem may also describe an entire family of reads. In the
[list example](../../lib/_tests/std/tactic/write_tests.hthr), replacing
a cell preserves every mark if the old mark at the write already agrees.
Here the index expression and the structure of the payload both matter.

```heather
theorem mark_put(xs: List<PairCell>, i, k, x: Nat, inside: i + 1 < xs.len(),
    same: cell(xs, i + 1).mark = k, j: Nat):
    cell(xs.put(i + 1, PairCell(k, x)), j).mark = cell(xs, j).mark {
    xs.project_put(i + 1, PairCell(k, x), PairCell(0, 0), λ e => e.mark, inside, same, j)
}

register def marks: WriteRule = WriteRule(name_of(List::put), [name_of(mark_put)]);
```

The [write solver](../../lib/std/tactic/solver_write.hthr) and
[elementary solver](../../lib/std/tactic/solver_elementary.hthr) share
the registration.

- **Transport a family of reads.** Put the write on the left of an
  equation, along the first argument of the observation or under a
  projection. Put the parameters determined by the write first, followed
  by local premises and then the read indices and read conditions.
  The planner matches the write subterm against the concrete change.
  It uses the conclusion matcher on a reflexive equation under the
  theorem's binders, so repeated parameters must agree. It applies the
  determined prefix, proves the leading conditions from locals and
  leaves the first undetermined dependent input (`j` here) for the
  read site. Only an equation bridging the actual changed arguments
  enters `preserve()`, `push_inv()` or `preserve_iff()`. Pass
  `derives := []` to disable this source of evidence.
- **Prove a particular fact.** Add theorems such as a count equation
  to `facts := [...]` on the same registration. `write_fact()` opens up
  to twelve inputs, looks for a registered trigger within six edges of
  the target and matches the entire conclusion. In registration order
  it tries each rule's facts and reads, then the ordinary frame lemmas.
  It uses locals and registered record fields. A failed application
  rolls back before the next candidate. The default budget is 512 requests. Use
  `rules := []` or `frames := []` to select the registries independently.
- **Prepare a write.** Add consumers to `prepare := [...]` to opt them
  into `write_inputs(after)`. The planner matches the write in a conclusion
  argument, specializes its data and collects missing premises up to the
  first unresolved dependent binder. Optional `targets` join those premises
  in a single call to the decision scheduler.

In [SwissTable](../../lib/std/data/swiss_table.hthr), the theorem
statements describe both the flat index `8 * g + l` and the nested
packed byte write. Updating a value supplies the slot bound and membership
witness, then constructs `HasBindingAt()` with both proofs omitted.
Insertion and removal each construct `CtrlWrite()` for the changed
control word. Its fields give the byte at the write, reads away from
the write and both count changes. Deletion also derives vacancy from
the new tag's range. The proofs still explain why the prior lane was
available or occupied, how the probe order changes and why the counters
fit. The generic tactics have no SwissTable vocabulary.

## Compositional evidence discovery

### Share one proof between defaults

A record can expose its direct fields as evidence. The [independent
example](../../lib/_tests/std/tactic/evidence_tests.hthr) uses the same
equation twice. One default proves a bound on every read and the other
proves the equivalence of two observations.

```heather
record Reads(f, g: Nat → Nat) { same: (i: Nat) → f(i) = g(i) }
register def shared: EvidenceRule = EvidenceRule(name_of(Reads));

record Step(f, g: Nat → Nat) {
    valid: Bounded(g) := by preserve(),
    unchanged: (i: Nat) → (Seen(f, i) ↔ Seen(g, i)) := by preserve_iff(),
}

theorem shared_step(f, g: Nat → Nat, old: Bounded(f), h: Reads(f, g)):
    Step(f, g) { Step() }
```

The [evidence query](../../lib/std/tactic/solver_write.hthr) selects
local records by global identity. It projects each selected record once
per tactic invocation. Projections enter the current goal's scope before
the tactic opens any of their binders. This step matters when a default
has introduced a query key but the record comes from an outer scope.
Only equations bridging the changed arguments become read laws.
Projections can also discharge write premises, prove the hit case or
specialize observation guards. The registry does not recursively expose nested records. Use
`sources := []` to turn it off.

On a SwissTable update, the old `HasKeyAt` witness already contains
the key equation. Both the projection law and an observation guard use
that field. On fresh insertion and deletion the proof constructs one
`CtrlWrite()`. The invariant and observation defaults each consume its
`other` field. This shares the checked proof term across goals.
Each invocation still plans in its own scope. Code using the packed
read law outside these operations can put `CtrlWrite()` in scope or
specialize `ctrl_byte_away` directly when it only has the two bounds.

### Infer a split from the read it serves

A read law `(i: Nat) → i ≠ a → g(i) = f(i)` already specifies where the
write took place. If a matching local decision is available, it takes
precedence. Otherwise the [transition planner](../../lib/std/tactic/solver_transition.hthr)
matches the negative branch of a registered decision against a premise
of the read law. Every parameter must be determined. Abstracting the
read coordinates gives a function the frame executor can apply at each
index. The hit branch still needs a proof about the new state.

`Nat::eq_dec` is registered for one coordinate. SwissTable registers the
decision for its group and lane together.

```heather
register def lane_decision: DecisionRule = DecisionRule(name_of(dec_slot_pair), 2);
```

Put the coordinates first in the read law. Only nondependent premises
may follow them, such as a lane bound and the proof of a miss. Several
read laws may imply the same split. If they imply distinct splits, the
planner leaves ordinary transport available and the caller can choose
a decision explicitly. When an unconditional read or a guard excluding
the hit is available, the planner tries ordinary transport first.
Otherwise it tries the inferred split first. Failure rolls back only
the current field before trying the other path. Pass `decisions := []`
to disable inference while keeping local decisions.

## Automatic witness construction

Use [`witness()`](../../lib/std/tactic/solver_witness.hthr) when a
membership proof or a read equation already identifies the location.
For example, a caller with `h: f(i) = k` can construct a witness without
mentioning `i` in the proof.

```heather
import logic;
import nat;
import solver_witness;

record At(f: Nat → Nat, i, k: Nat) { found: f(i) = k }
spec fn Present(f: Nat → Nat, k: Nat) → Type { ∃ i: Nat, At(f, i, k) }

theorem from_equation(f: Nat → Nat, i, k: Nat, h: f(i) = k):
    Present(f, k) { by witness() }
```

The tactic first looks for the goal itself. Otherwise it opens up to
four existential binders and turns the body and its independent record
fields into patterns quantified over those binders. A field whose type
is registered with `EvidenceRule` can expose one more level of patterns.
The conclusion matcher must recover **every coordinate from a single
fact**. In particular, the tactic never pairs an arbitrary group bound
with an unrelated lane bound.

The executor applies each complete tuple to the original existential
predicate using `with_witnesses`. It checks local proofs first, then
uses `preserve()` and `write_fact()` to establish remaining fields.
A failed tuple rolls back before the next candidate. A named observation
may also contain a write registered with `WriteRule` or `FrameRule`.
If direct construction fails, substituting that write's receiver into
the observation gives a pattern for earlier evidence. A match there
supplies coordinates only. Every field still needs a proof about the
new state.

### SwissTable bindings

`InsertResultSpec.maps_key` defaults to `by witness()`. Both operations
end in `InsertResultSpec()`, but find their coordinates differently.

- **Update.** The prior `HasKeyAt` witness selects the group and lane.
  The old key and the slot bound justify preservation. The value equation
  follows from the write.
- **Fresh insertion.** The equation for the written key matches the
  nested `HasKeyAt.key_eq` field. The `key_at_write` theorem checks the
  group and lane bounds and the control tag from `CtrlWrite.here`.
  The value equation again comes from the write.

The [client tests](../../lib/_tests/std/data/swiss_defaults_tests.hthr)
exercise all three defaults and reject a different value at `val_eq`.
Pass `maps_key := proof` to choose the binding explicitly. The
[independent tests](../../lib/_tests/std/tactic/witness_tests.hthr)
also demonstrate `witness_with(reflexivity())` for a custom field
solver. Both entry points have a default budget of 1,024 requests.

## Measuring progress

Measure the source proof and the reusable implementation separately.
For each change record host requests, elaboration and kernel checking
time, plus the first failing field after removing an essential hypothesis.
Time cold imports separately from warm single-declaration runs. Compare
on the same build and cache state. A request to compare two large terms
can cost more than a dozen simple inspections.

For T1–T3 we alternated three warm runs of each version using the same
release binary, tactic profiling, one kernel worker and the selective
check in the [research map](../research-tree-map.md). Each row sums the
three SwissTable validity declarations, excluding the shared helper.
Times are medians in seconds, with the range for total time.

| Version | Host requests | Declaration bodies | Kernel gate | Total (range) |
|---|---:|---:|---:|---:|
| Explicit arguments at `9e014f25f` | 7,500 | 5.09 | 0.22 | 5.65 (5.53–8.09) |
| Discovery via `push_inv()` | 8,448 | 5.70 | 0.25 | 6.31 (6.03–7.38) |

Discovery added 948 requests (12.6%). Fresh insertion accounted for 640
of them. The timing ranges overlap, so use the request counts to guide
the next optimization and remeasure latency on an idle machine.

T4 removes nine lines from `swiss_insert_fresh_valid`. Its former
`frame_cases` and `push_inv()` calls used 264 and 2,297 requests. One
`push_inv()` now uses 3,023, down from 3,401 in the first implementation
after restricting the membership proof to the relevant premises.
The three declarations together cost 8,910 requests, up 5.5% from T3.
Three separate warm selective checks reproduced this count. Total
time ranged from 2.88 to 3.05 seconds, with median body and kernel
gate times of 2.62 and 0.15 seconds. These runs were taken separately
from the T3 measurements, so the times cannot establish a speedup.
The single-index list and occupancy tests use 446 and 463 requests,
with regression limits of 500 and 520.

The initial T5 quotation migration removed 34 lines across the two solver modules. The
[focused checks](../../lib/_tests/std/tactic/blackboard_solvers_tests.hthr)
call the rules directly so that another solver cannot mask a miss.
The table compares the same two proofs against the library at
`139615b6d` and the quoted rules. We alternated five warm selective
checks per version with one release binary and one kernel worker.
Times are medians of host plus tactic evaluation time in the profiler.

| Rule | Before | Quoted | Median before | Median quoted |
|---|---:|---:|---:|---:|
| Split append membership | 7 requests | 9 requests | 1.6 ms | 2.3 ms |
| Hint for the length of a cons | 10 requests | 10 requests | 1.3 ms | 1.7 ms |

The two extra lookups resolve `Mem` and `List::append` once per scan.
Reuse a prepared pattern across candidates. These small proofs show the
cost of preparation and interpretation. They do not measure the cost
of a large snapshot scan. The original regression tests capped the two rules at
9 and 10 requests respectively.

The completed planning layer changes the append scan to one snapshot.
Three alternating warm selective checks on the release builds before
(`2a2480512`) and after this change, with one kernel worker, gave the
following medians for host plus tactic evaluation.

| Proof | Requests before | Requests after | Median before | Median after |
|---|---:|---:|---:|---:|
| Append, matching local first | 9 | 8 | 2.5 ms | 3.5 ms |
| Append, 24 unrelated locals first | 33 | 8 | 2.4 ms | 3.1 ms |
| Three SwissTable validity proofs | 8,910 | 8,894 | 2.97 s | 2.69 s |

The snapshot trades additional local work for fewer host requests.
The small examples took longer. SwissTable times ranged from 2.89 to
3.05 seconds before and 2.68 to 3.11 seconds after. Those ranges overlap
and the builds include other changes, so these timings cannot isolate a
speedup from native traversal. The two append tests now cap requests at
eight. [Induction tests](../../lib/_tests/std/tactic/induct_quotation_tests.hthr)
also cap definition hints and case transport at eight and ten after
quotation removed one type query from each.

T6 reduces the number of explicit preservation calls in these proofs
from four to zero. The same selective checks took 1,677 requests for
update, 4,765 for insertion and 2,448 for removal (8,890 total). The four
requests saved correspond to the four rollback marks that `push_inv()`
took before trying the local strategy. Insertion's default uses 3,015
of its 4,096 requests. The benefit here is how much proof code callers
write. The underlying proof work is essentially unchanged.

For T7 the same three selective checks gave these request counts.

| SwissTable proof | T6 | T7 | Of which `preserve_iff()` |
|---|---:|---:|---:|
| Update | 1,677 | 1,932 | 817 |
| Fresh insertion | 4,765 | 5,788 | 2,129 |
| Removal | 2,448 | 2,806 | 1,053 |
| Total | 8,890 | 10,526 | 3,999 |

Discovery adds 1,636 requests (18.4%) across the three proofs. An
earlier T7 implementation independently transported membership and
bindings, costing 13,943 requests. Deriving membership from the binding
proof and filtering ground equations in the snapshot reduced that cost.
The counts measure requests only. They exclude the separate declarations
of the shared membership theorems.

T8 shifts work from the three operation proofs into reusable theorems.
The same selective checks gave the following counts. Lines count the
body between the outer braces, including comments.

| SwissTable proof | Body lines T7 → T8 | T7 requests | T8 requests |
|---|---:|---:|---:|
| Update | 11 → 6 | 1,932 | 2,297 |
| Fresh insertion | 80 → 73 | 5,788 | 6,497 |
| Removal | 92 → 87 | 2,806 | 3,091 |
| Total | 183 → 166 | 10,526 | 11,885 |

This adds 1,359 requests (12.9%). Fresh insertion uses 3,174 of
4,096 requests for validity and 2,317 for observation preservation.
Each `CtrlWrite()` costs 112 requests across three fields. The totals
exclude checking the shared theorems themselves, including
`ctrl_count_delta`. The SwissTable module grew overall as it acquired
those reusable laws. Request counts do not measure elapsed time.

T9 uses the same three selective checks. The update proof drops
`prior_key`, fresh insertion drops its decision function and both
insert and remove share their control read between defaults.

| SwissTable proof | T8 requests | T9 requests |
|---|---:|---:|
| Update | 2,297 | 2,550 |
| Fresh insertion | 6,497 | 6,514 |
| Removal | 3,091 | 3,249 |
| Total | 11,885 | 12,313 |

Discovery adds 428 requests (3.6%). An earlier version always tried
the inferred split first and took 12,719. Preferring ordinary transport
when a read is unconditional or a guard excludes a hit reduced the
work on update and removal. Fresh insertion spends 3,201 of its 4,096
requests on validity. In the [transition tests](../../lib/_tests/std/tactic/solver_transition_tests.hthr),
`cache_replace` and `replace_fresh` now infer their decisions within
the existing budgets of 280 and 500 requests respectively.

T10 adds witness construction to the same selective checks. Both
insert results now omit every field. The update body establishes just
the slot bound before constructing the result.

| SwissTable proof | T9 requests | T10 requests | Of which `witness()` |
|---|---:|---:|---:|
| Update | 2,550 | 2,621 | 361 |
| Fresh insertion | 6,514 | 6,658 | 183 |
| Removal | 3,249 | 3,249 | 0 |
| Total | 12,313 | 12,528 | 544 |

The net increase is 215 requests (1.75%). The earlier constructors
already spent 329 requests on the field proofs now made inside
`witness()`. These counts exclude the shared `key_at_write` theorem.

Use the [research map](../research-tree-map.md) for measured baselines.
Prefer request budgets on small tests and profile the real proofs too.
Negative controls should cover missing read evidence, unrelated writes,
ambiguous sources, reversed implications and decisions for another index.
A useful next diagnostic would show the changed argument, the selected
read law and the first outstanding premise. Keep the fallback available
without hiding this information from someone debugging discovery.
