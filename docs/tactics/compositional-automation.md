# Compositional proof automation

A library author should usually teach automation by proving the relevant
theorem. A tactic author should be able to add one useful operation without
implementing binder handling, search control and proof reconstruction again.

## A worked example

Suppose a function updates one slot and must reestablish
`SwissValid(m, ctrl, slots2, len, empties)`. The context contains a proof
`v` of the same invariant over `slots`, a definition of `slots2` as a
write, and a theorem that the key projection agrees at every index.

The caller writes `valid := by push_inv()`. The following steps explain why
this can work even when unfolding the implementation of the hash function
would be prohibitively expensive.

1. Compare the applications of `SwissValid`. Only the slots argument changed.
2. Recognize the new slots as a write to the old slots. Specialize the
   registered length preservation theorem at this write.
3. Recognize the local projection equation as a bridge between reads of
   the old and new slots. Use it only where a field observes those slots.
4. Reuse unchanged fields. For other fields, transport the old proof,
   including inputs to implications in the reverse direction.
5. Submit the resulting constructor application to Heather's ordinary
   elaborator and kernel.

Fresh insertion changes both the control words and slots. One logical write
has two physical representations. The proof provides a decision over the
group and lane, together with the facts specific to insertion. The decision
is useful because its negative branch proves a premise of a read law. The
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
[small tests](../../lib/_tests/std/tactic/transition_tests.hthr).

### Deriving uniqueness from freshness

The input to `swiss_insert_fresh_valid` already says the inserted key is
absent from the old table. Once the proof establishes `written`, the
equation for the new key at the changed lane, `push_inv()` has enough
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
  read laws can be supplied by a theorem applied to the concrete states.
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

The first version handles one unambiguous prior record and at most one
shared local decision function. It looks for changed arguments at the
top level and follows a short receiver path through reads and projections.
A nested representation change may need an explicit bridge. The fast
path does not enumerate combinations of source records, try every global
theorem or unfold every definition. Only a recognized uniqueness
conclusion triggers the four cases above.
The kernel remains the authority on each proof.

## Roadmap

T1 through T4 are implemented. T5 has scoped quotation and pure snapshot
matching. Native planning and proof defaults remain open.

| Wave | Useful increment | Acceptance test |
|---|---|---|
| T1. Shared tactic tools | Bounded theorem inspection, evidence preparation, rollback and request accounting | Explicit transport and discovery use the same checked operations |
| T2. Transition discovery | Recognize sources, changed parameters, local observations and relevant registered laws | Update a value without naming the old invariant or read equations |
| T3. Composition | Run the local planner before general invariant solving | All three SwissTable validity proofs use the same driver and selective checking still works |
| T4. Derive facts at the write | Build a membership witness from a full lane and its key, then use freshness to discharge the mixed case | Delete the local uniqueness proof in insertion and reuse the operation in another collection |
| T5. Quotation and planning | Elaborate scoped term patterns, separate pure planning from proof emission, compile hot algorithms | Replace manual head analysis in two solvers, measure both request count and latency |
| T6. Proof defaults | Opt in at a library's proof parameters or record fields once the solver is predictable | Omit routine preservation arguments and report a precise failed field on a broken update |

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
    match <- pat.first_local(ls) {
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
matcher. No new kernel rule or host request is involved. A future
native planner can select steps over snapshots and leave checked proof
emission to the tactic.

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

T5 removes 34 lines across the two solver modules. The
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
of a large snapshot scan. The regression tests cap the two rules at
9 and 10 requests respectively.

Use the [research map](../research-tree-map.md) for measured baselines.
Prefer request budgets on small tests and profile the real proofs too.
Negative controls should cover missing read evidence, unrelated writes,
ambiguous sources, reversed implications and decisions for another index.
A useful next diagnostic would show the changed argument, the selected
read law and the first outstanding premise. Keep the fallback available
without hiding this information from someone debugging discovery.
