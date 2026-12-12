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
two locations, so it needs two decisions. Their order does not require two
versions of the uniqueness lemma.

| Field or obligation | Evidence worth looking for | Scope of work |
|---|---|---|
| Geometry and unchanged observations | Same statement | Copy the old proof |
| Length after a write | Registered observation equation | One concrete write |
| Aggregate count or new bound | Existing equality or bound, possibly in a conjunction | One matching field |
| Read away from the write | Pointwise equation and its premises | One differing read |
| Read at the write | Local proof of the new observation | The hit branch |
| Uniqueness | Equality of indices or a pair of coordinate equalities | One or two index decisions |
| Probe closure | A backwards implication about empty groups, plus a key equation | One implication and its local premises |

These are descriptions of proof obligations. The implementation recognizes
types, heads, arguments and premises. It contains no test for a SwissTable
field name. The manual proof still supplies the reason insertion is fresh,
the new count, the control byte's validity and the probe argument. See
[the proofs](../../lib/std/data/swiss_table.hthr) and the independent
[small tests](../../lib/_tests/std/tactic/transition_tests.hthr).

## Interfaces and boundaries

- [Proof context](../../lib/std/tactic/proof_context.hthr) supplies bounded
  statement inspection, typed evidence and checked rule application.
  `statement_view` opens a telescope in order. Its result lives under the
  opened binders. A caller inspecting that result keeps the original proof
  available to instantiate in another scope. `collect_facts` gathers
  zero or more typed results per candidate in priority order, while
  `any_matches` stops at the first success. `apply_matching` checks a
  conclusion before attempting to prove the premises, so an inapplicable
  candidate never starts a proof search.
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
theorem, unfold every definition, or construct a cross product of branches.
The kernel remains the authority on each proof.

## What to build next

| Wave | Useful increment | Acceptance test |
|---|---|---|
| T1. Shared tactic tools | Bounded theorem inspection, evidence preparation, rollback and request accounting | Explicit transport and discovery use the same checked operations |
| T2. Transition discovery | Recognize sources, changed parameters, local observations and relevant registered laws | Update a value without naming the old invariant or read equations |
| T3. Composition | Run the local planner before general invariant solving | All three SwissTable validity proofs use the same driver and selective checking still works |
| T4. Derive facts at the write | Build a membership witness from a full lane and its key, then use freshness to discharge the mixed case | Delete the local uniqueness proof in insertion and reuse the operation in another collection |
| T5. Quotation and planning | Elaborate scoped term patterns, separate pure planning from proof emission, compile hot algorithms | Replace manual head analysis in two solvers, measure both request count and latency |
| T6. Proof defaults | Opt in at a library's proof parameters or record fields once the solver is predictable | Omit routine preservation arguments and report a precise failed field on a broken update |

For T4, first try to build the *old* membership witness only at the
observed index. Transport fullness and the observed key back through the
miss laws. Freshness rules out that witness. Two hits are reflexive and
two misses already follow from the old invariant. This decomposition
also applies to caches, where collisions are allowed and freshness may
be unavailable. In the small `cache_replace` test a single decision
governs both tag and value reads. The solver accepts replacement with a
proof about the new payload and refuses it when that proof is removed.
This example models the obligation in isolation. Applying it to the
concrete K0.5 representation is a separate integration task.

For T5, a useful first quotation pattern would bind the read, write and
index in a nested application and return typed handles. The compiler must
account for scopes, repeated variables, implicit arguments and dependent
result types. A pattern match should expose a potential reduction. The
tactic still needs a theorem for that reduction. A later pure planner can
operate on the [snapshot DAG](tactic-reflection-and-snapshot-design.md),
record a small plan and emit checked proof terms only for its selected
steps. Quotation and native compilation of this planner remain proposals.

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

Use the [research map](../research-tree-map.md) for measured baselines.
Prefer request budgets on small tests and profile the real proofs too.
Negative controls should cover missing read evidence, unrelated writes,
ambiguous sources, reversed implications and decisions for another index.
A useful next diagnostic would show the changed argument, the selected
read law and the first outstanding premise. Keep the fallback available
without hiding this information from someone debugging discovery.
