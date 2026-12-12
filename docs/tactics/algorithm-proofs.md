# Automating algorithm proofs

**The benchmark is a complete correctness theorem.** A programmer should
describe the operation, the invariant and the mathematical reasons each
outcome is correct. Heather should recover how to apply those reasons from
the program. Writing a reusable theorem should do most of the work of
teaching the automation.

The first experiment uses [SwissTable](../../lib/std/data/swiss_table.hthr).
The longer-term test is a verified compiler pass. A traversal that maintains
an environment and a semantic relation needs many of the same operations.

## Scoreboard

Run [scripts/bench-proofs](../../scripts/bench-proofs) from a checkout with
the T10 commit `d97719583` in its history. The initial goals are targets
for development. They do not gate CI.

| Theorem | T10 | Current | Goal | What it tests |
|---|---:|---:|---:|---|
| `swiss_find_slot_run_spec` | 63 | 31 | 10 | Interpret scan outcomes, extend a visited prefix |
| `swiss_probe_insert_run_spec` | 83 | 36 | 15 | Preserve a candidate and two independent prefixes |
| `swiss_commit_insert_spec` | 85 | 85 | 15 | Evaluate guards from a prior call's postcondition |
| `swiss_insert_fresh_valid` | 69 | 69 | 15 | Compose writes, observations, membership and counters |
| `swiss_remove_present_valid` | 85 | 85 | 15 | Preserve the probe invariant across conditional deletion |
| [`bsearch_fuel_spec`](../../lib/std/data/sorted_vec.hthr) | 41 | 41 | 10 | Transfer to a shrinking interval and sortedness |
| **Body lines** | **426** | **347** | **80** | |

The original estimate of roughly 440 lines included some signatures and
comments. Count nonblank code lines inside each outer pair of braces.
Track compact character counts too so putting more code on one line is
visible. The script checks the six statements, the SwissTable owned
functions and the binary search implementation against the baseline,
ignoring whitespace and line comments. Review changes to predicates and
their dependencies separately.

The first pass extracted a scan contract and a prefix lemma. The next
pass discovers the contract from each path. Together they save 79 body
lines and add 38 SwissTable lines (including the import and registration)
and 8 general loop lines. **Net saving is 33 code lines** across the
three benchmark modules. The separate costs of the new general tactic,
the host API and tests are outside that count. The script charges every
change outside the six bodies in those files, including unrelated edits.
A useful milestone should halve the combined source cost including new
domain-specific machinery.

### Running the checks

```sh
scripts/bench-proofs
cargo build --release -p heather-cli
scripts/bench-proofs --measure --loops
scripts/bench-proofs --measure
```

The first command needs only Git and Python. Measurement checks with
`--deny-axioms` and one kernel worker. It warms the modules, then uses
`--only` separately for each SwissTable item and each new helper. The
script refuses a selective run that also elaborates another declaration
because its requests would be included in the same profile. The
SortedVec row comes from a full uncached check because its extra tactic
imports [bypass selective checking](../../issues/tactic-only-imports.md).
A full profile has no module names on request spans, so that cell is
unavailable. A zero elsewhere means no profiled tactic host requests.
Built-in induction, rewriting and arithmetic still cost work.
The last two columns count requests to split (`Branches` and `Cases`)
and to restore a checkpoint (`Restore`). A single split can expose
several arms, and a restore can discard a speculative proof.

The first two columns below used the same release binary. The discovery
column uses the compiler with forward tactics. Include the registration
itself when charging one-time costs.

| Declaration | T10 evaluation steps | Manual contract | Discovery |
|---|---:|---:|---:|
| Lookup loop | 232,616 | 29,506 | 76,963 |
| Insertion probe loop | 312,405 | 76,868 | 112,586 |
| `ProbeScan` | — | 15 | 15 |
| `probe_scan_spec` | — | 81,884 | 81,884 |
| `scan_contract` | — | — | 8,653 |
| `extend_prefix` | — | 54 | 54 |
| **Total** | **545,021** | **188,327** | **280,155** |

Both loops still have four induction arms. The manual proofs had zero
profiled requests. Discovery uses 340 for lookup and 330 for insertion.
In each loop there are zero additional splits and six restores, one per
matched premise. That extra work buys inference at all six call sites.
Fresh insertion and removal retain their T10 counts of 6,658 and
3,249 requests with six and zero splits respectively. Commit insertion
has no profiled requests but uses 8,957,339 evaluation steps. That makes
its guard reasoning a particularly valuable next benchmark.

Read declaration body, kernel gate and total times separately. Use
evaluation steps as a work counter. Charge shared declarations once
when assessing the pair. Keep raw timing samples local and use
[`scripts/perf ab`](../../perf/README.md) for speed claims. Future
automation should also report generated proof size and the number of
candidate rules and branches explored. Evaluation steps do not measure
either. The scaling test below bounds requests as unrelated locals grow.
It leaves the cost of processing the snapshot itself visible to profiling.

## Lookup as a worked example

The invariant in the theorem statement already identifies the probe
group, bounds the step, records that the result still holds the sentinel
and excludes the key at every earlier step. Functional induction on
`swiss_find_slot::run` exposes four paths.

| Path | Evidence the program supplies | Mathematical step |
|---|---|---|
| Hit | The scanner result is below capacity | Return the certified lane and key |
| Miss and EMPTY | No key in this group, an empty lane here | `absent_of_empty_stop` excludes a later match by probe closure |
| Miss and no EMPTY | No key in this group, the counter can advance | `probe_advance_next` establishes the next group and exact increment. Extend the prefix and apply induction |
| Exhausted | The guard failed | Every group occurs in the visited prefix by `probe_group_surjective` |

Before this experiment both loops repeated the same seven-line miss
argument on their stop and advance paths. Both also expanded the evidence
behind the hit. The two bodies had 100 local bindings and 40 explicit
`omega` calls. They now have 33 and 5 respectively.

### Checked building blocks

* `probe_scan_spec(v, h_g)` interprets the concrete scanner call at the
  logical probe index. Its `ProbeScan` result makes a hit sufficient to
  finish lookup. A miss gives a quantified fact about one group. The
  empty mask is equivalent to an empty lane. An empty lane implies
  availability in one direction only.
* [`extend_prefix`](../../lib/std/core/loop.hthr) takes an exact increment
  `next = n + 1`, a proof of `P(i)` for all `i < n`, and a proof of
  `P(n)`. Heather infers the predicate. A word increment must supply
  its no-wrap proof. The same rule extends both absence of a key and
  absence of an empty group.
* `next_res_valid` summarizes the nested conditionals selecting an
  insertion candidate. Use its unconditional preservation result while
  advancing and the stronger result when an available lane is known.
  Neither outer proof has to split on whether an earlier candidate exists.

The [loop tests](../../lib/_tests/std/core/loop_tests.hthr) exercise a
second predicate in scope and reject evidence about the wrong index.
The [SwissTable tests](../../lib/_tests/std/data/swiss_defaults_tests.hthr)
prove that a word full of tombstones has an available lane and no empty
lane. A future driver must leave the empty premise outstanding if given
only availability. Another negative test should drop the room premise
from commit insertion and expose the possible refusal.

## Discovering a contract from a guard

A [contract rule](../../lib/std/tactic/solver_contract.hthr) names the
operation to recognize and the theorem to instantiate. Its declaration
contains no argument positions, projection names or premise recipes.

```heather
register def scan_contract: ContractRule = ContractRule(name_of(swiss_scan_group), name_of(probe_scan_spec));
```

The hit arm of lookup is now `True::True => by outcome()`. On the
advance path, `extend_prefix(adv.left, h_prev, by outcome())` uses the
same theorem with the negative guard. Where more than one field is
needed, `let scan = by contract();` retains the entire record. If two
calls are visible, use `by contract_at(test)` to choose the guard.

1. Read the scoped locals in one depth-two snapshot (512 nodes).
   Recognize an operation directly inside a test, including under one
   negation. For an implication, open the codomain of a candidate to
   verify that it ends in falsity. Refuse multiple calls or registrations.
2. Open the chosen theorem (at most 16 binders). Its conclusion must
   expose the operation once. Match the whole call, including the tag,
   key and capacity. This uses the same typed call pattern as write laws.
3. Solve the remaining premises from locals in order. Preselect by
   equality or global head where visible. Compare each candidate with
   tentative assignments rolled back. Require a unique match before
   applying it. Here `SwissValid` fixes the dimensions and the group
   equation fixes the step. No combinations of proofs are enumerated.
4. For `outcome()`, apply the unique field whose first argument accepts
   the guard. A forward `by` can synthesize the type of this term.
   An expected result, when present, is checked normally. The default
   request bound is 256 per invocation.

The [generic tests](../../lib/_tests/std/tactic/contract_tests.hthr)
exercise both guard polarities, conflicting steps, distinct registrations,
repeated arguments, ambiguous fields and explicit selection. With 5 or 29
locals, the same simple contract fits in 32 requests. A [SwissTable
client](../../lib/_tests/std/data/swiss_contract_tests.hthr) rejects
another key's probe equation and another key's tag. A different step
with its own valid equation can establish a contract for that step.
The inferred type records which step the proof is about.

## Next experiments

A successful driver should eventually allow a proof as short as
`by verify_loop()` when all its mathematical ingredients are available.

1. **Interpret the rest of a path.** The scanner guard already selects a
   field. Next connect EMPTY and availability to the other branch facts.
   Derive facts only as demanded by a conclusion or invariant. Reuse a
   plan across sibling arms and instantiate it in each arm's scope.
   Never reuse evidence containing another arm's binders.
2. **Compare the required and prior invariants.** Observe which
   parameters changed. Carry fixed facts, apply exact advancement,
   extend quantified prefixes and use local arithmetic on the remaining
   bounds. Keep the candidate update abstract. The target is four outer
   paths per probe loop regardless of nested candidate decisions.
3. **Compose across calls.** In commit insertion, inspect
   `ProbeInsertSpec.cases` before reducing implementation guards. The
   valid candidate bound and the room premise eliminate refusal. Split
   the remaining slot classification only when the empty count depends
   on it. The three reachable results are update, tombstone reuse and
   empty-slot insertion.
4. **Test transfer.** Keep binary search as an independent case. Moving
   a bound by half an interval needs sorted monotonicity. The same
   driver should accept that theorem and re-establish the remaining
   interval and fuel obligations without SwissTable knowledge.

Build these operations in Heather on the [existing scoped queries and
planning APIs](compositional-automation.md#planning-from-one-snapshot).
Give each a bounded set of candidates and a checked result. A missing or
ambiguous contract should report the call, branch and outstanding
premise. Keep explicit theorem application available. A proof author
should be able to supply one missing reason and resume automation there.
