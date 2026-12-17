# Automating algorithm proofs

**The benchmark is a complete correctness theorem.** A programmer should
describe the operation, the invariant and the mathematical reasons each
outcome is correct. Heather should recover how to apply those reasons from
the program. Writing a reusable theorem should do most of the work of
teaching the automation.

The first experiment uses [SwissTable](../../lib/std/data/swiss_table.hthr).
Both probe loops and SortedVec binary search now use
[`by verify_loop()`](#verifying-a-loop).
The longer-term test is a verified compiler pass. A traversal that maintains
an environment and a semantic relation needs many of the same operations.

## Scoreboard

Run [scripts/bench-proofs](../../scripts/bench-proofs) from a checkout with
the T10 commit `d97719583` in its history. The initial goals are targets
for development. They do not gate CI.

| Theorem | T10 | Current | Goal | What it tests |
|---|---:|---:|---:|---|
| `swiss_find_slot_run_spec` | 63 | 1 | 10 | Interpret scan outcomes, extend a visited prefix |
| `swiss_probe_insert_run_spec` | 83 | 1 | 15 | Preserve a candidate and two independent prefixes |
| `swiss_commit_insert_spec` | 85 | 27 | 15 | Evaluate guards from a prior call's postcondition |
| `swiss_insert_fresh_valid` | 69 | 35 | 15 | Compose writes, observations, membership and counters |
| `swiss_remove_present_valid` | 85 | 37 | 15 | Preserve the probe invariant across conditional deletion |
| [`bsearch_fuel_spec`](../../lib/std/data/sorted_vec.hthr) | 41 | 1 | 10 | Transfer to a shrinking interval and sortedness |
| **Body lines** | **426** | **102** | **80** | |

The original estimate of roughly 440 lines included some signatures and
comments. Count nonblank code lines inside each outer pair of braces.
Track compact character counts too so putting more code on one line is
visible. The script checks the six statements, the SwissTable owned
functions and the binary search implementation against the baseline,
ignoring whitespace and line comments. Review changes to predicates and
their dependencies separately.

The first pass extracted a scan contract and a prefix lemma. The second
pass added discovery of that contract on each path. Together they save 79 body
lines and add 38 SwissTable lines (including the import and registration)
and 8 general loop lines. The [commit proof](#following-a-known-path)
saves another 58 body lines and adds 29 SwissTable lines including the
import. [Automatic evidence selection](#automatic-path-evidence) adds three
registrations. [Coordinate derivation](#deriving-coordinates) adds an
import and a registration. The transfer to `swiss_remove_spec` saves 17
lines outside the six proofs. [Elementary reasoning](#scheduling-elementary-proofs)
saves 61 more lines at the cost of one import. [Inferring premises](#inferring-premises)
saved ten more body lines and added ten lines of counting laws.
[Inferring counter updates](#inferring-counter-updates) removes those laws
and saves another eleven body lines. [Sharing a write decision](#sharing-a-write-decision)
adds one body line and two lines of registration and defaults.
[Return inference](#inferring-return-equations) and
[branch steps](#advancing-an-invariant-in-one-branch) remove sixteen body
lines and add two lines of registration and imports.
[Loop verification](#verifying-a-loop) saves another 90 body lines and
adds 33 lines of lemmas, registrations and imports.
**Net saving is 223 code lines** across the three benchmark modules,
206 before counting the transfer. General tactics, the host API and
tests are outside that count. The script charges every
change outside the six bodies in those files, including unrelated edits.

### Running the checks

```sh
scripts/bench-proofs
scripts/bench-proofs --loops
cargo build --release -p heather-cli
scripts/bench-proofs --measure --loops
scripts/bench-proofs --measure --paths
scripts/bench-proofs --measure --validity
scripts/bench-proofs --measure --scanner
scripts/bench-proofs --measure
```

The first two commands need only Git and Python. The second compares
the two probes and both binary searches with their versions before
loop automation. It checks that the programs and the four theorem
statements match. The six-proof T10 comparison keeps its original base.

Measurement runs uncached
checks with `--deny-axioms`, one kernel worker and `--timings`. It collects
each declaration by module and item name in the first check that covers
it, including imported helpers. It rejects a duplicate row in that check
or a declaration missing from all checks. This works even when extra tactic imports
[bypass selective checking](../../issues/tactic-only-imports.md).
Requests count calls to the tactic host during that declaration, excluding
generators. Built-in induction, rewriting and arithmetic still cost work.
The last two columns count requests to split (`Branches` and `Cases`)
and to restore a checkpoint (`Restore`). A single split can expose
several arms, and a restore can discard a speculative proof.

### Early contract experiment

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
At this stage fresh insertion and removal validity used 6,656 and 3,245 requests
with six and zero splits respectively. Sharing the snapshot scope for
record projections saved two and four goal queries.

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
`omega` calls. The first contract version had 33 and 3 respectively.
The current proof bodies have no explicit bindings or arithmetic calls.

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
lane. The loop tactic therefore leaves the empty premise outstanding if
given only availability. The [commit tests](../../lib/_tests/std/data/swiss_table_tests.hthr)
cover a different distinction. A valid candidate can still lead to refusal
when only one empty slot remains.

## Discovering a contract from a guard

A [contract rule](../../lib/std/tactic/solver_contract.hthr) names the
operation to recognize and the theorem to instantiate. Its declaration
contains no argument positions, projection names or premise recipes.

```heather
register def scan_contract: ContractRule = ContractRule(name_of(swiss_scan_group), name_of(probe_scan_spec));
```

With explicit induction, the hit arm of lookup can be written
`True::True => by outcome()`. On the advance path,
`extend_prefix(adv.left, h_prev, by outcome())` uses the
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

## Following a known path

The probe postcondition already partitions the input to
`swiss_commit_insert`. An existing key implies an in-place update. A miss
gives a candidate below capacity after subtracting the tag offset, a proof
of absence and a witness for the selected group's first available lane.
Absence rules out the first disjunct of `room`, so at least two empty
slots remain.

The explicit [path tactic](../../lib/std/tactic/solver_path.hthr) takes
evidence in order and returns one equation for the entire call. At
`d04d65404` the two branches supplied these lists under `rewrite`.

```heather
rewrite by follow_path(call, [hit, index]);
rewrite by follow_path(call, [past, va.lt_cap, index, dm.left, dm.right, code.writes]);
```

1. Unfold the call once. For a bound, read the operands of the current
   unsigned comparison and check which direction the supplied proof
   establishes. A domain can supply a different reader with `guard :=`.
2. For an equation, abstract its left side from the remaining expression.
   A guard may have a definitionally equal spelling in the program.
   Coordinate rewrites use the written term. Replace the flat index
   before introducing group and lane witnesses whose types mention it.
3. Apply the abstraction to the right side and reduce the resulting
   application and selected match. Compose these steps with `path_step`,
   an ordinary congruence and transitivity proof. An unused equation or
   unresolved outer match fails. The default budget is 128 requests.

The fresh path uses `fresh_commit` to classify the old byte once. Both
codes permit writing and increase length. Only EMPTY decreases the
reserve. The SWAR theorem fixes the implicit mask and byte, and both
cases share one call to `swiss_insert_fresh_valid`.

| Declaration | Steps before (`a5b206967`) | Ordered steps | Ordered requests |
|---|---:|---:|---:|
| `swiss_commit_insert_spec` | 8,957,339 | 185,695 | 101 |
| `FreshCommit` and `FreshCommit::remaining` | — | 36 | 0 |
| `fresh_commit` | — | 36,275 | 0 |
| `path_step` | — | 0 | 0 |
| **Commit including helpers** | **8,957,339** | **222,006** | **101** |
| Transfer to `swiss_remove_spec` | 12,380,955 | 118,545 | 219 |

Both proofs use zero tactic splits and zero restores. Counts cover the
whole declaration, including defaults. The removal proof fell from 36
to 25 lines. Its signature is checked separately from the original six.
It calls `swiss_remove_present_valid`, which remains a benchmark in its
own right. [Generic tests](../../lib/_tests/std/tactic/solver_path_tests.hthr)
cover a second comparison tree, wrong operands, unused equations and budgets.
[Without a reserve proof](../../lib/_tests/std/data/swiss_contract_tests.hthr)
the tactic stops at the write guard. On a concrete full table, inserting a
fresh key returns code 3 with both arrays unchanged.

## Automatic path evidence

Each branch now names only the call. The two insertion branches use
the first line below and the two removal branches use the second.

```heather
rewrite by auto_path(call);
rewrite by auto_path(swiss_remove(ctrl, slots, key));
```

The [selector](../../lib/std/tactic/solver_auto_path.hthr) reads local
facts, pairs of equations and immediate fields of opted-in records.
For example, this registration exposes the candidate's capacity bound.

```heather
register def candidate_path: PathSource = PathSource(name_of(ValidAvailSlot));
```

`FreshCommit` supplies the write decision and `SwissGeom` supplies the
nonzero group count. The removal miss already says the returned slot
equals capacity, which decides the strict comparison directly. These
facts eliminate four local bindings in removal. At this stage insertion
still took 30 lines. Its author no longer orders proofs around the program's
tests. Across both theorems, four lists containing 14 entries disappear.

1. Match the current guard against Boolean equations and compare both
   operands of word tests in a shared snapshot. A strict bound, reversed
   non-strict bound or equality can decide unsigned less-than. Equality
   and disequality decide word equality. If there is no direct match,
   either word comparison also accepts equality in the opposite direction.
   The [slot reader](../../lib/lang/lexer/lexer_slot_values.hthr) uses
   `n = limit` to decide both `limit < n` and `n == limit` at the final
   decimal digit. Reject competing matches at the chosen priority.
   If the entire guard lacks a fact, descend up to eight levels into
   `!`, `&&` and `||` in evaluation order. A false left conjunct or a
   true left disjunct finishes the guard immediately. An unknown left
   operand leaves it unresolved. The [numeral reader](../../lib/lang/lexer/lexer_numeral_values.hthr)
   uses this to skip separators while folding exponent digits.
2. Once no direct guard matches, collect coordinate equations whose
   left sides occur in the remaining expression. Order them as simultaneous
   substitutions. Given `y = x` and `x = z`, rewrite the original `x`
   first so the result of rewriting `x + y` is `z + x`. Dependencies
   include witness types. This puts the flat index ahead of the group
   and lane in insertion. Reject duplicate left sides and cycles.
3. Check each rewrite with the same `path_advance` as `follow_path`.
   Resume guard selection. Only try definitional equality for aliases
   once the coordinates are in place, to avoid unfolding the packed
   byte test prematurely. An unresolved guard still fails.

The default budget is 256 requests, 16 driver iterations and one batch
of up to eight coordinates. There is no search over orders or branches.
The generic tests reverse the input order, exercise competing records
and fit eight irrelevant bounds plus the decisive bound into 32 requests.
The SwissTable tests withhold the reserve proof or supply geometry for a
different table. Both must fail at the unsupported guard.

| Declaration | Ordered steps | Automatic steps | Ordered requests | Automatic requests |
|---|---:|---:|---:|---:|
| `swiss_commit_insert_spec` | 185,695 | 160,275 | 101 | 150 |
| `FreshCommit`, its projection and `fresh_commit` | 36,311 | 36,311 | 0 | 0 |
| `candidate_path` and `fresh_path` | — | 15,439 | 0 | 0 |
| `swiss_remove_spec` | 118,545 | 45,356 | 219 | 284 |
| `geometry_path` and `path_at_limit` | — | 6,679 | 0 | 0 |
| **Both, including helpers** | **340,551** | **264,060** | **320** | **434** |

Both versions take zero tactic splits and zero restores. Discovery adds
requests for inspection and dependency checks. Most of the reduction in
evaluation steps comes from removal, where the proof can use the sentinel
equation directly. At this stage the two validity theorems called from these paths
cost 3,990,441 and 2,033,222 steps respectively.

## Checking all returns

A scanner can leave the path to an argument slot on its very first byte.
How can we prove that it never returns to that path? Following the exact
route of a comment, string or numeral through the scanner would require
facts about every later byte. The useful claim is smaller. Every
possible transition from the remaining states stays outside the slot
path. Check it once and use induction over the input.

[all_returns](../../lib/std/tactic/solver_returns.hthr) proves such
claims for a unary Boolean predicate. Here `ne` and `hi` rule out the
only bad return. The remaining test can go either way.

```heather
fn small(x: u64) → Bool { x.unsigned_lt_bit(5) }
fn classify(x, y: u64) → u64 {
    if x.eq_bit(99) || x.unsigned_lt_bit(y) { 98 } else if y.eq_bit(10) { 1 } else { 2 }
}
theorem excluded(x, y: u64, ne: x ≠ 99, hi: y <= x): small(classify(x, y)) = True {
    by all_returns()
}
```

The tactic shares guard selection with `auto_path`. For a known guard,
`return_known` uses the equation to select one arm. For an unknown
guard, `return_both` combines independent proofs of the two results.
No test becomes a new hypothesis. A result can compute, use a local
proof for that predicate and argument, or unfold a call within the
depth budget. A reachable or unresolved bad result fails the proof.
The [tests](../../lib/_tests/std/tactic/solver_returns_tests.hthr)
include the same theorem with `hi` omitted.

In [slot_other_family](../../lib/lang/lexer/lexer_slot_states.hthr),
`depth := 2` opens the dispatcher and the selected family bodies.
The invariant distinguishes a live acceptance from a failure because
one failure code occupies the same bits as the slot kind. Once the
proof excludes rival prefixes, [slot_cut_inverse](../../lib/lang/lexer/lexer_slot_inversion.hthr)
splits the subscript run, invokes the forward theorem and equates
the two answers of the same deterministic function. That recovers
the exact suffix even when the scanner read past the last acceptance.

| Declaration | Evaluation steps | Requests | Splits | Restores |
|---|---:|---:|---:|---:|
| `slot_other_family` | 1,710,811 | 9,163 | 0 | 0 |
| `slot_start_cases` | 260,193 | 1,052 | 0 | 0 |
| `slot_clear_next` | 212,904 | 79 | 0 | 0 |
| `slot_not_dot` | 16,480 | 63 | 0 | 0 |

Run `scripts/bench-proofs --measure --scanner` to repeat the measurement.
The tactic requested no branch splits. The shared theorems still prove
their claims by ordinary case analysis.

## Building spellings from guards

For a numeral the result alone often says too little. A transition from
a decimal run to another decimal run needs proof that the byte was a
digit. The scanner already tested it. Pass that evidence to the syntax
constructor and keep moving.

[return_chain](../../lib/std/tactic/solver_return_chain.hthr) does that
for a type-valued postcondition on the final argument of a call. For
example, these are the only two live continuations after an underscore
in a decimal integer.

```heather
DecSep(d, u) => by return_chain([
    λ h => active(DecRun(Separated(d, u, b, h))),
    λ h => active(IntegralMark(WithE(d, Under(u), Marker(b, h))))
]),
```

The first handler gets the successful decimal digit test. The second
gets the case-insensitive `e` test. Each constructs a prefix with the
required next state and exactly one extra byte. Reordering those
handlers would give a constructor the wrong proof. The kernel checks
both the guard type and the resulting state.

The tactic unfolds the call, selects constant guards by conversion,
and follows the `else` arms in order. Each unknown guard consumes one
handler for its `then` arm unless that postcondition reduces to `True`.
In this proof the inert results include failures and dead transitions.
A final unconditional result needs a proof if its postcondition is
still open. This procedure does no search over handler assignments.
A handler sees its own positive guard. If a branch needs a preceding
negative guard too, expose that decision explicitly, as in
[advance_width](../../lib/lang/lexer/lexer_numeral_steps.hthr).

[longest_spelling](../../lib/lang/lexer/lexer_spelling.hthr) lifts the
first byte, extension and acceptance proofs to a whole token. Prefixes
store consumed bytes backwards so extension is a single `Cons`. The
last acceptance carries its own spelling and suffix. In `0xff.f`, the
scanner reads beyond the integer but gives back `.f`. In `0xff.fP+1_0`,
the decimal exponent completes a scaled hexadecimal token. The
[reader proofs](../../lib/lang/lexer/lexer_numeral_composition.hthr)
then use the recovered bytes to check the radix probe and obtain the
exponent loop's digit precondition.

The scanner benchmark also measures the following numeral proofs.
`advance_number` dispatches over 33 prefix constructors, with two
cases factored out. The source-level match is explicit. The tactic
issues no split or restore requests.

| Declaration | Evaluation steps | Requests | Splits | Restores |
|---|---:|---:|---:|---:|
| `before_numbers` | 261,608 | 1,650 | 0 | 0 |
| `after_numbers` | 796,256 | 4,465 | 0 | 0 |
| `advance_zero` | 113,747 | 197 | 0 | 0 |
| `advance_width` | 27,404 | 33 | 0 | 0 |
| `advance_number` | 2,789,932 | 4,392 | 0 | 0 |
| `first_mid` | 73,739 | 159 | 0 | 0 |
| `first_cases` | 195,725 | 700 | 0 | 0 |

## Deriving coordinates

The probe returns a flat slot. The program shifts and masks that word to
read a group and a lane. The contract gives the same position as
`slot.toNat() = 8 * g + lane`. One theorem already connects those
representations. Register it once for both consumers.

```heather
import solver_coordinate::{CoordinateRule};
register def slot_coordinates: CoordinateRule = CoordinateRule(name_of(slot_div8_mod8));
```

The [coordinate tactic](../../lib/std/tactic/solver_coordinate.hthr)
reads the theorem's first equation premise as a pattern. Matching it
against a local equation must determine every earlier parameter.
Specializing the conclusion reveals two candidate rewrites.

```heather
(slot >> 3).toNat() = g ∧ (slot & 7) = BitVec::ofNat(lane)
```

For each left side, skip an already supplied equation and check whether
the remaining program actually uses that expression. This matters on the
insertion hit, which uses only the flat index. It also avoids requiring
the lane bound for an unrelated slot. If either output is needed, solve
the theorem's remaining premises in order. Insertion supplies `lane < 8`
through the conjunction from `swar_match_avail_ctz_lane`. Removal supplies
it through `HasKeyAt.lane_lt`, already registered for write evidence.
An exact local takes precedence over projected evidence. A missing premise
or competing matches at the selected priority stop the tactic.

Project the needed equations from one application and include them in
the same dependency ordering as explicit equations. Derived equations
never trigger another rule. The tactic accepts up to eleven parameters
before the equation and four premises after it. Tests also exercise
ordinary pair projections, either output in isolation, a wrong slot,
a wrong bound and competing registrations.

| Declaration | Steps with supplied coordinates | Steps with derived coordinates | Requests before | Requests after |
|---|---:|---:|---:|---:|
| `swiss_commit_insert_spec` | 160,275 | 158,888 | 150 | 214 |
| `swiss_remove_spec` | 45,356 | 45,888 | 284 | 351 |
| Existing helpers and registrations | 58,429 | 58,429 | 0 | 0 |
| `slot_coordinates` | — | 7,212 | 0 | 0 |
| **Evaluation steps and requests** | **264,060** | **270,417** | **434** | **565** |

Insertion went from 30 to 27 lines and removal from 21 to 19. Neither
body calls `slot_div8_mod8` explicitly. The two bodies together use 855
fewer evaluation steps. Charging the registration once adds 6,357 steps
overall (2.4%). Both proofs still use zero tactic splits and restores.

## Elementary proof operations

**What changes if we keep the mathematical lemmas fixed and change the
order of proof operations?** This study used temporary copies of
`swiss_insert_fresh_valid` and `swiss_remove_present_valid`. The control is the version
before [automatic scheduling](#scheduling-elementary-proofs). The experiments used
the release CLI, one kernel worker, `--deny-axioms` and a warm cache.
Each complete proof and each added helper was measured separately with
`--only` and `--timings`, checking that exactly one declaration elaborated.
The control copies reproduced the evaluation steps and requests of the
original declarations.

### What the source does

The rows partition the two original bodies. Count code lines including inner braces
and local type annotations as in the scoreboard. The names identify the
start of each region in the original proofs.

| Fresh insertion | Lines | Work |
|---|---:|---|
| `ng` through `cw` | 14 | Name expressions, project lengths, bound indices, establish facts about the hash and write |
| `old_b` through `written` | 7 | Split availability, compare literal bytes, rule out FULL, read back the key |
| `len2_eq` | 11 | Exclude overflow, classify two bytes, combine a count equation with the old invariant |
| `emp2_pair` | 20 | Split the same availability proof, apply the corresponding update, construct two arithmetic results |
| `emp_mono` and `tag_here` | 6 | Exclude a new empty lane, substitute the two write equations |
| `probe_here` | 9 | Use probe injectivity and the old prefix to exclude earlier empty groups |
| `valid_ctrl` and result | 2 | Apply a validity lemma and invoke three proof defaults |
| **Total** | **69** | |

| Present removal | Lines | Work |
|---|---:|---|
| `ng` through `ctrl2` | 13 | Project evidence, construct membership, name expressions |
| `tag_ff` through `tag_ge_80` | 12 | Split one Boolean three times, reduce literals, choose sum constructors |
| `cw` through `len1_nat` | 8 | Classify bytes, project a delta, prove length positive before subtracting |
| `next_len_eq` and `len2_eq` | 7 | Split the same Boolean, rewrite, add equalities |
| `next_emp` through `emp2_pair` | 25 | Exclude overflow, split it again, propagate the tag equality, construct two arithmetic results |
| `emp_mono` | 8 | Derive a nonzero mask by contradiction, then use the lane theorem |
| `vacant` through `valid_ctrl` | 3 | Establish local write facts |
| `RemoveResultSpec` | 9 | Transport a witness backwards, use uniqueness, finish the length implications and invoke defaults |
| **Total** | **85** | |

### Separate proof size from checking work

| Trial | Insert lines | Remove lines | Insert steps | Remove steps | Extra helper steps | Total steps | Requests |
|---|---:|---:|---:|---:|---:|---:|---:|
| Control | 69 | 85 | 3,990,441 | 2,033,222 | 0 | 6,023,663 | 9,901 |
| Change two arithmetic calls | 69 | 85 | 1,689,986 | 636,393 | 0 | 2,326,379 | 9,347 |
| Share decisions, construct results by hand | 65 | 65 | 3,991,551 | 2,106,615 | 0 | 6,098,166 | 9,762 |
| Share decisions, restrict context and use elementary arithmetic | 65 | 63 | 1,682,393 | 735,438 | 581 | 2,418,412 | 9,792 |

Two `bv_omega` invocations account for a **61.4%** reduction when
replaced in isolation. Insertion already has `0x80 <= old_b` when it
must refute `old_b < 0x80`. Changing the body of `old_not_full` to
`λ _ => omega` suffices. Removal already has `old_b < 0x80`. To refute
equality, first put it in the same representation as the inequality.

```heather
let be_old = byte_is_empty_of_ne(old_b, λ e => {
    let eq = cong_fn(λ (b: u64) => b.toNat(), e);
    omega
});
```

Just replacing every `bv_omega` with `omega` failed in both proofs.
As a control, applying the order implications directly via
`Nat::lt_irrefl`, `Nat::lt_of_lt_of_le` and `Nat::ne_of_lt` cost 2,320,675
steps including two small lemmas. These counts measure evaluation work,
not elapsed time. The small change in request count misses most of it.

Sharing decisions saves source even when it costs more to check. On
insertion, match `h_avail` once to prove the conjunction below. Substitute
the byte literal **before** comparing it. In the EMPTY arm the last two
fields are already `h_emp_upd.left(e)`. In the DELETED arm rewrite by
`h_emp_upd.right(d)` and use `And(refl, v.empties_pos)`.

```heather
0x80 <= old_b ∧ new_empties.toNat() + byte_is_empty(old_b) = empties_u.toNat() ∧
    0 < new_empties.toNat()
```

On removal, move the proof of non-wrapping addition (`e1_nat`) before
the split. Collect five results controlled by the same Boolean. Keep the
table and the proof of its invariant out of the leaf tactic's local list.
This four-line experiment helper is charged separately in the last row.

```heather
fn bare(t: Tac<Expr>) → Tac<Expr> {
    let g <- goal();
    focus(GoalInfo(g.target, []), t)
}

let facts: ((tag & 0xff) = tag ∧ ValidCtrlByte(tag & 0xff) ∧ 0x80 <= tag ∧
    remove_next_len(len_u, code) = len_u - 1 ∧
    next_emp.toNat() = empties_u.toNat() + byte_is_empty(tag)) =
    by cases_on(emp.eq_bit(0), bare(cs_grind_with([], [e1_nat])));
```

The branch reasoning uses one tactical case split and 1,041 requests.
The table count equations are consumed after the split. Both full proofs
still need the original mathematical facts, including overflow bounds,
probe injectivity, the mask-to-lane theorem and key uniqueness. Neither
proof needs an explicit `bv_omega` in this variant. The two bodies shrink
from 154 to 128 lines, or 132 including the helper.

### What should split first?

Three smaller controls isolate effects that are easy to conflate.

* **Branch and reduce.** For a symbolic Boolean `b`, use the tag and code
  above with `b` in place of `emp.eq_bit(0)`. Test the first four goals
  separately and use `byte_is_empty(tag) = (if code.eq_bit(2) { 1 } else { 0 })`
  as the fifth. `cs_grind()` solved four, missing validity.
  `cases_on(b, cs_grind())` solved all five. The fifth fell from 505,036
  evaluation steps to 2,515.
* **Limit the context.** Put those five small goals together just after
  `ctrl2` in the removal context. Direct `cs_grind()` hit the 10,000
  request cap. Splitting on `emp.eq_bit(0)` first took 9,686 requests.
  With the same split and `bare(cs_grind())` it took 738. This control
  needs no overflow premise. The final proof above does.
* **Separate independent decisions.** Conjoin six equations of the form
  `(t & 0xff) = t` where each `t` chooses one of two small `u64` literals.
  With six different Boolean parameters, `split_all(reflexivity())` hit
  10,000 requests. `split_step(32, reflexivity())` constructed the
  conjunction first, took six case splits and finished in 392 requests.
  With one Boolean shared by all six equations the two orders took 354
  and 392 requests respectively. Splitting once paid off only for the
  shared decision in this comparison.

A separate `heather probe` run tried `refl,omega,bv_omega,simp,grind,cs_grind`
on the originals (minimum two lines, depth three, 4,000 ms and 8,000
requests per attempt). It reported only two direct replacements saving
seven lines. Seventeen other targets hit a budget in at least one attempt.
These overlap with each other. They give no lower bound on the amount of
mathematics required. A [scope error under cases](../../issues/grind-inside-cases-scope.md)
also affects the composition of `cases_on` with `grind()`.

## Scheduling elementary proofs

The [Heather implementation](../../lib/std/tactic/solver_elementary.hthr)
uses no table-specific rules. It keeps the field types of a conjunction
or nondependent record in one scope. A snapshot indexes the visible
Boolean tests in those types. For each field, reduce constant matches
and pick the first unresolved test, visiting a scrutinee before the
conditional that uses it. Put all fields with the same test into a
temporary conjunction. Split once for that conjunction, solve its arms
recursively, then project the proofs back into their original positions.
Fields without a test go directly to the leaf solver.

In the first [removal](../../lib/std/data/swiss_table.hthr) trial, the programmer stated
the five results together. The tactic discovers that the code, tag and
next empty count all depend on one decision. It reduces the second
comparison on the resulting code, constructs a proof of the appropriate
disjunct of `ValidCtrlByte` and uses the existing non-wrapping addition
equation. The programmer still supplies the bound that proves that equation.

In insertion, the decision is a local disjunction. The tactic recognizes
a pair of implications whose premises unfold to equations about the same
operand in the goal. It needs one matching disjunction in the same order.
It splits that evidence, substitutes the selected equation, then uses
the matching implication. The old positivity bound comes from
`elementary(hints := [v.empties_pos])`. Dropping that fact in the
[small example](../../lib/_tests/std/tactic/solver_elementary_tests.hthr)
leaves `0 < z` as the unsolved obligation. This first version handles
one such evidence split at the root. It rejects competing sources.

| Complete proof | Lines before → after | Compact characters | Evaluation steps | Requests | Splits | Restores |
|---|---:|---:|---:|---:|---:|---:|
| Fresh insertion | 69 → 42 | 2,347 → 1,991 | 3,990,441 → 2,052,416 | 6,656 → 6,391 | 6 → 8 | 145 → 147 |
| Present removal | 85 → 51 | 2,916 → 2,116 | 2,033,222 → 1,391,490 | 3,245 → 3,569 | 0 → 2 | 37 → 57 |

The two proofs together take 3,443,906 evaluation steps, down 42.8%.
The arithmetic-only control above still takes fewer steps. Requests rose
by 59 across both proofs. A profile shows two executions at each main
`elementary` call site during elaboration, each making one split. The six
other insertion splits are in `preserve()`. The old manual case analyses
were outside the tactic request counter.

| Checked scheduling test | Splits | Requests | Restores |
|---|---:|---:|---:|
| Six independent Boolean choices | 6 | 171 | 0 |
| Six equations sharing a Boolean | 1 | 178 | 0 |
| Two interleaved pairs and an independent bound in a record | 2 | 120 | 0 |
| Two local alternatives with paired implications | 1 | 99 | 0 |

The tests check split counts on the request stream. Both six-field
proofs have a 250-request ceiling. These examples measure independent
fields. Several independent tests within a single indivisible relation
can still multiply the branches. The driver limits decision depth to
eight and defaults to 3,000 requests. The arithmetic backend still sees
the ambient context.

## Inferring premises

The [two entry points](../../lib/std/tactic/solver_elementary.hthr) work
without an expected type. Pass the consumers partially applied to their
data. The planner reads the remaining nondependent arguments, schedules
the resulting claims together, and stops at the next dependent argument.
`premises` returns the proofs in order. `discharge` applies each consumer
to its proofs and returns the results in order. A single result is returned
directly. Multiple results form a right-nested conjunction.

An earlier removal proof used the following two consumers for the mask equation, the lower
bound on the tag and validity of the masked byte. The last theorem still
expects a group and an in-bounds proof for that group. Its dependent
group parameter ends the list of premises.

```heather
let validate = valid_ctrl_put_byte(ctrl, g0, l0, tag, v.valid_ctrl, g0_lt_ctrl, l0_lt);
let ⟨tag_ff, tag_ge_80, tag_valid⟩ = by premises([vacant_after_write(ctrl, g0, l0, tag, g0_lt_ctrl, l0_lt), validate]);
```

This supplies the inputs of the `CtrlWrite` defaults. In the first
version, two counting laws also acted as consumers. They took a change
equation, the prior invariant and a new stored value. One required a step
equation and the other also required positivity. The
[next version](#inferring-counter-updates) recovers those obligations
directly from the invariant.

Equations in `using` rewrite the inferred requirements before scheduling.
The resulting proof transports back to the original requirements. After
a split, the arithmetic solver may treat a reducible expression as an
unrelated atom. On failure, the tactic can use an explicit equation in
`hints` whose left side converts to an operand or its immediate argument.
This connects the subtraction theorem to the selected return code.
The caller still proves the bounds for word subtraction and addition.

| Declaration | Body lines | Compact characters | Evaluation steps | Requests | Splits | Restores |
|---|---:|---:|---:|---:|---:|---:|
| Fresh insertion | 42 → 39 | 1,991 → 1,854 | 2,052,416 → 1,903,422 | 6,391 → 6,393 | 8 → 8 | 147 → 147 |
| Present removal | 51 → 44 | 2,116 → 1,984 | 1,391,490 → 1,554,905 | 3,569 → 3,808 | 2 → 3 | 57 → 78 |
| `count_after` and `positive_count_after` | 10 including signatures | 409 | 79 | 0 | 0 | 0 |

Including the helpers, evaluation steps rose from 3,443,906 to 3,458,406
(0.42%) and requests from 9,960 to 10,201. The two bodies save 269
compact characters. Including the helpers costs 140 more characters
than the previous version. The two phases of removal
each split once per execution. The elaborator ran the first phase twice.
The six benchmark statements and executable code remain unchanged.
The write record now spells the old byte as `ctrl_byte_at(ctrl, g, l)`,
the same observation used in slot predicates. This is definitionally
equal to the former expanded spelling.

[Independent tests](../../lib/_tests/std/tactic/solver_elementary_tests.hthr)
check sharing across consumers, separate decisions, residual dependent
functions and a local disjunction. A missing argument, false premise,
invalid rewrite or exhausted budget must fail. Large groups can still
stress elaboration, as recorded in the [resource issue](../../issues/consumer-proof-resources.md).

## Inferring counter updates

The result record opts into arithmetic when it asks for preservation.
For example, the default for insertion supplies two byte classification
laws. The theorem body ends in `InsertResultSpec()`.

```heather
by preserve(derive_fields := balances(laws := [
    name_of(byte_is_empty_of_ne), name_of(byte_is_full_of_lt)]))
```

Consider an old field `n = before` and its new type `actual = after`.
The [planner](../../lib/std/tactic/solver_elementary.hthr) compares
the corresponding fields and looks for one equation

```text
after + lost = before + gained
```

in local evidence or projections from a registered record. It looks
through one level of conjunctions, which exposes both equations in
`CtrlWrite.counts`. The two observations must match structurally.
The invariant can put the stored value on either side. The change
equation can also be reversed. The summands must be in the order
shown. Conflicting matches fail unless the equality is already supplied.

This leaves the smaller goal `actual + lost = n + gained`. Local equations
and the supplied laws can simplify the two contributions. A law must
match the contribution and its premises must already be in scope.
Conversions on stored values, such as the checked word subtraction
equation, can be used after a split. The scheduler groups all the steps
with lower bounds on the new stored values, using the prior bounds as
hints. It proves positivity independently. Equality of counts alone would
permit a zero count. Finally, congruence on the prior field and cancellation
of `lost` give the original target. The kernel checks the constructed
terms. The whole computation shares the request budget of `preserve`.

[Tests](../../lib/_tests/std/tactic/solver_elementary_tests.hthr) use
ordinary natural numbers. A conditional update and its bound need one
split, while two independent updates need two. Wrong increments,
ambiguous changes, missing conditions and false lower bounds are rejected.

| Declaration | Body lines | Compact characters | Evaluation steps | Requests | Splits | Restores |
|---|---:|---:|---:|---:|---:|---:|
| Fresh insertion | 39 → 35 | 1,854 → 1,565 | 1,903,422 → 1,739,614 | 6,393 → 6,300 | 8 → 8 | 147 → 149 |
| Present removal | 44 → 37 | 1,984 → 1,650 | 1,554,905 → 1,948,142 | 3,808 → 4,024 | 3 → 4 | 78 → 87 |
| Two counter laws | 10 → 0 | 409 → 0 | 79 → 0 | 0 | 0 | 0 |

The two proofs and their former helpers fell from 93 to 72 lines.
The scoreboard also counts the cost of the changes to the result
defaults. The pair cost 3,687,756 evaluation steps, up 6.6%
from 3,458,406. Requests rose from 10,201 to 10,324. Insertion got
cheaper. Removal proved the public size guarantee separately and split
once more on the same decision. It still named two consumers explicitly.

## Sharing a write decision

Removal chooses EMPTY or DELETED once. The write needs three facts
about that tag before it can supply the change equations. The new
invariant and public size guarantee then need consequences of the same
choice. We can prove the two stored-value equations alongside the tag
facts if we know the old length is positive before constructing the
write. An occupied lane gives this bound directly. Apply the count law
to a hypothetical write of EMPTY at that lane. The old full count is
one plus a natural number, regardless of the tag the program selects.

The `List::put` registration opts in two consumers with
`prepare := [name_of(vacant_after_write), name_of(valid_ctrl_put_byte)]`.
The [removal proof](../../lib/std/data/swiss_table.hthr) supplies the
write and the two equations that mention the return code.

```heather
have effects = by write_inputs(ctrl2,
    targets := [remove_next_len(len_u, code).toNat() + 1 = len_u.toNat(),
        remove_next_emp(empties_u, code).toNat() = empties_u.toNat() + byte_is_empty(tag)],
    hints := [v.valid_ctrl, e1_nat, len1_nat]);
let ⟨tag_ff, tag_ge_80, tag_valid, len_step, emp_step⟩ = effects;
```

`write_inputs` matches the write in each registered consumer's
conclusion. It skips unrelated consumers, fills the matched arguments
and stops at the first unresolved dependent argument. Exact local or
hint matches supply existing premises. The remaining premises in
registration and argument order, followed by the explicit targets, go
to one scheduler under a 1,500-request budget. The `have` binding keeps
the proof opaque so later projections share the work.

`balances` simplifies the contributions and checks for local proofs of
the resulting steps. It limits conversion checks to equations on the
same left operand, allowing an outer addition such as `actual + 0`.
For the empty count, the step and old positive bound suffice to prove
positivity by arithmetic. Only unsolved obligations need scheduling.
The [tests](../../lib/_tests/std/tactic/solver_elementary_tests.hthr)
check that an independent counter still gets its own split and that
preserving a prepared update needs zero additional splits.

One ambiguity remains. If both the stored step and the observation
change are written as sums on both sides, each can look like a change
equation for the same field. The planner refuses this case. When the
gain is zero, spelling the stored step as `actual + lost = prior` avoids
the ambiguity. Conversion supplies the trailing `+ 0` when needed.

| Declaration | Body lines | Compact characters | Evaluation steps | Requests | Splits | Restores |
|---|---:|---:|---:|---:|---:|---:|
| Fresh insertion | 35 → 35 | 1,565 → 1,565 | 1,739,614 → 1,752,134 | 6,300 → 6,304 | 8 → 8 | 149 → 151 |
| Present removal | 37 → 38 | 1,650 → 1,726 | 1,948,142 → 960,863 | 4,024 → 3,666 | 4 → 1 | 87 → 70 |

The pair fell from 3,687,756 to 2,712,997 evaluation steps (26.4%)
and from 10,324 to 9,970 requests. Insertion pays a small cost to
check for reuse. At this stage removal still spelled out the two equations so the
scheduler can see them before it constructs the write.

## Inferring return equations

Removal now supplies the result type once. A forward `have` has local
evidence but no expected type, so it cannot read the enclosing result.

```heather
have effects = by write_inputs(ctrl2,
    result := (RemoveResultSpec(m, ctrl, slots, len_u, empties_u, key, ctrl2, code): Type),
    hints := [v.valid_ctrl, e1_nat, len1_nat]);
```

The [write registration](../../lib/std/data/swiss_table.hthr) names
`ctrl_count_delta` in `changes` and three byte laws in `classify`.
The theorem now writes the old byte as `ctrl_byte_at(ctrl, g, l)`,
definitionally equal to the previous expression. This gives the
classifier the same term as the local full-lane and nonempty proofs.
[The planner](../../lib/std/tactic/solver_elementary.hthr) matches the
concrete write in a single change equation or a pair. It reads only the
specialized conclusion. At this point the tag premises are still goals.
Projecting the count proof itself would require solving them first.

For each direct result field with a single constructor and a unique
prior instance, the planner compares corresponding equations using the
same observation matcher as `balances`. The change theorem and any
classifier it uses must have their premises available locally or
scheduled as write inputs. The old lane contributes one full byte and
zero empty bytes. The new tag contributes zero full bytes, and its empty
contribution stays symbolic. Dropping trailing zeros recovers the two
equations shown above. They follow the write inputs in field order,
before any explicit `targets`. The scheduler proves them together.
Cancellation during preservation still requires the actual count proof.

[Independent tests](../../lib/_tests/std/tactic/solver_elementary_tests.hthr)
check one split for the write and none for preservation. They also
exercise a reversed law and reject a wrong observation, an unscheduled
premise, competing sources or changes, and an incorrect return value.

The first version of inference took 746 host requests, up from 471
when the equations were supplied. Opening each classifier once per
write, comparing locals and hints in one snapshot per premise, and
sharing the prior-invariant lookup across result fields brought that
to **625 requests** out of 1,500. There is one `Cases` request in all
three versions. A classification pattern can serve several summands.
Each match starts a new application with its own arguments.

These are counts for `write_inputs` alone. The declaration also uses
other tactics. To isolate the call we used the tactic profile at its
byte span in the removal proof with one kernel worker and
`--deny-axioms`.

## Advancing an invariant in one branch

A recursive call can take its invariant as separate premises. In that
case [`advance`](../../lib/std/tactic/solver_transition.hthr) applies a
given induction hypothesis or specialized recursive theorem. It compares
each required type with local types by snapshot identity, then tries
explicit hints and projections of local conjunctions by conversion.
Arithmetic gets the remaining obligations. Each call reads its own
branch and has a 256-request budget. A failure identifies the missing
premise. [Tests](../../lib/_tests/std/tactic/solver_transition_tests.hthr)
cover a fixed prefix, a changed index, an insufficient bound and the
budget.

Before the full loop tactic, the lookup proof carried the sentinel
over and used the two parts of
`probe_advance_next` to supply the exact increment and next group.
Insertion also used the unconditional candidate guarantee from
`next_res_valid`. Both proofs supplied the prefix extensions. The calls
to `advance` took 36 and 56 requests respectively, with no splits.
Binding the miss first keeps the elaborator from running `outcome()`
twice while inferring the hint.

```heather
let miss = by outcome();
by advance(ih, hints := [extend_prefix(adv.left, h_prev, miss)])
```

In [binary search](../../lib/std/data/sorted_vec.hthr), the branch that
moves the lower bound ended in

```heather
by advance(bsearch_fuel_spec(xs, hs, target, f, mid + 1, hi))
```

The upper exclusion carried over. The proof used the branch comparison
and `sorted_mono_le` explicitly for the new lower exclusion.
Both projections of `half2_bounds` joined the existing bounds
and the branch test to prove the interval and fuel obligations. The opposite
branch exchanged the roles of the exclusions. `cs_grind()` handled both
exits. The body fell from 41 to 27
lines, 1,130 to 849 compact characters and 12 to 3 explicit `omega` calls.

In a direct trial on the original statement, both `auto_induct()` and
`auto_induct_with` given `half2_bounds`, `list_nth_of_at_sq` and
`sorted_mono_le` reached the 10,000-request limit. Applying the
recursive theorem with only the smaller fuel also failed to recover
the two interval endpoints from the reduced goal. That motivated keeping
the call intact until functional induction has specialized the hypothesis.

## Verifying a loop

Put the invariant in the theorem's premises. A loop with an arithmetic
invariant needs no registration.

```heather
import nat;
import solver_loop for tactics;

fn drain(n, acc: Nat) → Nat {
    match n {
        Zero => acc,
        Succ(k) => drain(k, acc + 1),
    }
}

theorem drain_bound(n, acc, cap: Nat, bound: acc + n <= cap):
    drain(n, acc) <= cap {
    by verify_loop()
}
```

[`induct_call`](../../lib/std/tactic/solver_induct.hthr) finds a unique
recursive call in the goal, including a lifted `f::run`. It generalizes
the premises that depend on varying arguments, including dependencies
under binders, and applies the function's induction principle. Each
branch gets its own equation, tests and specialized induction hypotheses.
For `drain`, the step hypothesis needs `acc + 1 + k <= cap`. The original
bound in the successor case gives exactly enough information.

[`verify_loop`](../../lib/std/tactic/solver_loop.hthr) rewrites by the
branch equation. On a recursive path it applies the one induction
hypothesis for that path. It reuses unchanged premises by comparing
types in one scope. For an inferred fact it tries conversions with the
same outer predicate first. If proving the change fails it also checks
the other facts, so a definition equal to the desired predicate still
works. On an exit it proves the actual return value
satisfies the result. Each step constructs an ordinary checked proof.

### Carrying an invariant record

The same loop can carry a record through each recursive call.

```heather
record Capacity(n, acc, cap: Nat) {
    used: acc <= cap,
    room: acc + n <= cap,
}

theorem drain_capacity(n, acc, cap: Nat, before: Capacity(n, acc, cap)):
    Capacity(0, drain(n, acc), cap) { by verify_loop() }
```

In the successor case, `used` alone cannot justify the increment.
The old `room` field proves both new bounds. If a record needs
rebuilding, the tactic looks for a single specialized premise of
the same record type. It uses the [frame solver](../../lib/std/tactic/solver_frame.hthr)
to copy unchanged fields in constructor order, including witnesses
that later fields depend on. It then proves the changed fields from
the old projections and the branch evidence. A missing proof names
the field. Two candidate records are ambiguous.

An exit may return a changed record or use its fields to prove a
different result. For example, [`stop_after_hit`](../../lib/_tests/std/tactic/solver_loop_tests.hthr)
can count the current entry and immediately return. The successful
test justifies one more prefix entry on that exit, just as it does on
the recursive path. The failed test only justifies keeping the prefix.

In the [binary search tests](../../lib/_tests/std/data/search_loop_tests.hthr),
`SearchWindow` packages three bounds and the two ordered exclusions.
`SortedWindow` adds the sortedness proof as a sixth field. The same
`verify_loop()` proof also works with separate premises. All three
versions need sortedness of the searched list.

### Binary search on machine words

The [native binary search](../../examples/binary-search/search.hthr) uses
64-bit indices. Its comparison reads a byte at the midpoint, extends it
to a word and compares that word with `key`. The invariant consists of
the interval bounds and two predicates named `Below` and `Above`.
`lower_bound_in_splits` ends with `by verify_loop()` without registering
a rule. The sortedness premise `asc` already compares the same reads.

When the test succeeds, the tactic needs a proof about an arbitrary byte
before `mid + 1`. It instantiates `asc` at that index and `mid`. When the
test fails, the arguments go in the opposite order. The tactic takes the
comparison from the current path and checks the index bounds and final
implication with bit-vector arithmetic.

In the second case the recursive result gives a stronger bound than the
goal. The tactic applies the induction hypothesis to its new premises,
projects the bound `result <= mid` and proves `result <= hi`. The other
conjunct already proves both exclusions at the returned index.
The [word tests](../../lib/_tests/std/tactic/solver_loop_word_tests.hthr)
repeat this with 8-bit indices and a function parameter for the read.
They reject a proof of monotonicity for a different function, a comparison
from the opposite branch and a bound in the wrong direction.

### Teaching the tactic about operations

Import `solver_laws` to register a [`LoopRule`](../../lib/std/tactic/solver_laws.hthr).
For example, [SortedVec](../../lib/std/data/sorted_vec.hthr) registers
three mathematical facts about the operations used by binary search.

```heather
register def search_loop: LoopRule = LoopRule(name_of(bsearch_fuel),
    observe := [LoopObservation(name_of(half2), name_of(half2_bounds)),
        LoopObservation(name_of(Option::unwrap_or), name_of(nth_or_at))],
    order := [name_of(sorted_mono_le)]);
```

* `observe` specializes theorems at calls in the recursive goal and
  branch tests, in order. Here the two midpoint bounds justify reading
  the list. The second law equates the tested value to the in-bounds
  read, including the actual fallback argument.
* `order` supplies monotonicity. When the lower endpoint moves, a read in
  the discarded prefix is at most the tested read, which is below the
  target. When the upper endpoint moves, the tested read is at most a
  read in the discarded suffix. The unchanged exclusion carries over
  in each case. The solver still has to prove the index inequalities
  and supply sortedness for this list.

[SwissTable](../../lib/std/data/swiss_table.hthr) uses a different set
of laws with the same tactic.

* `prepare` derives a record of common facts from an invariant record.
  Both probes use `swiss_valid_geom`. A `ContractRule` for the scanner
  selects its hit or miss result from the test in this branch. The
  equivalence for EMPTY also transports a negative test. The tested
  proposition can appear on either side of an equivalence. The tactic
  first tries tests with a matching outer predicate. If the branch
  still needs evidence, it retries with conversion so a predicate alias
  can match. The implication from EMPTY to availability works only in
  its stated direction.
* `step` supplies the exact increment and the next group. With
  `import loop;`, [`extend_prefix`](../../lib/std/core/loop.hthr) uses
  the increment, old prefix and current evidence for each changed
  prefix. When a contract field implies the required fact, the tactic
  must prove its premise in this branch. Insertion extends both key
  absence and absence of EMPTY.
* `update` is shared by recursive steps and exits. `next_res_valid`
  preserves the candidate unconditionally and proves a stronger
  guarantee when a lane is available. Its internal tests stay hidden.
* `finish` lists alternative forward theorems for exits. For example,
  exhaustion follows from covering the probe permutation. The tactic
  assembles the result from the available fields or applies a theorem
  in `results` backwards. A proof of `False` closes an impossible exit.

When a branch uses a contract with an equivalence, the first pass also
indexes the exit evidence by its outer predicate. Insertion can then
try both alternatives of its result before unfolding an expensive
expression to check whether two differently named predicates coincide.
If the branch still fails, the second pass includes all the evidence.
The [`seek_choice` test](../../lib/_tests/std/tactic/solver_loop_tests.hthr)
needs this retry because its result names the guard's bound `Acceptable`.

### Limits and tests

Varying arguments must be distinct locals. The tactic accepts at most one
recursive call per path and requires an unambiguous tested call for a
contract. The quantified step handles visited prefixes, ordered
natural-number reads with `order`, and direct unsigned word comparisons
against the same bound. For the latter it requires a unique matching
comparison on the current path. The default budget is 4,096 host requests.
Use `rules := [...]` and `contracts := [...]` to narrow discovery. For
paths requiring other reasoning, use `induct` and
[`advance(ih, hints := [...])`](#advancing-an-invariant-in-one-branch).

For a failed exit, start with the branch named in the first line.
If no finish law applies, the notes name each law and explain why the
attempt failed. Check what the contract supplied on that branch.
For example, removing the scanner contract from SwissTable insertion
leaves the hit case unproved. If no `LoopRule` matched the call, check
the trigger. A lookup rule for `swiss_find_slot::run` cannot supply
the insertion laws for `swiss_probe_insert::run`.

The [standalone tests](../../lib/_tests/std/tactic/solver_loop_tests.hthr)
exercise arithmetic, changing prefixes, branch polarity, ambiguity and
budget failures. The [owned loop tests](../../lib/_tests/std/tactic/induct_owned_loop_tests.hthr)
cover early exits and flag-controlled loops. In `flag_scan`, only the
arm that keeps scanning increments the counter. The step proves the
bound on the merged state. Imported clients check
[a reordered search invariant](../../lib/_tests/std/data/search_loop_tests.hthr)
and [the two insertion prefixes](../../lib/_tests/std/data/swiss_contract_tests.hthr).
They reject a gap at an endpoint, sortedness of another list and a
missing no-EMPTY history.

To check [edits to the binary search proof](../../perf/README.md#editing-a-library-proof),
run `scripts/bench-modules --real search --resident --check`. The first
repeat uses a partial import, which must still make the induction
principle available. The next two edits supply the inferred laws
explicitly. The test then repeats, breaks, repairs and undoes the edit.

### Cost of the complete proofs

The four bodies went from 131 lines to 4. Across the two collection
modules and the native search example, other changes including lemmas,
registrations and imports add 35 lines, for a net saving of **92 lines**.
`scripts/bench-proofs --loops` excludes blank lines and comments. These
are changes to clients. The tactic implementation and tests are separate.

| Declaration | Body lines | Host requests | Restores | Kernel evaluation steps |
|---|---:|---:|---:|---:|
| `swiss_find_slot_run_spec` | 31 → 1 | 340 → 1,001 | 6 → 29 | 98,493 → 348,907 |
| `swiss_probe_insert_run_spec` | 36 → 1 | 330 → 1,311 | 6 → 41 | 115,653 → 426,300 |
| `bsearch_fuel_spec` | 41 → 1 | 7,245 → 580 | 707 → 6 | 130,524 → 523,267 |
| `lower_bound_in_splits` | 23 → 1 | 1,220 → 1,614 | 0 → 2 | 495,037 → 839,032 |
| **Total** | **131 → 4** | **9,135 → 4,506** | **719 → 78** | **839,707 → 2,137,506** |

Across the four declarations, host requests fell 51% and kernel
evaluation steps grew by a factor of 2.55. The six new supporting
declarations add 86,902 evaluation steps and zero tactic requests.
The two probes and the word search pay for discovering and composing
evidence that the explicit proofs supplied by hand. The savings come
from SortedVec. Its old proof invoked `cs_grind()` when fuel ran out.
The new tactic uses the two exclusions and the bounds directly at
both exits. It also constructs a functional induction proof that the
kernel checks. All eight measurements recorded zero `Cases` or
`Branches` requests.

Checking the whole files, including imports, puts that work in context.
SwissTable used 1.5% more requests and 0.4% more evaluation steps.
SortedVec used 30.5% fewer requests and 3.5% more evaluation steps.
Native binary search used 14.2% more requests and 8.4% more evaluation
steps. The counters measure different work. Neither measures elapsed time.

The [binary search edit benchmark](../../perf/README.md#editing-a-library-proof)
distinguishes proof work from replay. On the second edit,
`bsearch_fuel_spec` used 580 requests and 115,082 evaluation steps.
A fresh process decoded 2,291 declaration records and made 2,290
lookups. The daemon decoded none and made 47 lookups, with the same
proof counters. Both rechecked one item and wrote 105,848 bytes. Use
`--timings-dir target/replay` and inspect `target/replay/search-edit2.tsv`
to compare these measurements with a cold check.

To reproduce the comparison, use a clean checkout of `040a59efa` with a
release CLI built from that revision. The source patch holds the compiler
and tactic library fixed. It changes only the three clients. Their sources
at `505db5463` match the line-count baseline at `43b2fde97`. One sample
suffices for these counters.

```sh
git diff 505db5463..040a59efa -- lib/std/data/swiss_table.hthr \
    lib/std/data/sorted_vec.hthr examples/binary-search/search.hthr > loops.patch
scripts/perf ab --source-patch loops.patch \
    --mode bare --samples 1 --kernel-workers 1 --cpu-secs 1200 --mem-gib 10 \
    --only swiss_table --file lib/std/data/swiss_table.hthr --file lib/std/data/sorted_vec.hthr \
    --file examples/binary-search/search.hthr --heather "$PWD/target/release/heather"
raw=target/perf-ab/raw
scripts/timings --columns requests,splits,restores,steps \
    --diff "$raw/sorted_vec-before-1.tsv" "$raw/sorted_vec-after-1.tsv" bsearch_fuel_spec
```

For a fresh check of the current proofs with `--deny-axioms`, run
`scripts/bench-proofs --measure --loops`. Both reports count the entire
declaration, including repeated tactics at a single source location.
The existing scan contract and prefix lemma are shared by both versions
and appear separately in the benchmark output.
