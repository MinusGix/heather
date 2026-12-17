# A proved optimizer: plans replayed, rules as theorems, proofs requested

## Current optimizer routes

Reviewed 2026-12-17. Start here for the running compiler. Sections 1–11
describe the original design and its implementation history. Section 12
mixes checked examples with proposals. The [architecture](architecture.md)
describes the source and machine claims.

**Both front ends now share the bytes-level optimization schedule.**
The runtime scanner and the owned numeral reader use the same checked
loop and word passes, search, replay and post-replay stages. Their source
proofs and the work they do before reaching this point still differ.

| Entry | What runs | Where to start |
|---|---|---|
| `native x86` (`compile-x86`), including `scan_token` | Reflection to FunctionIR. For optimized span programs the driver proposes inlining, copy propagation, dead-node removal, rule replay and guarded alternatives. It prunes unreachable bodies while retaining the public roots, then translates to `bytes_level` for the common schedule. | [Runtime driver](../../crates/cli/src/native/verified.rs) (`optimize`), [searches](../../lib/native/function_ir/function_ir_optimize.hthr), [translation](../../lib/native/bytes_level/bytes_level_from_function_ir.hthr) |
| `native owned` (`compile-owned`), including `lex_numeral` | [Source inlining](../../lib/lang/ownership/owned.hthr), checking, placement, then bytes-level optimization. On the optimized non-allocating path this includes leaf merging, registered loop and word passes, versioning, replay and post-replay stages. | [`owned_base`, `placed_replayed` and `post_routine_stages`](../../lib/native/bytes_level/bytes_level_pipeline.hthr), [staged certificates](../../crates/cli/src/owned/staged.rs) |
| Both | The [planner](../../lib/native/bytes_level/bytes_level_plan.hthr) proposes placements and instruction choices. The [emitter](../../lib/native/bytes_level/bytes_level_lower.hthr) and [routine lowering](../../lib/native/bytes_level/bytes_level_routines.hthr) check them. Pure word operations and branch tests use `backend_words` and `function_ir_lower_calls`. | [Word operations](../../lib/native/backend/backend_words.hthr), [branch and loop tests](../../lib/native/function_ir/function_ir_lower_calls.hthr), [staged lowering](../../lib/native/bytes_level/bytes_level_staged.hthr) |

[`translated_runs_as_old`](../../lib/native/bytes_level/bytes_level_from_function_ir_sound.hthr)
is proved. All linked runtime programs use the shared backend. Only the
[old direct compiler](../../lib/native/function_ir/reference/README.md)
is isolated for comparisons. The FunctionIR optimizer, word lowering and
[span facts](../../lib/native/function_ir/function_ir_lower_reads.hthr)
remain live. The [default evaluator](../../lib/native/bytes_level/bytes_level_resolve.hthr)
uses scalar locals, with separate slots for conflicting widths. The
width-indexed specification remains useful in proofs.

The [shared word emitter](../../lib/native/backend/backend_words.hthr)
owns the register file, machine facts, instruction selection and their
proofs. Production code imports it directly. The [legacy adapter](../../lib/native/function_ir/function_ir_lower.hthr)
retains `Region::lower` and reexports the emitter for existing clients.
The underlying `Node` vocabulary and call lowering are still shared
with FunctionIR.

### Completion through optimization

The [runtime driver](../../crates/cli/src/native/verified/pipeline.rs)
keeps two programs in each certificate. The translation `p` supplies the
source agreement, buffer permissions and entry completion proofs.
The optimized `q` supplies its own checked signatures, call order,
placement, stack rooms, emission and public code bytes.

1. The evaluator proposes edits and literal routines. The kernel checks
   each `replay_words` equation. [`replay_rows_cons` and
   `placed_replayed_of_rows`](../../lib/native/bytes_level/bytes_level_pipeline.hthr)
   combine them in order, checking that every row and plan is accounted
   for. The runtime certificate also checks allocation freedom one
   routine at a time. Each statement gets its own reduction budget,
   including on large programs such as SHA-256 compression. The owned
   driver uses the same replay lemmas while proving placement.
2. `placed_replayed_runs_below` establishes `RunsBelow(p, q)`. At any
   entry and fuel where `p` finishes, [`runs_below_done`](../../lib/native/bytes_level/bytes_level_move.hthr)
   gives exactly the same answer, heap and I/O on `q`. The routine count
   also agrees. An unfinished run can make more progress on `q`.
3. [`Program::placed_completion`](../../lib/native/bytes_level/bytes_level_completion.hthr)
   combines that fact with `q.PlacedTracks` once for all public entries.
   It needs no claim about equal peak depth. Recursion by levels has
   a separate depth contract and still uses direct translation.

`HEATHER_OPTIMIZE=off` selects direct translation. The output memo and
its voucher distinguish that choice. [`repeated_guard`](../../examples/x86-native/branches.hthr)
is a small check. The false arm repeats the outer comparison. The
certificate records `Edit::Prune`, leaving one comparison in the machine
code. The [execution test](../../crates/cli/tests/native_branches.rs)
checks both arms against C.

With `--explain-optimizer`, each front end passes its certificate plans
to the [same report](../../lib/native/bytes_level/bytes_level_explain.hthr).
Runtime span programs first report FunctionIR rewrites separately.
For example, an empty FunctionIR rule list for
[`first_and_nothing`](../../examples/x86-native/own_rule.hthr) can be
followed by a bytes-level replay of the client's `sub_self` rule.
The report has no role in the proof.

The runtime driver asks the earlier FunctionIR search for
`write_bounds := False`. A proved comparison can select an arm and
justify later rewrites. Emitting a second assignment to the comparison
result would invalidate the recorded definition in `function_fits`.
The [guard checker](../../lib/native/bytes_level/bytes_level_guarded_program.hthr)
still has to justify every access. The direct reference lowering uses
explicit constant assignments to learn bounds, so its callers retain
the original behavior. The [paired test](../../lib/_tests/native/function_ir/function_ir_learn_tests.hthr)
checks both plans with identical derivations.

The span search can put a length test at entry and specialize one arm.
The other arm keeps the original calls, which can keep whole callees
reachable. Without branch profiles, the driver uses
[`Function::fits_guard`](../../lib/native/function_ir/function_ir_optimize.hthr)
to limit growth. It counts the test and both arms against the size of
the tidied function without the test, in addition to the certificate
budget. The guarded function may only call functions still called by
the tidied body. A call counts as one node locally but can keep a
whole subgraph alive. These heuristics give no bound on machine code
size or execution time.

A working example of sharing an analysis is [`routine_views`](../../lib/native/bytes_level/bytes_level_demands.hthr).
It works backwards from uses to the widths each local must supply.
The [optimizer](../../lib/native/bytes_level/bytes_level_search.hthr) uses
it to propose rewrites and the [scalar evaluator](../../lib/native/bytes_level/bytes_level_slots.hthr)
uses it to choose slots for each local. [Demand completeness](../../lib/native/bytes_level/bytes_level_demands_sound.hthr)
justifies the slot selection. [`Program::resolved_calls` and `resolved_peaks`](../../lib/native/bytes_level/bytes_level_resolve_sound.hthr)
establish equivalence of answers and peak call depths.
A demand for eight bits says what a consumer reads. Eliminating the
scanner's shifts requires a different fact about what the producer
guarantees, namely that the upper bits already contain zeros.

### Choosing a pass interface

| Change | Existing mechanism | Limit |
|---|---|---|
| State a word identity or a range implication | [`rule theorem`](optimizer-rules-design.md#12-what-is-built), registered `RuleEntry` and [matcher](../../lib/native/function_ir/function_ir_match.hthr) | The two searches consume overlapping sets of facts. Check that the target search actually proposes the rule. `csimp` is evaluator replacement, a separate mechanism. |
| Replace a pure instruction window or combine local guards in either front end | [`WordPass`](../../lib/native/bytes_level/bytes_level_patch.hthr) or [`LoopPass`](../../lib/native/bytes_level/bytes_level_guards.hthr) | Guard fusion proves a second branch follows a first through intervening instructions on both paths. It does not lower a Boolean expression into jumps. |
| Change the shape of a routine | [`RoutineStage`, `BelowRoutineStage`, `Move<W>`](../../lib/native/bytes_level/bytes_level_move.hthr) | Use exact simulation when possible. Use the fuel-monotone law for transformations such as unrolling. Adding a new stage to a schedule also requires the certificate to replay that schedule. |
| Choose instructions, reuse registers or consume flags | Propose a placement in `bytes_level_plan` and prove the accepted form in shared lowering | A cost model can choose among legal alternatives. It cannot establish their legality. Keep a fallback for failed placement. |

The shared post-replay list currently converts [Boolean selects](../../lib/native/bytes_level/bytes_level_branchless.hthr)
to resizes, [prunes unused loop outputs](../../lib/native/bytes_level/bytes_level_loop_dead.hthr),
[hoists invariant expressions](../../lib/native/bytes_level/bytes_level_licm.hthr)
and [eliminates small constant-trip loops](../../lib/native/bytes_level/bytes_level_unroll.hthr)
by peeling and pruning. General unrolling and peeling are available as
combinators. Their existence does not put every variant in the default list.
See the [move and unroll tests](../../lib/_tests/native/bytes_level/bytes_level_move_and_unroll_tests.hthr).

The runtime driver tries a [shared placement and emission probe](../../lib/native/bytes_level/bytes_level_shared_candidate.hthr)
on candidate functions. A combination of locally accepted rewrites can
still lose a fact needed for span completion. If whole-program span
selection declines, the driver can retry without those moves. A later
emission or certificate failure is an error. After translation, a rejected replay,
invalid output or missing register plan selects the original translation.
Once selected, the proposed code must pass all certificate checks.

### Worked example for the scanner guard

[`scan_from`](../../lib/lang/lexer/lexer_span.hthr) tests
`i < length && !(failed || dead)` before calling `scan_at`. The
[baseline assembly](../../perf/bench/lexer.md) materializes three bits,
combines them and tests the result. That build's byte reader compares the index
again and shifts an already zero-extended byte left and right. These
are three different optimization problems.

Here is the relevant part of the reflected FunctionIR, before optimization,
with the numeric ids renamed. The call passes the same index and length
the loop just tested.

```text
scan_from
  in_range = UnsignedLessThan(64, i, length)
  failed   = Equal(64, BitAnd(64, state, 255), 2)
  dead     = Equal(64, state, 0)
  live     = BitXor(1, BitOr(1, failed, dead), 1)
  advance  = BitAnd(1, in_range, live)
  if advance
    next = Call(scan_at, [source, length, state, i])

scan_at
  if UnsignedLessThan(64, i, length)
    byte = Resize(64, 8, BufferLoad(source, i))
  else
    byte = Const(8, 0)
  Call(scan_step, [state, Resize(8, 64, byte)])
```

To inspect it, evaluate `scan_token::program.nth(2)` and
`scan_token::program.nth(9)` with `heather eval` in the scope of
`lib/lang/lexer/lexer_span.hthr`. In this revision the list holds 39
functions in reverse index order. These entries correspond to functions
36 and 29. Follow the call from the loop if the program changes.
The evaluation displays the IR. The compilation certificate checks
the chosen transformations.

**Why the call survives.** The inliner visits callees first. In the
generated `scan_token` certificate, `scan_step` (28) has size 37 and
fits the limit of 40. Inlining it into `scan_at` (29) grows that
helper from 8 to 43 after copy propagation and dead-node removal.
The loop (36) therefore sees a callee over the limit. Both calls to
29 remain. To reproduce the sizes, evaluate `.body.size()` on the
`Function` literals in `scan_token_native_opt_fn28_t2` and
`scan_token_native_opt_fn29_t2`. Stage suffixes depend on which
transformations succeed. A trace reporting an inlining plan for the
loop only means that *some* call was inlined.

Three places in the compiler determine the cost of this code.

1. **Branch selection.** `plan_plain_reads` and `plan_foldable` already
   let the planner defer a final 64-bit comparison whose result is only
   needed for control flow, subject to escape checks. `File::branch_test`
   uses a held bit or reconstructs the comparison. Its `Tested` witness
   justifies [one machine test](../../lib/std/arch/x86_64/x86_64_asm_runs.hthr).
   In a conjunction the comparisons feed word operations, so they count
   as ordinary reads. Changing the final jump alone leaves the work in
   place.
2. **Bounds.** [`Tm::byte_lowered`](../../lib/native/runtime/rt_lower.hthr)
   implements `byte_within` with an explicit unsigned comparison,
   a `BufferLoad` and a resize to eight bits on success, or a zero byte
   on failure. This test exists **before** translation. In the [translator](../../lib/native/bytes_level/bytes_level_from_function_ir.hthr),
   `node_known` records comparisons and `translate_region` records the
   truth or falsity of the bit tested in each arm. `Scope::inside` uses
   `File::bounded` and, for wider accesses, `span_bounded`. For a byte
   load whose bound is unknown the translator itself can introduce a
   guard. Pruning the source test without making its evidence available
   to translation can just put a test back.
3. **Value width.** The narrowing is inside the successful arm and
   the widening consumes the merged byte. The [`narrow_back` rule](../../lib/native/function_ir/function_ir_rules.hthr)
   needs both conversions together. Shared machine lowering can instead
   prove that the first conversion preserves the register value on its
   own, before the join.

#### Checked narrowing in shared lowering

[`File::loaded_unsigned`](../../lib/native/bytes_level/bytes_level_lower.hthr)
records an exclusive bound of 2^w on a word loaded from w bits. Both
byte addressing modes, the 16-bit load and the 32-bit load establish
this through `unsigned_load_leaves`. The fact follows from zero extension
and belongs to the value id. Reusing the physical register for a different
id does not transfer that fact. A word copy does transfer it.

[`File::narrow_word`](../../lib/native/backend/backend_words.hthr)
is part of the shared word emitter. For a narrow destination of
width t it checks whether the bound is at most
2^t. [`BitVec::resize_round_trip_of_lt`](../../lib/std/bitvec/bitvec_resize.hthr)
proves that widening the result back gives the original word.
`File::narrow_word_keeps` uses this equality to justify retagging.
Changing registers can still require a move. An absent or insufficient
bound keeps the 32-bit move or the shift pair. The [lowering tests](../../lib/_tests/native/bytes_level/bytes_level_lower_tests.hthr)
include a bound of 257, where dropping the shifts for a byte would be
wrong. The special one-bit path is unchanged.

An opportunity remains at joins. The [machine file join](../../lib/native/function_ir/function_ir_lower_structured.hthr)
intersects register contents and restores the facts from before the
branch. If one arm loads a byte and the other supplies zero, both
results fit in eight bits, but the new bound need not survive the join.
One extension would prove a common bound for each surviving value from
the two arm proofs. Taking the larger of two exclusive upper bounds is
sound. Using a bound from just one arm requires separate evidence that
the other arm cannot reach the join.

#### Contextual reasoning and effects

[Bytes-level search](../../lib/native/bytes_level/bytes_level_search.hthr)
and [replay](../../lib/native/bytes_level/bytes_level_replay.hthr) enter a
kept branch with `Known::when`. A hypothesis is an ordinary bit fact
in that arm. `Known::decision` can read it immediately. The search
does not have to reconstruct the expression at every use.

1. `Known::gate` checks the defining equation of a one-bit AND, OR or
   XOR against the current facts. The width, output and both input ids
   must match. `BitGate.valid` connects the word equation to the Boolean
   operation on those inputs.
2. For each operand, `forced_input` asks which input values can produce
   the tested result. If the other operand is known, only its actual
   value participates. Otherwise both possibilities count. Losing one
   row forces the other. This handles negation by XOR with one, too.
3. `Known::introduce` processes a bounded list of consequences.
   `Known::assume_bit` passes each one through the existing literal,
   guard and [comparison](../../lib/native/bytes_level/bytes_level_rels.hthr)
   logic. `Known::when_holds` proves the resulting context for every
   execution reaching that arm. Exhaustion leaves fewer facts available.
   Writes invalidate facts mentioning an overwritten id. `Known::meet`
   intersects facts at joins.

Loop induction keeps its cheaper transfer for the initial bit because
it discards store and guard history. It uses the same `Known::inputs`
and `Known::introduce` for consequences. The work limit is the number
of facts retained, currently 16, across the entire pending list. It
does not double at each inner AND.

For the scanner-shaped [regression](../../lib/_tests/native/bytes_level/bytes_level_replay_tests.hthr),
the advancing arm supplies `i < length`, `!failed` and `!dead`.
The stopping arm alone cannot decide any of them. Replay removes a
repeated test in the advancing arm while keeping an intervening store,
and rejects the same pruning request in the stopping arm. The runtime
scanner still needs a checked path for these facts to reach its reader
across a call. The shared schedule propagates branch hypotheses within
a routine.

These implications say what is true **after** a test. They do not
authorize skipping the computations that produced its inputs.
[`Body::run`](../../lib/native/bytes_level/bytes_level_views.hthr)
executes a sequence in order and a branch runs only its selected arm.
If a call already ran to compute a Boolean, keep its heap and I/O
effects even when an earlier comparison decides the branch. If the
call belongs inside a short-circuited arm, keep it there. A load can
fail and division can be undefined even when the result is dead.
An initial implementation can leave all such producers in place and
only change how pure comparisons of available values reach the branch.

#### Candidate changes

- For a compound condition, let the planner propose a tree of existing
  tests with true and false targets. Check that each path reaches the
  same arm, with the required live registers and frame, as the original
  bit. Restrict the first version to single-use pure comparisons and
  Boolean nodes. Keep shared values, possibly failing operations and
  effects in their original order. Preserve the materialized-bit path
  for data uses and compare branch costs before choosing. A low-byte
  comparison for `state & 255` would need its own instruction proof.
- For implications beyond Boolean operators, investigate an index of
  registered theorems keyed by the tested operation. Check derivations
  at the branch and expose the conclusions to ordinary fact lookup.
- Decide how to expose the load to those facts. The measured `scan_at`
  is a separate callee. [`Wanted::usual`](../../lib/native/function_ir/function_ir_optimize.hthr)
  uses a callee size limit of 40 and a tidied function budget of 400
  in [`StructuredRegion::size` units](../../lib/native/function_ir/function_ir_inline.hthr).
  The walk considers ordinary `Call` sites, leaves `Lend` alone and
  does not descend into `Until`.
  Try leaving `scan_step` as a call inside `scan_at` so the loop can
  inline the small wrapper. Compare the resulting code size, spills and
  [placement probe](../../lib/native/bytes_level/bytes_level_shared_candidate.hthr)
  with raising the global limit or making a checked specialized copy. [`Known::specialize` and `DirectCall::run_eq`](../../lib/native/bytes_level/bytes_level_specialize.hthr)
  cover one bytes-level site. They are outside the runtime driver.
  Redirecting a program call still requires proving lookup, argument
  facts and the relevant entry and completion claims. Keep the original
  for other callers.

#### Checking an experiment

For the scanner, preserve all four public roots. Use a fresh output
path and run the same entry set as [`scripts/linked`](../../scripts/linked).

```sh
HEATHER_OPTIMIZE_TRACE=1 target/release/heather native x86 \
  lib/lang/lexer/lexer_span.hthr scan_token --symbol scan_token \
  --entry lexer_scan::scan_step --entry lexer_scan::scan_accept \
  --entry lexer_scan::scan_begin --explain-optimizer=all \
  -o target/scan-review.s
```

The explanation covers runtime rule replay and missed matches. It does
not describe every placement or instruction choice. Disassemble the
result and inspect the loop. Include the [translated scanner tests](../../lib/_tests/native/bytes_level/bytes_level_guarded_scanner_tests.hthr)
when changing translation or completion. After regenerating linked outputs
with `scripts/linked`, run `scripts/test --pr -p heather-linked --test scanner`
and [`scripts/bench-native --lexer`](native-benchmarking.md#complete-lexer-and-prefix-reads).
The benchmark links checked-in assembly, so a temporary output alone
cannot affect the measurement.

### Where the implementation is hard to change

Three different facts can all look like “the index is in bounds”.
FunctionIR search can propose a derivation. Translation needs evidence
about a particular span home. The machine proof needs a statement about
the values represented by its current register file. Share small
implication lemmas, and keep the conversions to each representation
explicit. Making the solver more ambitious in just one layer can leave
the emitted code unchanged.

[`CmovBranch`](../../lib/native/bytes_level/bytes_level_cmov.hthr)
already has two checked alternatives. `CmovCode` selects a value,
while `SharedExit` recognizes nested branches with a common exit.
That second form is useful precedent for compound conditions, but it
starts with two IR branches. The scanner has one branch on a computed
bit. The current protocol uses `Spilling(0)` as a branch marker and an
additional `Saving(0)` for a shared exit. Before adding a third encoding,
consider a named branch choice in the planner with one encoder and
checked decoder. Keep `File::branch_test` as the single-test building
block. A compound choice must account for the Boolean producers in the
preceding leaf, including any uses outside the branch.

A pass also has a scheduling cost. For example, `post_routine_stages`
lists the shared transformations, `post_words_of` and `post_words_staged`
spell out their composition, and the Rust driver emits intermediate
proofs to stay within the kernel's budget. A useful generalization would
derive the intermediate checks from the same ordered stage description.
Keep the final theorem about replay of the resulting program independent
of how the driver grouped the work.

## Original design

The design dates to 2026-11-14. See [§9](#9-order-of-work-and-what-is-built)
for its implementation history, [§12](#12-writing-passes-in-heather) for pass
interfaces, the [modeling showcase](performance-modeling-showcase.md)
for the calibrated Zen 3 model and [next areas](perf-and-optimizer-next-areas.md)
for performance work.

It extends `docs/compilation-vision.md` (principle 3, §2.3,
§2.4, §6.2) and does not re-derive it. What prompted it is the first
measurement of emitted code, [linked-sha256-speed](../../issues/linked-sha256-speed.md).
The brief, in Minus's words: "elegant and extendible, rather than a big naive
list of passes", free to use research-level techniques, and with "the ability
to 'request' a proof from a function, wherein you know a high-value
optimization can be done. Sometimes the proof is immediately available (it is
already in that context), other times it can be found by a fuel-search (like
how a typical optimizer checks things, and may want to store information), or
just work abstractly."

## 1. The design in short

The optimizer is three small things proved once, and three open things that
grow without any new soundness proof.

**Proved once**

- **A replayer** for each code level. It takes a program and a *plan*, which
  is a list of moves, and returns the program with the moves made, or
  refuses. Its one theorem says that whatever it returns means what the input
  meant. Nothing else in the optimizer is trusted or proved.
- **A short list of moves** the replayer knows: rewrite by a rule at a place,
  share a value, drop a value nothing reads, put a callee's body where its
  call was, learn a branch's condition inside its arms, and run a loop over a
  different state.
- **The request**: how a move that needs a fact asks for it, and the kinds of
  answer the replayer accepts.

**Open**

- **Rules.** A rule is a theorem: two patterns over the IR's operators, side
  conditions, and a proof that the sides are equal where the conditions hold.
  An optimization of the rewriting kind is one more theorem in a table. A
  rotate written as two shifts, a word read as four bytes, a strength
  reduction and every constant fold are rules.
- **Fact producers.** Anything that can prove a side condition: what is
  already in scope, a verified analysis, a tactic under a budget, the
  programmer.
- **Searchers.** The code that chooses the moves. It is not trusted at all.
  It can be greedy at first and equality saturation, a superoptimizer or a
  learned cost model later, and none of that changes what is proved.

So a pass stops being a unit of proof. A pass is a searcher: a strategy that
writes moves. The list of passes a conventional compiler has still exists
here, but only as strategies, and a wrong one costs speed, never correctness.

The compiler already works this way in one place. The register planner
proposes a placement and the verified lowering either lowers with it or
refuses (`lib/native/function_ir/function_ir_lower*.hthr`). This design is
that arrangement at every level, with one vocabulary.

## 2. Why this shape

- **Search can be as aggressive as we like.** Soundness never rests on a
  heuristic, a cost model or the order strategies run in. This is principle 3
  of the vision (untrusted search over checked witnesses) taken as the whole
  architecture.
- **The kernel's work stays small.** The one pass that existed before this
  design (constant folding and dead values, `function_ir_pass.hthr`) is a
  Heather function the kernel runs whole. That is fine for a fold. It cannot
  be how a search runs. With plans, the search happens outside the kernel and
  the kernel replays the plan, at a cost that grows with the plan and not
  with the search.
- **An optimization's proof is small and ordinary.** A rule's proof is an
  equation about words or about a list of bytes. Those are the proofs that
  should need no tactic written: most new optimizations become a short
  theorem that `simp` or a bit-level decision closes.
- **The plan is data.** It can be printed, compared between two compiler
  versions, and cut down move by move until the instruction counter changes.
  When emitted code is bad, there is one thing to read.
- **It extends sideways.** A library can ship rules about its own operations
  beside its theorems. A DSL brings its own rule table. A new target brings
  its own. None of them touches the replayer.

## 3. Moves

The replayer's vocabulary is deliberately short. Each move has one law,
proved once. The level is FunctionIR, because every producer reaches it
(`rt`, a DSL, a hand-written instance), so one optimizer serves them all.

| Move | What it does | What its law rests on | Where SHA-256 needs it |
|---|---|---|---|
| Rewrite | Replaces an instance of a rule's left side by its right | The rule's theorem, and its conditions answered | Rotates, a word read as a word, folded constants, a repeated test |
| Share | Two equal values become one | Nothing; structural | The same word read twice |
| Drop | Removes a value nothing reads | A check that nothing reads it | What rewriting leaves behind |
| Inline | A callee's body where its call was | The callee is the program's function at that index | Most of a block's calls are four small accessors |
| Learn | Inside an arm, the branch's condition is a fact; a test of a known condition is its arm | The branch's own meaning | The length test on every byte |
| Restate a loop | Runs a loop over a different state | A simulation between the two states (§6) | The working variables in registers |

### 3.1 What a move's law is, over this IR's meaning

FunctionIR's meaning is declarative: a function's body is a set of
equations over one valuation for the activation (one more for each pass of a
loop), with the file of buffers threaded through the nodes in order
(`StructuredRegionRunsOver`, `Function::Runs`, `program_effects`;
`function_ir_writes.hthr`). The compiled code's contract takes that
relation as a premise: where the program's functions say a call may return
`result` and leave `after`, the code returns it (`Stack::CalledOver`). So
an optimizer from `fs` to `fs'` owes one statement, with the functions kept
at their indexes:

    program_effects(fs)(before, f, arguments, result, after)
      → program_effects(fs')(before, f, arguments, result, after)

Every valuation that satisfies the old body must give one that satisfies
the new. Read move by move, that says where the proof work is:

- **Dropping a node is free.** The new body asks less of the same
  valuation. Nothing about liveness is proved: if a later node reads the
  dropped id, the lowering refuses the program, which is the arrangement the
  planner already has.
- **Rewriting a node in place needs only the rule.** The valuation is
  unchanged, and every equation of the old body in the same scope holds of
  it, whichever side of the node it is written on. The replayer carries
  those equations as the definitions in scope, unfolds the old node and the
  new through them as far as the rule's two sides go, and compares.
- **A node with a new id needs the id to be new.** The valuation is
  extended at that id, so every other equation must not mention it. The
  replayer keeps a bound above every id of the function, takes new ids from
  above it, and the one lemma is that a region whose ids are below a bound
  holds alike of two valuations that agree below it.
- **Inline is that lemma once more.** A call's meaning is that some
  valuation satisfies the callee's body. The inlined body is the callee's
  with every id raised above the bound, and the new valuation is the
  caller's below the bound and the callee's above it. A loop's body has a
  valuation of its own, so nothing inside it is renamed.
- **Learn is the conditional's own meaning.** A conditional holds as its
  taken arm does, so an arm is transformed with the condition's bit among
  the equations in scope, and a conditional whose bit is known is its arm.

Requirements the lowering and the callers check of a program (which
buffers it stores to, that it lends nothing it should not) are computed
again on the new program, so no move owes their preservation.

An idiom that has no node (a rotate, a byte swap, a load of a word) can
arrive two ways, chosen per idiom. A new node costs a case in every match
on the node type, through the meaning and the lowering, and gives the
rules something to speak of: right where the idiom has algebra of its own,
as a rotate does. Or it is selection in the lowering, a place that covers
several nodes as `Folded` covers a constant (§7): right where the idiom is
only an encoding, as a 32-bit move for a narrowing is.

### 3.2 Facts and rules, as the probe built them

A probe of the replayer over the real node type checks, with its theorem
(2026-11-14; `function_ir_replay.hthr` when it lands). What it settled:

- **The proof state is a set of facts**: nodes known to hold of the
  activation's valuation. Every pure node of the old body is one as the
  sweep passes it, kept or dropped.
- **A rule is a clause over nodes with its proof**: premises and a
  conclusion, made from an instance's ids and literals, and one theorem
  that any valuation satisfying the premises satisfies the conclusion
  (`Clause::Sound`, `Rule`). `x + 0 = x` is the clause from a `Const` of
  zero and an `Add` to a `Move`, and its proof is one line about words.
  A rule is written in the IR's own vocabulary, so there is no pattern
  type, no expression type and nothing to unfold: applying a rule is
  finding its premises among the facts.
- **Four moves over a list of nodes**: keep the next node, drop it (never
  a store), derive a rule's conclusion into the facts, and emit a node
  that is among the facts. A rewrite is a drop, some derivations and an
  emit; sharing and copy propagation are rules like any other.
- **One theorem** (`replay_sound`): whatever the plan, the nodes returned
  run wherever the old ones ran, over the same valuation and files, and
  the facts returned hold there.

The fold pass's `Fact` (an id with its constant) and a range, a known bit
or a branch's condition are the same thing with a wider fact type, which
is where requests (§5) attach: an answer In scope is a fact, and an answer
Decided is a fact a rule derived.

What the kernel pays, as a shape: with the facts in a list a move costs a
scan of the function's facts, and a plan for a few hundred nodes runs a
query out of fuel. With the facts keyed by the id a node writes
(`NatMap`), a move costs a lookup, a rewritten node costs a few thousand
kernel steps whatever the function's size, and one query replays a few
hundred of them. A function's plan is therefore replayed a region at a
time with the facts threaded between, as the lowering is.

Memory needs no move of its own. A load after a store at the same index is
the stored value. A store after a store at the same index drops the first. A
load after a store at another index passes over it. These are rules, the
last one with the condition that the indexes differ, which is a request.

What is built of that (`function_ir_replay.hthr`): a fact may be of the
buffers as they stand and not of the valuation alone. A load made since
the last store is one (`Fact::Loaded`), kept until something may store: a
store forgets every load and remembers its own read-back, and a call, a
lend, a conditional and a loop forget (`Facts::forget`;
`Facts::Remembered` is what the replayer's theorem carries beside the
valuation's facts). A rule's premises and conclusion are read over both,
so a rule about memory is a clause like any other, and the first is that
two loads at one index with no store between are one word (`load_again`).
What is kept of the buffers is a load or a word that is bytes of one
joined (`Memory`; §4.1 has the second). Stores that pass over a load at
another index, and a store after a store, are not built.

A fifth step, `Again`, writes the next node as a move of an id the facts
say the same computation wrote: common subexpressions, as the pass that
reads through copies finds them (a sum, a difference or a shift of words
as it reads through the copies before it; `Copies::pass` in
`function_ir_tidy.hthr`). It is a step and not a rule because its
premise is a node with any operands: the replayer compares the node, read
through the copies the plan names, with the one among the facts.

Share and Drop exist as parts of the folding pass, and the composition of
moves is the simulation diagrams already in the library
(`function_ir_pass_diagrams.hthr`, `lib/std/relation/transition.hthr`). The
first acceptance test of the replayer is to restate the folding pass as
rules and get the same theorem with less proof.

## 4. Rules: an optimization is a theorem

What an author should write, with the spelling only illustrative (the
proposal that covers the rules as they became, facts and conditions
included, is `optimizer-rules-design.md`):

```heather
rule rotate_right({w: Nat}, a, b: Nat, x: BitVec(w), fits: a + b = w):
    (x >> a) | (x << b) = x.rotr(a)
{ … }
```

That is an ordinary theorem with an ordinary proof. The `rule` prefix does
one more thing: it reflects the two sides into patterns over the IR's
operators and adds the pair, with the proof, to a rule table. The author
never sees a pattern type.

Three kinds of condition, by who answers them:

- **On the instance's literals** (`a + b = w` where the shift counts are
  numbers in the code): decided by evaluation when the rule is applied.
  Nothing is asked of anyone.
- **On values** (this index is below that length): a request, §5.
- **On the program** (nothing between these two stores reads the buffer): a
  check the replayer runs over the nodes between.

What follows from rules being theorems, and is not available to a
conventional compiler:

- **A library's theorems can be its clients' optimizations.** If `Sha2`
  proves that its big sigma is three rotates and two exclusive ors, tagging
  that equation as a rule makes every caller's code use it. The person who
  knows the algebra of a type writes its optimizations, in the type's own
  file.
- **Rule tables are values.** A target has one (what its instructions do
  cheaply), a DSL has one, a constant-time dialect can have a smaller one
  that leaves out every rule whose timing depends on data.
- **Rules can be found by machine.** A candidate rule only needs a proof. So
  a tool can enumerate small terms, keep the pairs that agree on test inputs,
  prove them by a bit-level decision, and keep those that lower the cost.
  Not early work, but the design leaves the door open at no cost.

### 4.1 A fact every spelling reaches: bytes joined into a word

A word read from a span a byte at a time can be written many ways: the
shifts before the ors or between them, the ors nested left or right,
either operand first, the bytes loaded in any order. A rule from each
shape to one load would be a list of shapes, and the next program would
have another. What is built instead is one fact that all of them reach
(`function_ir_rules.hthr`, rules 29 to 33):

> `Joined(o, f, i, n, sh)`: the word `o` is the `n` bytes of buffer `f`
> from the index `i`, the first the most significant, shifted left by `sh`
> (`buffer_join`, in `function_ir.hthr`).

- A byte load is a join of one byte, unshifted.
- A shift of a join is the join shifted further.
- An or of two joins is the longer join where the two are side by side:
  the second starts in the buffer where the first ends (two orders between
  the index words, §5.1, say so as numbers), and the first is shifted past
  the second's bytes. Either operand may be first.
- Four bytes unshifted are the word one load of four bytes reads at that
  index, with its bytes swapped: a word that is such a join and the
  widened swap of such a load are the same word, so the join is a move.

Each is a clause with a short proof over two lemmas (joined bytes split
anywhere, and four joined are one load swapped). Nothing in them names an
order of evaluation, so the same four rules take a word assembled in any
of the ways above, and a join of two, three or five bytes is the same fact
at another count: a rule for a two-byte or an eight-byte load, or for the
little-endian order, is one more clause against the same fact.

It is a fact about the buffers, so it lives with the loads remembered
(§3.2) and is forgotten where they are. The search that finds joins is a
few lines of the walk that already keeps ranges and orders
(`function_ir_learn.hthr`, `Seen::meeting`); where four bytes are joined
and the code has no load of the word, the search asks for one, and the
stage that inlines puts it after the last of the byte loads
(`Sites::Put`, which may add nodes that only compute, at new ids, and so
needs no law beyond inlining's). The next walk then finds the join a move
of the load's word, and the sweep takes the byte loads, the shifts and the
ors.

The lowering takes a load of four bytes only where the path knows the
first and the last byte inside the span, which is what the tests of the
byte loads said before they went: the comparison of the base and that of
the last byte's index stay, each with its bit written after it (§5.1), and
the comparisons of the bytes between are dropped with their sums once no
load reads them.

### 4.2 Bytes stored from a word: one store

A word stored a byte at a time is the same design turned round, with
facts of its own (`function_ir_replay.hthr`, `function_ir_rules.hthr`
rules 40 to 43):

> `Low(x, w, sh)`: the low byte of `x` is the low byte of `w` shifted
> right by `sh`. `Split(v, x0, x1, x2, x3)`: the four bytes of the 32-bit
> word `v`, the lowest first, are the low bytes of `x0` to `x3`.

- A word narrowed to a byte and widened keeps its low byte (40), and a
  shift right under it adds to the shift (41).
- Bytes at shifts 24, 16, 8 and 0 of `w` are the split of the swapped low
  half of `w` (42), and at 0, 8, 16 and 24 of the half itself (43).

A store differs from a load in what lies between: the stores change the
buffer, so the four cannot be checked one at a time against a fact about
it. The replayer holds them back instead (`Step::Holding`): a node that
touches no buffer computes the same before a store as after it, so the
stores of a run of pure nodes may all be written at the run's end, and
there they are paid as they were or, where the facts have the split and
the indexes `i, i+1, i+2, i+3` as numbers, as one `WideStore(4, …)`
(`Paid::Together`, `Four::stores_word`). The wide store takes the place of
a load of four bytes at the first index that must follow the stores: the
load's equation is what the store leaves, so the store's output is the
load's word and nothing after it changes. The run is a flat one, a
composition of leaves with no ports, replayed as one list of nodes and cut
again into leaves (`Plan::Flat`), so that the wide store is last in its
leaf with the half and its swap before it, which the lowering asks
(`Lowered::wide_store_at`: the index tested below the length and some
`index + 3` too, over the k-byte lending laws).

The compiler's moves are those of the load (`function_ir_optimize.hthr`):
`find_stores` puts the half, its swap and the load after the fourth store
(`Sites::Put`); `find_paid` is the replay, its derivations those above and
the indexes' row from each index's test against the length (rules 20, 27,
28 and 24, as the load's join reads them); then the walks sweep the
shifts and narrowings, drop the tests of the three indexes no access
reads, and read through. A group at a time, as long as one is found. The
search is a recognizer of its own, not a part of the walk that keeps
ranges: what it needs of the indexes is the tests the walk already left
written.

A word loaded big-endian and stored big-endian is swapped twice: `BSWAP`
after the load, widened, narrowed again and swapped before the store. Rule
44 says the second swap is the word loaded (a 32-bit word widened and
narrowed is itself, and a swap of a swap is the word), and the walk that
decides tests writes it as a move (`Seen::replaced`); reading through
gives the store the load's word, and the sweep takes both swaps. A copy
of a word between big-endian spans is one load and one store.

Four stores whose run is not flat to the end of its composition, or two
groups whose runs overlap, are left as they are.

## 5. Requests: asking for a proof

A move may need a fact about the values at its place: this index is below
that length, these two indexes differ, this word is below 2^32. A
**request** is that proposition, stated over the values in scope at the
place.

The replayer never searches. The plan carries an answer with each request,
and there are five kinds:

| Answer | What it is | Cost | In the brief's words |
|---|---|---|---|
| **In scope** | The fact is already at the place: a branch condition above it, the equation that defines a value, a requirement of the function, an invariant of the loop around it | An index | "immediately available" |
| **Decided** | A verified analysis proves it by evaluation: a range, known bits, "this is that base plus a constant" | One evaluation step per value | "how a typical optimizer checks things" |
| **Proved** | A proof found outside by a tactic under a budget (`omega`, `bv_omega`, `simp`), checked by the kernel | A search, bounded by fuel | "found by a fuel-search" |
| **Required** | The fact becomes a requirement of the optimized function, and each caller owes it at its call | Nothing here; a request at each caller | "work abstractly" |
| **Tested** | Decidable at run time and unproved: test once, branch to the fast copy or the plain one | A test and a second copy | (versioning) |

If none applies, the move is not made, and the code is the plain code.

**Storing what was learned**, in two forms, both checked:

- *Abstract values in the plan.* The searcher attaches to each value what it
  found out about it (its range, its known bits). The replayer checks each
  one from the values it was computed from, one step, no fixed point. A
  loop's invariant is stated in the plan and checked to hold at entry and to
  be kept by a pass. So an analysis is run once, outside, and what the kernel
  sees is its result with enough written down to check it in one sweep.
- *Summaries of functions.* What a function's result is bounded by, which
  bytes it may store to, what it requires. Published beside its compiled
  code like any theorem, kept in the module's image, and recomputed only
  when the function changes. A caller's request about a callee's result is
  then answered In scope.

**Required is the modular answer.** The optimized code is proved to agree
with the function wherever the requirement holds. A caller that calls it
owes the requirement, which is a request of its own with the same five
answers, and so on outward. The record functions already work this way for
one fact: `Stored::Holds` (the span holds the record under its length word)
is a requirement the generator threads through every call. The length tests
in SHA-256 go because `Holds` puts "the length word is at least the record's
size" in scope, and the range of each offset is Decided.

**Requests the compiler could not answer are reported, largest first.**
Something like:

```
Sha256::run: 256 length tests would go
  wanted:  Sha256::stored().layout.size <= length
  give it: a requirement on `run`, or a theorem tagged as a fact about it
```

The programmer answers with a theorem, and the next build uses it. The
compiler asks, a person or a tactic answers, the kernel checks. An
optimization report in a conventional compiler says what it failed to do;
this one says what proof would let it.

### 5.1 How a fact reaches the lowering: it is an equation in the code

A test that goes leaves a load with no test above it, and the lowering
takes a load only where the path knows its index below the buffer's length
(`File::bounded`). So what the replayer proved has to arrive there, and it
does so without a new construct and without a second analysis in the
lowering.

A function's meaning is the valuations that satisfy its nodes' equations
(`Function::Runs`), and nothing in that meaning says an id has one
equation. So a fact is written as one more: after
`UnsignedLessThan(64, c, i, n)`, the node `Const(1, c, 1)` says the same
bit is one, and the two hold together exactly where `i` is below `n`.

- *Adding an equation the others imply keeps every run.* That is the law
  the replayer already has for `Derive` and `Emit`: the conclusion of a
  rule whose premises are facts is a fact, and a node among the facts may
  be written into the code.
- *Dropping one keeps every run too*, trivially, so a pass that does not
  understand an assumption may lose it and stays sound. What is lost is
  only speed: the lowering refuses the load and the function stays as it
  was.
- *The lowering reads it for free.* A comparison placed `Folded` emits
  nothing and is known as `Compared`; a one-bit constant placed `Folded`
  emits nothing and is known as `Truth` or `Falsity`, which is what an arm
  taken would have told it. `File::bounded` is unchanged.
- *A requirement is an assumption nothing in the function implies.* A
  function whose body assumes `K <= length` has no run where that fails, so
  a caller that has a run satisfied it, and the theorem about the compiled
  program is about the runs the source has. Required needs no mechanism
  beyond this one; what it needs is the producer stating the requirement
  and its own proof of the run using it.

The facts themselves are wider than nodes by one kind so far,
`Within(id, low, high)`: a word's value as a number lies between two
literals. Ranges are not an analysis built into the replayer. They are
rules like any other, a theorem each (a constant's range, a sum's where it
cannot wrap, a shift's, a narrow value's, the two a branch's condition
gives its arm), found among the facts by entailment: a premise
`Within(id, low, high)` is met by any known range inside it. The searcher
runs whatever analysis it likes and writes down only the derivations a
decision needs, so the kernel replays a few steps a test and never a fixed
point.

Learn is then three things. An arm starts from the facts before the
conditional and its condition as a constant. A comparison whose operands'
ranges decide it derives that constant (a rule). And a conditional on a
bit the facts say is constant is its arm (`Plan::Arm`).

Ranges decide more than tests. A word narrowed and widened again is
itself where its range is within the narrow width, so the two resizes are
a move (`narrow_back`), which reading through and the sweep then remove.
The ranges that makes useful are a byte's and a word's joined of bytes: a
load's word is below 256, which the replayer states of every load and
store itself (`Facts::learn`: a load is not an equation among the facts,
so no rule could take it as a premise); an or is at most its operands
added, an and at most either (`within_or`, `within_and`).
A checked read of a byte is narrowed to leave its conditional and widened
after it, so this is what the generator writes around every byte, and it
goes where the test does.

A loop's body is replayed from no facts, since a pass may start from any
state, with one exception that needs no invariant to be stated: a state
word whose next value is itself keeps its range through every pass, so the
body starts from the ranges of those inputs and the loop's outputs keep
them (`Facts::carry`, `loop_kept`). A span's length handed round a loop is
such a word. A range of a word a pass changes (an index that counts) is
the loop law's to carry (§6), and is not built.

**Orders.** A range bounds a word by constants, which says nothing of an
index a caller computed: `base + 4 * i` against a length is decided by no
range of either. The facts therefore include orders between two words,
`low + add ≤ high + more` with the words read as naturals
(`Fact::AtMost`, `Order`), and an order is known where a stronger one
between the same two words is. A bit taken gives the order of its
comparison's operands (`order_set`, `order_clear`); two orders through a
common word join (`order_join`); a word that is another and a constant
added is ordered with it on both sides once an order shows the sum did not
wrap (`sum_tested_low`, `sum_tested_high` from the wrap test's own bit,
`sum_roomed_low`, `sum_roomed_high` from room under a third word); and a
comparison is decided where an order between its operands is known
(`ordered_below`, `ordered_not_below`). This is ABCD's inequality graph
(Bodik, Gupta and Sarkar, PLDI 2000: a bounds check goes where a path of
constraints leads from the index to the length), with the path written
down as the derivation the replayer checks, so the search that finds a
path is not trusted (`Ordered`, `Seen::ordered` in
`function_ir_learn.hthr`).

**Tested, as built.** A function's lengths are its parameters, and nothing
in the function bounds them, so its length tests are decided only under an
assumption. The answer built is Tested: a stage that puts fresh nodes and
a conditional at the function's entry, both arms the body
(`function_ir_guard.hthr`). It is sound with no premise, because nodes that
only compute can always be satisfied, and it learns nothing; the arm the
test's bit takes simply starts with that bit as a fact, and the replayer
derives the rest. What to test is the search's to choose: a parameter that
words are compared below is a length, and the least value deciding every
such comparison is the bound (`Function::guard`).

Where the words compared below a length are one word and constants added
(the bytes of a word of a span, at `base`, `base + 1` and on), no constant
bounds them and the test is of the base itself: the words `base` is
computed from are computed again at the entry, the greatest constant and
one are added, and the test is that the sum did not wrap and is at most
the length (`span_tests`; only a base a few pure nodes from the
parameters is taken, and only one compared more than once, since a single
comparison is its own test). The body still computes its own `base`. The
pass that reads through copies finds that a repeat of the entry's
(`Again`), after which what the test's bits say of the entry's sum is
said of the body's, and each byte's test is decided by the orders above.

The test is the first stage a function goes through, before inlining. The
arm for a span too short is then the function as it was written, its calls
still calls, and inlining, tidying and deciding all work in the other arm
alone. A test put after inlining holds the inlined body twice, and that
copy is what the planner, the emission's statement and the code size each
pay for; put first, the plain copy is the small one. The search still has
to see the inlined body to know what to test, so it inlines and tidies a
copy with no test first and asks that (`Function::find_guarded`). A
function small enough to be inlined gets no test of its own: whoever it is
inlined into tests for it, and the test of the callee it would have
carried is decided there.

Required is the answer that removes the test: the callers prove the bound
and the function is specialised under it. It needs a law this one does
not have (agreement under a premise on the arguments, and a plain copy of
every function a specialised one reaches for the caller that cannot prove
it), and is the next step for these tests.

This builds on what exists: facts as propositions with several producers,
searched cheapest first, with a budget, is the facts-on-demand prototype
(`docs/native/facts-on-demand-design.md`), and the request from a generator is its
`Synth`. What is new is that requests are tied to places in a plan, that
Required and Tested exist, and the report.

## 6. Loops: one law, many optimizations

A conventional compiler has a pass each for keeping memory in registers,
strength reduction, moving invariant code out, hoisting checks, unrolling.
Here they are one law with different choices of a relation.

**The law.** A loop over state S with step s may be run as a loop over state
T with step t when there is a relation R between the two states such that R
holds at entry, a step of t from a state related to an S state lands in a
state related to s's step and exits when it does, and the result is read
back through R. That is a simulation, and the library has the diagrams for
it (`lib/std/relation/transition.hthr`).

**The instances**, each a choice of R:

| Optimization | T is S with | R says |
|---|---|---|
| Fields in registers | some of the buffer's fields also held as words | the buffer with those words stored back is S's buffer |
| Strength reduction | one more word `j` | `j = 4 * i` |
| Invariant code out of the loop | one more word `v` | `v` is the value computed from the loop's inputs |
| A check hoisted | nothing more | a fact, such as `i <= n`, which then answers requests inside the body |
| Unrolling | nothing more | one step of t is two steps of s |

The first row is the largest step for SHA-256. In this design it is not a
special pass. The plan says which fields to lift, the step t is the old body
after the memory rules have forwarded each load from the word that holds it,
and the stores happen once at exit. What is new to prove is the law, once.

The last column is also where invariants come from for requests: R's facts
are In scope for every move inside the body.

## 7. The machine level, and the search

**The machine level already has its plan**: the placement. Growing it means
letting the verified lowering accept more plans, each a case of its one
theorem:

- save round a call only the registers the plan names, a register left
  unsaved being empty afterwards so that a later read of it is a refusal;
- a frame sized by what the function saves, and none for a leaf;
- values that live across a call placed in kept registers;
- instruction forms: a 32-bit move to narrow a word in place of two shifts,
  constants loaded at their size, compare and branch fused.

Some forms need instructions the machine model does not have: a byte swap
for the word read, a rotate, the 32-bit moves. Each is a line of trusted
model (§10).

**The search**, in three stages, none of which changes a proof:

1. *Fixed strategies*, written as Heather functions: inline a small callee,
   apply rules bottom up until nothing changes or a budget ends, forward
   stores to loads, lift the fields a loop reads and writes.
2. *Equality saturation* over the pure values of a region, with the control
   structure kept as a skeleton (the acyclic e-graph Cranelift uses). The
   e-graph library (`lib/std/data/egraph.hthr`) already records why each
   pair of classes met, and that explanation is the list of Rewrite moves.
   The cost function is the instruction counter of the standard benchmark.
3. *Rule discovery and superoptimization* of short sequences, feeding the
   rule table.

Where the searcher runs is open. Written in Heather it is evaluated by the
generator, and compiled natively once the compiler compiles itself, at which
point the optimizer is one of its own customers.

## 8. SHA-256's list in this design

The steps the review of 2026-11-14 listed, and what each one is here:

| Step from the review | What it is in this design | New proof it needs |
|---|---|---|
| Save only what is live; no frame for a leaf | Machine plan | Two cases of the lowering theorem |
| Inline a small callee | The Inline move | Its law, once |
| Narrow by a 32-bit move; small constants | Machine plan (instruction forms) | One lemma each about the x86 model |
| Read a word as a word | A rule: four byte loads joined are a word load swapped | The rule (the equation is in `stored_words.hthr`), a load node and its lowering |
| Drop a length test `Holds` proves | Learn, with the request answered In scope and Decided | The range domain's soundness, once |
| Fields in registers across a loop | Restate a loop, with the memory rules | The loop law, once; three memory rules |
| Rotates and other idioms | Rules | A short theorem each |
| Vector and SHA instructions | A rule table for a target with those instructions, later | Model growth, Minus's call when it comes |

Six of the eight need a proof once and then nothing per optimization. The
list was written before the design, and it falls into the design's parts
without a special case.

## 9. Order of work, and what is built

1. **Live-only saves and leaf frames.** Machine plans; the largest single
   share of the counter; independent of everything else.
2. **The replayer at FunctionIR** with Rewrite, Share and Drop, and the rule
   table. Acceptance: the folding pass restated as rules, and the rotate
   rule added as the first new one. The probe before it is done (§3.2).
3. **Inline.**
4. **Requests** with the answers In scope, Decided and Required, and the
   range domain. Acceptance: SHA-256's length tests go, with no change to
   its source.
5. **Memory rules and the word load.**
6. **The loop law**, then fields in registers.
7. The report of unanswered requests, Proved and Tested answers, then the
   e-graph searcher.

Each step is its own pull request and states instructions per block before
and after, for SHA-256 and for the scanner (a pass lands with its counter).
The SHA-256 source may change where it can be improved, but it is not tuned
by hand for speed: it is the dogfood for these steps (Minus 2026-11-14).

| Step | State |
|---|---|
| 1, live-only saves | built: `Place::Spilling`, `File::plan_call`, `File::called` (`function_ir_lower_calls.hthr`) |
| 1, leaf frames | not built |
| 2, the replayer | built: `function_ir_replay.hthr`, rules in `function_ir_rules.hthr`; the folding pass is not yet restated as rules |
| 3, inline | built, and run by `compile-x86`: §9.1 |
| 4, requests | built for ranges, with the answers In scope, Decided and Tested: §5.1, §9.1. Required, and a range of a word a loop changes, are not |
| 5, memory rules and the word load | built for loads: a narrowing within its range is a move; loads since the last store are facts; orders between words decide the tests of a word's bytes under one test at the entry; bytes joined into a word are one load (§3.2, §4.1, §5.1, §9.1). Built for stores: four byte stores of a word's bytes at indexes in a row are one store, held back past the pure nodes between them (§4.2). A store that passes a load, and the two swaps of a word copied big-endian, are not built |
| 6 and 7 | not built |

### 9.1 What is built, as built

**One law a function.** `function_ir_stage.hthr`: a `Stage<P>` rewrites a
function by a plan over its callees as the stage left them, and owes
`Rewrites(callees, old, new)`, that the new function may do whatever the
old may. `Stage::run_sound` lifts that to programs once, for every stage.
`Stage::then` makes two stages one (so a pass reads callees every pass has
been over, and a program's rewriting is stated once a function), and
`Stage::maybe` adds the plan that leaves a function as it is.
`ProgramRewrites(old, new, f)` is what a compiler lowering `new` owes for a
theorem about `old`.

**The passes.** Inline is a stage of its own (`function_ir_inline.hthr`):
the callee's body with its ids raised above the caller's bound, parameters
bound by moves from the arguments, the result by a move back. The same
stage puts new nodes after a leaf (`Sites::Put`: nodes that store nothing
and can be evaluated, at ids above the function's bound), which is how
code no node of the function computes yet comes to be there for a rule to
equate with what the function does compute: the word load beside the four
byte loads it replaces. The replayer
is a stage (`replay_stage`), and tidying is the replayer twice
(`function_ir_tidy.hthr`): once reading every node through the moves
before it (`Step::Swap`, `Plan::Args`, `Plan::Inputs`), once dropping what
nothing reads. Tidying is not polish. The lowering names a buffer by its
home, the address and length the function was lent, and takes a load only
where an arm compared the index with that very length; an inlined body
reads moves of them, and is refused until it reads through.

**Emptying is a program's, not a function's.** A callee inlined everywhere
is called by nothing, and its code would be emitted all the same.
`function_ir_prune.hthr` makes every function the exported ones do not
reach one constant (`prune`, keeping each function's number, parameters and
count of lent spans, so the program lists and lowers as before), and
`prune_rewrites` is `ProgramRewrites` at a function that is reached, given
that the reached ones call only reached ones (`program_closed`). It is not
a stage: a stage's law is every function's, and an emptied function does
not do what the old one did. The walk that finds the list
(`program_reached`) is not trusted; the certificate states the list as a
literal and checks closedness by evaluation.

**Ranges, and the test at a function's entry (step 4).** The replayer's
facts are node equations and ranges (`Fact::Within`), its rules derive a
range from ranges and a comparison's bit from two (`function_ir_rules.hthr`),
`Plan::Arm` replaces a conditional on a decided bit by its arm, and a
decided bit a load or a store needs is written after its comparison as a
one-bit constant, which the lowering folds into what an arm taken would
have told it (`File::know_bit`). `function_ir_guard.hthr` is the stage that
tests at the entry, and `function_ir_learn.hthr` the search: one walk that
keeps each word's range and writes down only the derivations a decided
comparison needs. §5.1 has the reasons.

**The search is not trusted, and is evaluated.** `function_ir_optimize.hthr`:
`optimize_stage()` is two stages in turn: the test at the entry, with a
plan or none; and then moves, each an inlining or a replay
(`Stage::or`), as often as there are plans (`Stage::many`: a list of
plans, each over the function the one before made, no plan being the
function itself). How many moves run, in what order and what each is for
is therefore the search's, a function at a time, and a new use of the
replayer is a new search and no change to the stage or its theorem. The
searches the compiler runs after inlining are, in order: read through
copies and repeats (`find_copied`), drop what nothing reads
(`find_swept`), decide tests and write the narrowings that are moves
(`find_learned`), and the first two again. Reading through comes before
deciding because a word the entry's test computed and the body's own
computation of it are two ids until then, and after it because a
narrowing made a move is one more copy to read through. Each search is a
method of the function the plans before it made (and the ones named
`…_past` work only past a test). `compile-x86` evaluates them a
function at a time, callees first, and a search at a time, reads each
answer back as source (`function_ir_spelled.hthr`:
the spelling is numbers, a character's code or a marked number the compiler
writes in decimal, because a decimal digit made in Heather is a long
division and a function's source is mostly numbers), and states plan and
function as literals; the certificate's statement is that the stage
makes the one from the other, checked by evaluation, a plan of a function
a statement. `Stage::many_made` joins the moves' statements from the
last, `optimize_made` joins those with the test's into
the function's, and `Stage::run_next` joins the functions' into the
program's. A plan a statement keeps each statement well inside the
kernel's fuel, and a refusal names its plan.

Every read, a search's or the planner's, the emission's and the bytes',
is remembered in the store beside the module images, keyed by the text
it stands on (the binary's elaborator and kernel, the sources, every
module defined before it, the name read), and written only once the
certificate it went into has checked (`crates/cli/src/native/answers.rs`).
Nothing read is trusted, so a stale answer could only be a certificate
that does not check. A module is elaborated only when a read misses, so a
compile over the store a first one wrote evaluates and elaborates none of
its probes, and costs what loading the library and replaying the
certificate do (issues/optimizer-search-answers-memo.md).

A function is inlined and tidied with no test first. Where the search then
asks for a test, the function is made again with the test first, and that
is kept where it is within the search's room and the lowering takes it
with the planner's placement (`Function::fits`, and the placement with
which the lowering takes it, `…_opt_placed`, which is then the program's
placement of that function and is not planned again); else
the function with no test and whatever its own tests decide; else that
function as tidied; else the function as it is. Then the unreached functions are emptied, and the
two facts compose (`ProgramRewrites::then`) into the one the return
theorems take, at each exported function. Those theorems take the two
programs apart
(`compiled_returns_written_through` and its kin): the lowering and the
checks it needs are of the program made, the run is the published one's.
`HEATHER_OPTIMIZE=off` turns the passes off.

**Limits, each a next step.**

- A function is rewritten whole or not at all. One refused call site (the
  planner out of registers in a loop, issues/function-ir-planner-register-pressure.md)
  keeps the function as it was; a search a site at a time would keep the
  rest.
- What is inlined is every callee no larger than a constant, into a
  function no larger than another (`Wanted::usual()`). The second is there
  because a function's rewriting is one statement and the kernel's fuel is
  a statement's; stating a large function a region at a time removes it.
- Only a program that is lent spans is optimised. One of words alone is
  lowered by `lower_program`, whose theorem is over another relation
  (`program_callees`).
- An emptied function is still a function: a constant and a return. A
  program with them removed renumbers its calls, which is a rewrite of
  every caller and a theorem this one does not give.
- Tidying leaves empty regions where it dropped nodes; they cost nothing in
  the code and something to read.
- A function tested at its entry keeps its plain arm's callees alive, so
  fewer functions are emptied, and each such function tests again what its
  caller tested. Required removes both (§5.1).
- A test at the entry of a function called with an index is paid at
  every call: on SHA-256's loader of a big-endian word it costs most of
  what the four tests it decides did. Its worth is the shape it leaves,
  four loads with no test between, which is what the word load replaces;
  the test itself goes to the callers with Required.
- The order search is small on purpose: a base is taken only where the
  length it is compared with is the parameter itself, a sum of a sum is
  not flattened, a constant in the words a base is computed from is not
  linked to the body's (`Again` leaves constants alone), and orders are
  not carried round a loop.
- A range is not carried for a word a loop's passes change, so a test of a
  counting index against a length stays. A table read as a chain of tests
  (SHA-256's constants) stays until the table is a node.
- A narrowing stays in two places. Under a test that is not decided, the
  byte leaves the conditional through a port eight bits wide, and what is
  widened after it is one of two arms' values: it goes when the test does
  (the loop law, or Required), or with a rule that widens a port, which is
  not built. Before a byte store, the word narrowed is any word and the
  store reads its low byte alone: four of them go with the word store
  (§4.2).
- The planner and the emission cost a function more than in proportion to
  its size, and the largest function sets the compile's peak memory
  (issues/compile-x86-address-space-margin.md). A kept function is
  planned once now (the placement the lowering was asked with is the
  program's), but planned and emitted inside that one read.

**What it buys, as a shape** (`scripts/bench-native` counts instructions
exactly; its saved baseline has the numbers, and the pull requests record
them as they were measured). On SHA-256's compression, written as methods
that call one another, inlining removes about seven calls in ten and with
them about a sixth of the instructions executed; what remains is dominated
by loads and stores of words in the lent spans and by the register moves
around them, which is steps 4 and 5's ground. The scanner, which has few
small callees, gains a few percent. Code size grows with inlining and
comes part of the way back with emptying.

Step 4 decides most of the length tests outside the constants' table and
removes about a tenth more of the instructions executed. Code size grows
again: each tested function carries its plain arm, and the callees that
arm calls are no longer emptied. Most of the compares that still run are
the table's chain and the tests of indexes that count in a loop.

The narrowing rule removes the two shifts after every byte loaded past a
decided test, a few percent of what ran, and a little code with them. What
a word read a byte at a time still costs is the byte accesses themselves,
the address formed for each, and the shifts and ors joining them, which
is the word load's to remove.

Most of the byte loads of a block run in one function, the loader of a
big-endian word at an index, which is too large to inline and is called
with indexes its callers compute. The entry test there removes the four
tests a call ran and adds its own, a gain of a percent or two; what it
buys is that the loads are then provably in bounds together.

With them in bounds together, the four byte loads, the shifts and the ors
are one load and a swap (§4.1). The compiler runs, after the searches
above and only where a join is found: put the load (`find_worded`), decide
again (which finds the join a move), read through, sweep, then decide and
sweep once more, which drops the comparisons no access reads any more. It
keeps the result where the lowering takes it and the function before it
where not.

The word store (§4.2) runs after it, with the same keep-where-lowered
rule. On SHA-256's compression every group of four byte stores becomes one
store (the moves of the working variables and the words a block stores),
which removes about three in ten of the instructions a block runs: the
stores themselves, and the shifts, narrowings, sums and tests that fed
them. The scanner's token records are stored the same way and gain about
a fifth.

That reaches the loader and each function it is inlined into at an index
that is a word. Two places it did not reach, and what does (rules 34 to
39). A word read at a constant offset: its bytes' indexes are the constant
and constants added, and no order from a constant has room for them. And
a loop whose body the loader is inlined into: the loader's own entry test
stands there, a sum compared with its operand and with the length, the
two or'd, and the walk decided neither the first nor the or. What decides
them is what a range says. A sum whose operand's range has room for the
constant below a word's top is the two as numbers: the third way a sum is
known not to wrap, beside a test of it (25, 26) and an order with room
(27, 28). A difference that cannot borrow is within its parts' bounds,
crossed, which an index that counts down needs. An or of bits is clear
where both are and set where either is. With these a join at a constant
offset is found as one at a word is, and a loop that moves words keeps no
test in its body where its own bound gives the index a range: a pass is a
word loaded and a word stored.

## 10. Machine instructions added for the optimizer

Minus, 2026-11-14: instructions may be added to the machine model as steps
need them, each checked to be formalized correctly, with a summary kept.
Vector and SHA instructions stay a separate decision. This table is that
summary; a row is added in the pull request that adds the instruction.

A row's check is: the manual's section for the instruction and each form,
the encoding compared byte for byte with an assembler's, and the model's
result compared with the real CPU's over edge operands and random ones
(flags included where the model states them, and left undefined where the
manual does).

| Instruction and forms | Used by | Model | Checked how |
|---|---|---|---|
| `MOV r32, [base]` (REX `8B /r`, every base and destination; SIB for RSP and R12, a zero displacement for RBP and R13) | a load of four bytes from a lent span (`WideLoad(4, …)`), step 5 | `DwordLoad`, `DwordLoadStep` (`x86_64_data_read.hthr`): four bytes read low first, the destination's upper half cleared, no flag changed; all four addresses below the canonical boundary | SDM Vol. 2B, MOV. Bytes of all 256 forms equal to `as`'s under `{rex}`. On the processor: edge and random operands, the destination holding other bits before, RSP-class and RBP-class bases, flags read back unchanged |
| `MOV [base], r32` (REX `89 /r`, every plain base and source) | a store of four bytes (`WideStore(4, …)`), over the k-byte lending laws; the optimizer's word store (§4.2) | `DwordStore`, `dword_store_step` (`x86_64_store.hthr`): the source's low four bytes written low first, nothing else | SDM Vol. 2B, MOV. Bytes of all 192 forms equal to `as`'s. On the processor: the four bytes and the twenty around them compared, flags unchanged |
| `BSWAP r32` (REX `0F C8+rd`, every register) | the swap after a load of a big-endian word (`ByteSwap(32, …)`) | `Bswap32`, `bswap32_value` (`x86_64.hthr`): the low four bytes reversed, the upper half cleared, no flag changed | SDM Vol. 2A, BSWAP. Bytes of all 16 forms equal to `as`'s. On the processor: edge and random operands with the upper half set, a register past R8, flags unchanged |
| `MOV r64, [base + index*8]` (REX.W `8B /r` with a SIB byte; no RBP or R13 base, no RSP index) | a read of a constant table placed in the code (`TableRead`), the constant-tables pull request | `IndexedWordLoad`, `IndexedWordLoadStep` (`x86_64_data_read.hthr`): eight bytes read at the base and the index shifted by three, added as words; no flag changed | SDM Vol. 2B, MOV, and Vol. 2A §2.1.5 for the SIB byte. Bytes of all 3,360 forms equal to `as`'s. On the processor: random indexes, an index with high bits set and a negative one (the sum wraps as the model's does), R12 as base with R13 as index, flags unchanged |
| `CMP r64, imm8` (REX.W `83 /7 ib`, every register) | a branch on a comparison against a constant that fits the sign-extended byte (`CmpRight::RightImm8`, `File::cmp_right`), the compare-fusion pull request | `CmpRI8`, `execute_cmp_immediate` (`x86_64.hthr`): the flags are `sub_flags` of the register and the immediate sign-extended to 64 bits; no register changed | SDM Vol. 2A, CMP. Bytes of all 16 forms, at a positive and a negative immediate, equal to `as`'s. On the processor: six edge immediates against twelve edge operands, ten random immediates, 640,192 random operands; CF, PF, AF, ZF, SF and OF read back by PUSHFQ |
| `CMP r64, imm32` (REX.W `81 /7 id`, every register) | the same where the constant needs the sign-extended doubleword (`RightImm32`) | `CmpRI32`, `execute_cmp_immediate`: as `CmpRI8`, the immediate sign-extended from 32 bits | SDM Vol. 2A, CMP. Bytes of the 15 forms past RAX equal to `as`'s; for RAX `as` writes the short `3D id`, and the model's `48 81 F8 id` is what `objdump` reads as `cmp $imm32, %rax`. On the processor: as `CmpRI8`, with 0x80000000 and 0xffffffff among the edge immediates |
| `MOV r32, imm32` (REX `B8+rd id`, every register) | a constant whose upper half is zero, in place of the ten-byte `MOV r64, imm64` (`mov_constant`, `backend_words.hthr`) | `MovRI32` (`x86_64.hthr`): the immediate zero-extended to 64 bits, no flag changed | SDM Vol. 2B, MOV, and Vol. 1 §3.4.1.1 for the cleared upper half. Bytes of all 16 forms equal to `as`'s under `{rex}`. On the processor: five edge immediates and eleven random ones over a destination holding twelve edge words and 640,000 random ones; flags read back unchanged over eight flag states |
| `MOV r32, r32` onto itself (REX `89 /r`, the register in both ModRM fields, every register) | the settle of a 32-bit value: after a 32-bit sum, difference or left shift, and a word narrowed to 32 bits (`settle_code` at width 32), where it was `SHL r, 32; SHR r, 32` | `MovSelf32`, `mov_self32_value` (`x86_64.hthr`): the low half kept, the upper half cleared, no flag changed | SDM Vol. 1 §3.4.1.1 (a 32-bit result is zero-extended into its register) and Vol. 2B, MOV. Bytes of all 16 forms equal to `as`'s under `{rex}`. On the processor: 8 edge and 1,000,000 random operands with the flags preset two ways, flags read back unchanged |
| `ROR r/m32, imm8` (REX `C1 /1 ib`, every register) | `RotateRight(32, …)`, a rotation of a 32-bit word by a count below 32 | `RorRI32`, `ror32_value`, `ror32_flags` (`x86_64.hthr`): the count masked to five bits, the low half rotated right and the upper half cleared (at a masked count of zero too); at a nonzero count CF is the result's bit 31, OF undefined (the manual defines it at a count of one only), SF, ZF, AF and PF kept; at zero no flag changes | SDM Vol. 2B, RCL/RCR/ROL/ROR (the five-bit mask, Flags Affected). Bytes of all 16 forms at count 7 equal to `as`'s (`as` writes `D1 /1` for a count of one, which the model does not use). On the processor: 8 edge operands at counts 0, 1, 7, 31, 32, 33 and 255, then 300,000 random operands at each, flags preset two ways: values, CF, the four kept flags, OF at a count of one, and the count-0 cases clearing the upper half and changing no flag |
| `TZCNT r64, r64`, `LZCNT r64, r64`, `POPCNT r64, r64` (`F3 REX.W 0F BC/BD/B8 /r`, every destination and source) | `Apply(Ctz/Clz/Popcount, 64, …)` (`function_ir_operation`, a row of one instruction from wherever the operand is held), so `owned fn`'s `x.ctz()`, `x.clz()` and `x.popcount()` at every width (`Prim::nodes`: a marker bit at the width for a narrow `ctz`, the extension's zeros subtracted for a narrow `clz`) | `BitCount(op, d, s)`, `CountOp::value` (`x86_64.hthr`, decoded through the foreign path): `BitVec::ctz`, `clz` and `popcount` of the source (`bitvec_count.hthr`), total: 64, 64 and 0 at zero; all flags undefined (the model states none, as for `IMUL`) | SDM Vol. 2B, TZCNT, LZCNT and POPCNT (the F3 prefix; without it `0F BC`/`BD` are BSF/BSR, undefined at zero, which the decoder refuses). Bytes of all 768 forms equal to `as`'s. On the processor: 9 edge operands, all 64 single-bit words and 3,000,000 random ones (a third thinned to few set bits) against reference loops |
| `NOT r64` (REX.W `F7 /2`) | XOR with an all-ones word | `Not64` complements the destination and preserves flags | All 16 registers matched GNU `as`. Checked 16 input words on RAX against the CPU with CF, PF, ZF, SF and OF initially clear. |
| `OR/AND/XOR r64, imm8/imm32` (REX.W `83/81`, extensions 1/4/6 respectively) | a literal equal to a sign-extended byte or doubleword | `LogicRI8` and `LogicRI32` sign-extend, compute the word, set SF/ZF/PF from the result, clear CF/OF and leave AF undefined | 372 encodings matched GNU `as`, excluding the long RAX forms where it picks the accumulator opcode. Checked the result and five defined flags on RAX for 384 CPU cases including both signed limits of each immediate width. |

The first three were added and first checked by the wide-access work
(`lib/_tests/std/arch/x86_64/x86_64_wide_access_tests.hthr` states the
assembler's bytes and the processor's results as theorems); the checks
above were run again, independently, when the optimizer took them in.
The 32-bit move and the rotate were added by the 32-bit settle and rotate
work (`lib/_tests/std/arch/x86_64/x86_64_narrow_forms_tests.hthr`).
The three counts were added by the bit-scan work
(`lib/_tests/std/arch/x86_64/x86_64_bit_count_tests.hthr`).

The logical forms use ordinary instruction tags, with matching readers
for native export and certificate replay. See the [encoding and flag
tests](../../lib/_tests/std/arch/x86_64/x86_64_compare_immediate_tests.hthr).
The selector tests sign extension before using an immediate. For
example, 255 takes the long form because the short form would mean −1.
A literal that fits neither form still uses a register.

An alternative for instructions with their own execution proofs
is a piece (`Asm::piece`,
`x86_64_asm.hthr`): its bytes, their length, and a theorem for what a run
over it does. `Asm::numbers` writes a piece as its bytes, and `compile-x86`
states it back as the literal piece of those bytes. The literal is the
lowering's piece by computation because a piece's measure is held as a
verdict, which is `True` at closed bytes and so has one proof, whichever
lemma measured the piece (`indexed_piece_literal`, `table_piece_literal` in
`lib/_tests/std/arch/x86_64/x86_64_indexed_load_tests.hthr`). The first
compile of SHA-256 with the word load failed for want of this: the reader
refused the piece.

### Folding an address without losing its proof

[Placement](../../lib/native/bytes_level/bytes_level_plan.hthr) can defer
a single-use shift followed by an offset. The register file records
`Scaled`, an equation relating the shifted word to its source. When
the base and source are still available, [lowering](../../lib/native/backend/backend_words.hthr)
can use one LEA at scale 2, 4 or 8. An unscaled sum can also use LEA
when ADD would first need a copy. An in-place ADD stays short.
If the destination already holds the constant in `constant + x` and
`x` is in a register, `reuse_addend` keeps that register ADD.
Commuting the sum to use an immediate would introduce a copy.

**Indexed loads.** When only the next load reads an offset, the
[planner](../../lib/native/bytes_level/bytes_level_plan.hthr) can defer
that sum as a `SumOf` fact. [Lowering](../../lib/native/bytes_level/bytes_level_lower.hthr)
requires an `IndexedAddress` proof that the available base and index
registers compute the address of the original read.

* A word read uses `[base + index*8]`. A `Scaled` fact justifies using
  the source of a deferred shift as the index.
* A byte read uses `movzx dst, byte ptr [base + index]`. The register
  must hold the actual byte offset. A deferred shift alone cannot
  supply that register.

Both proofs use the original span and memory evidence. The CPU reads
the address before writing the destination, so the destination can
reuse either input. If either register is unavailable or the pair cannot
be encoded without a displacement, the planner keeps the separate
address calculation. In a leaf that permits spills, `Top::indexed_pair`
tries both placements together after reloading the inputs. If the
load would require a spill between them, the ordinary planner takes
over. See the [word](native-benchmarking.md#reading-the-generated-assembly)
and [byte](native-benchmarking.md#indexed-byte-loads) assembly comparisons.

**Indexed read-modify-write.** The [register planner](../../lib/native/bytes_level/bytes_level_plan.hthr)
can request a single `or [base + index*8], source` by marking eight
placements folded. It first checks that the suffix and continuation
need none of the intermediate values. The [checker](../../lib/native/bytes_level/bytes_level_update.hthr)
reconstructs the prefix, including the moves that copy the loaded word
and scaled index. Equality against this prefix rules out an intervening
write or a different store address. The planner and checker operate at
leaf entry and require at most 24 more instructions to keep the whole
proof small. Longer leaves still use chunked lowering.

The proof converts both heap witnesses to the same machine address and
uses the original read and write evidence. The [x86 step](../../lib/std/arch/x86_64/x86_64_store.hthr)
requires eight readable and writable bytes, advances RIP by four and
sets the logical flags. The register file stays unchanged. Subsequent
lowering must therefore work without the eliminated results. See
[examples of refused matches](../../lib/_tests/native/bytes_level/bytes_level_update_tests.hthr)
and the [measured effect](native-benchmarking.md#checked-loop-versioning-and-indexed-or).

A separate [word rule](../../lib/native/function_ir/function_ir_rules.hthr),
`mask_after_narrow`, removes the round trip through an unsigned
`n`-bit word under AND when `n ≤ 64` and the mask is below `2^n`.
At eight bits, 255 qualifies and 256 does not. This fact applies
before instruction selection and is useful on any target.

### Loop rotation

A test at the head of a loop usually needs two branches per iteration.
For a folded unsigned 64-bit comparison, [framed emission](../../lib/native/bytes_level/bytes_level_frame.hthr)
can put the same test after the work. Compare these layouts for
`while i < n`.

```text
ordinary                        rotated
    move inputs to state            move inputs to state
                                    jmp test
test: cmp i, n                  work:
      jae exit                      run body
      run body                      move next state into place
      move next state into place
      jmp test                  test: cmp i, n
                                      jb work
exit: move outputs              exit: move outputs
```

The jump on entry is important. It handles zero iterations without
touching the input. After each iteration, the state moves fall through
to the comparison. The test reads the new state, including any register
permutation. For a run of *n* iterations this saves *n − 1* dynamic
branches. Empty input pays one extra jump. The
[measurements](native-benchmarking.md#loop-rotation) separate the
mask builder, prepared scan and CRC32 update.

Heather chooses the layout in `choose_loop`. The guard must compare
two words and branch on that exact result. The true arm must end in
one `Again`, and the false arm must be a `Leave`. Interior branches
may rejoin. Calls, nested loops and early exits use ordinary lowering.
A `TableRead` with inline entries also keeps the staged layout because
its proof cost grows with the table. Loads through a pointer can rotate.
Rotation also needs a usable register assignment and a folded guard.
The rotated pass is checked as one piece, so the current limit is 48
instructions by `Body::size`. Larger loops keep the staged proof of
their parts. This limit controls certificate work and can be revisited
when the rotated arms can be staged separately.

The two layouts share the [loop induction](../../lib/native/bytes_level/bytes_level_lower.hthr).
A `LoopRoute` proves how control reaches the first test. For rotation,
`latch_pass` proves that a taken conditional branch reaches the work
and the work returns to the test with the next state. Counting the
branch itself proves progress even if all the work folds away.
The other path falls through to the output moves. Both short and near
branches must [land on their labels](../../lib/std/arch/x86_64/x86_64_asm_runs.hthr)
after layout. The check covers either sign of the displacement.
This changes machine layout after optimizer replay, leaving source
semantics and the word rules unchanged.

## 11. Where the ideas come from

Validated register allocation (Rideau and Leroy, for CompCert) is the
planner and checker the lowering already has. Translation validation
(Pnueli, Siegel and Singerman; Necula) is the replayer's stance, made
stronger because a plan is replayed by a proved function and not compared
after the fact. Equality saturation (Tate and others; egg, by Willsey and
others) and Cranelift's acyclic e-graphs are the search. Abstract values
checked and not computed is certified abstract interpretation (Besson,
Jensen and others). Rule discovery is Ruler and Souper. The loop law is data
refinement. The request, a compiler whose optimizations name the proposition
they lack and take the programmer's theorem as the answer, is this design's
own. Deciding a bounds test by a path of orders from the index to the
length is ABCD (Bodik, Gupta and Sarkar), with the path kept as the proof.

## 12. Writing passes in Heather

Sections 12.1 through 12.6 have working examples. The later pass interfaces
are **pseudocode sketches for discussion**. The examples use the
structured [bytes-level IR](../../lib/native/bytes_level/bytes_level.hthr)
that `owned fn` targets. A routine has a tree of sequences, branches,
calls and loops. A leaf contains instructions. A loop passes values to
its next iteration with `Again` and returns values with `Leave`. We can
try these ideas without introducing a second control-flow graph.

### 12.1 Optimizations as refinement tactics

A tactic searches for evidence of a goal. An optimization searches for
a new program and evidence that it refines the old one. The goal names
the *input* program. A successful result keeps the output and its
justification together. This gives ordinary functions a useful type to
return, even when their choices are heuristic.

The [checked example](../../examples/owned-native/refinement.hthr)
uses the stronger contract required by the current owned pipeline.
[`RunsSame`](../../lib/lang/ownership/owned_optimized.hthr) preserves
the exact run at every fuel and the number of routines. This suffices
for `Refines`. A future transformation that changes the number of loop
iterations may only prove `Refines`. Using it in an owned certificate
will need a corresponding composition theorem at the lowering boundary.

```heather
record Checked(p: Program) {
    program: Program,
    correct: RunsSame(p, program),
}

fn Checked::apply({p: Program}, self prev: Checked(p),
    pass: (q: Program) → Checked(q)) → Checked(p) {
    let next = pass(prev.program);
    Checked(next.program, runs_same_trans(p, prev.program, next.program,
        prev.correct, next.correct))
}

fn choose(p: Program, cost: Program → Nat) → Checked(p) {
    let a = keep(p).apply(simplify);
    let b = keep(p).apply(merge).apply(simplify);
    if cost(b.program) < cost(a.program) { b } else { a }
}
```

To run a particular pipeline, write `keep(p).apply(merge).apply(simplify)`.
The caller owes no composition proof. Both branches of `choose` have
type `Checked(p)`, so changing the cost function cannot break correctness.
`choose_refines` proves that for every cost function. Comparing two full
pipelines costs two searches. Do it selectively, for example at a hot
loop where two placements are plausible.

**Where proofs enter.** In the example, `establish(p, plans, entries)`
returns `Option<Checked(p)>`. It calls `replay` and uses the successful
equation to apply `replay_runs_same`. A failed attempt returns `None`.
The caller can try another plan or keep the input. The example's
`wrong_mask_refused` theorem tries the very same plan on a different
mask and checks that replay refuses it.

We can use the same shape for individual facts. For example, a proposed
helper for moving a computation out of a loop could read

```heather
fn try_hoist(site, expr) {
    let stable = establish(site, Invariant(expr))?;
    let safe = establish(site, SafeToSpeculate(expr))?;
    site.hoist(expr, stable, safe)
}
```

Here `establish(site, goal)` would return optional evidence indexed by
both the program point and the proposition. A fact learned under a
branch stays scoped to that arm until a join proof justifies using it
elsewhere. Helpers can first look in the context, ask a domain or use a
bounded tactic. The signature of `hoist` exposes what must be proved.
Reserve special syntax until ordinary functions, pattern matching and
existing proof tactics show a concrete limitation.

**What runs in the compiler.** The example explores the API. The CLI
still evaluates search once and writes a compact plan. A learner's guess
can become a `Rule` or a `Using` edit. The certificate checks
that edit from the rule table and the facts at the site. It never needs
to replay the learner's search or justify a profitability decision.
Arbitrary proof-producing functions do not automatically get this
representation. A new move needs a checked interpretation of its witness.
The old [`Stage` combinators](../../lib/native/function_ir/function_ir_stage.hthr)
are a useful precedent for composing these interpretations.

### 12.2 Asking for a local fact

The [bytes-level search](../../lib/native/bytes_level/bytes_level_search.hthr)
now has a small working version of the per-site API. A site is the
`Known` context at a point in the **original** run. A goal is a `Fact`.
The optional result carries a proof and the rule instances used to get it.

```heather
record Established(k: Known, goal: Fact) {
    steps: List<Inference>,
    proof: (c: Config) → k.Holds(c) → goal.Holds(c.locals.words, Nil),
}
```

For instance, after testing whether word 0 is below 256, with the result
in bit 3, the [tests](../../lib/_tests/native/bytes_level/bytes_level_replay_tests.hthr)
ask for a bound in the true arm.

```heather
tested().when(3, True).establish(Within(0, 0, 255))
```

Both endpoints are inclusive. Asking for 254 fails. To use a successful
answer `e` at a configuration `c`, apply `e.proof(c, held)`. The caller
must show that this site's facts hold at `c`. That premise is what keeps
a fact learned under a branch local to the arm. Passes making many
queries can share `Tables::of(entries, learners)` via `choices := tables`.

**How search finds the steps.** `infer_bounds` walks the surviving
equations in execution order. It uses the same [registered range and
test rules](../../lib/native/function_ir/function_ir_rules.hthr) as the
word matcher. A successful one-byte load supplies the equation saying
that its 64-bit value equals its low byte widened again. The proof
comes from the heap read and its length. A resize supplies an equation
directly. In either case `within_narrow` gives the range [0, 255].

A rule may consume earlier ranges. For example, `within_add` proves the
sum of two such bytes lies in [0, 510] after checking for overflow.
The [mask learner](../../examples/owned-native/own_ranges.hthr) reads
that upper bound and proposes `mask_low` for a nine-bit mask. A backward
walk over the reasons selects the two byte bounds and the addition,
putting dependencies first and omitting unrelated facts. The resulting
`Using(steps, rule, args)` is a rewrite with explicit premises.

When a registered learner proposes a move or constant, search tries
that edit before ordinary patterns. For example, the [runtime mask
learner](../../examples/x86-native/own_learner.hthr) can eliminate the
mask entirely. An earlier pattern would only switch its input to the
narrow load and leave the mask in place. If replay rejects the learner's
edit, the ordinary candidates remain available in their original order.
Other learner proposals follow the patterns.

The same example registers `high_byte_range`, a theorem about `x >> 56`.
The optimizer uses it twice in `high_byte_sum`, once for each operand.
The library's addition rule and the learner then apply unchanged.
Declaring the theorem without `rule` leaves the mask in place.

**What replay trusts.** The [replayer](../../lib/native/bytes_level/bytes_level_replay.hthr)
starts with the equations at the site, calls `Facts::derive` on each
rule number and argument list, then checks the requested goals.
`Facts::establish_sound` proves this check sufficient. Neither the
learner's range map nor the decision to try the rewrite appears in the
proof. Plain equation rewrites keep the short `Rule` path.

A branch gets its **own** evidence. `PruneBy` must establish the exact
condition bit from the original equations. For a byte below 256 the
steps are `within_narrow`, `within_const`, then `below_yes`. This still
works after dead code elimination drops the comparison. Upon replay its
original equation remains available. `Known::selected_sound` proves
that every run satisfying the context takes the chosen arm. A known
literal bit still uses `Prune` without further derivations.

**Cost and limits.** The search indexes rules by node kind. It builds
ranges on demand for consumers and learners, skipping a comparison
against a positive literal when the built-in rules have no way to bound
the left operand. A write invalidates equations mentioning its target.
At a join only common equations survive. The window holds 16 equations.
While updating that window, replay looks for aliases among the eight
most recent equations. Explicit `Reuse` edits can use all 16. This
bounds the work spent on instructions that stay unchanged and keeps
the [unrolled CRC32 routine](../../examples/owned-native/crc.hthr)
within the kernel's conversion budget. It can miss a chain of copies
that starts with an older alias.

On the shared replay checks, evaluator work went from 1,877,137 steps
at `ffedebdce` to 1,804,919 with these changes. To reproduce this
comparison, use the old replay test file up to the stopping proof,
omit `retest_other_kept` (the optimizer now proves that branch), and
add the same unused `Option<Bool>` parameter to each remaining theorem
to force a fresh check. With separate warm dependency caches,
`heather check --timings` checked 74 declarations on each side. The
totals sum `eval_steps` for the test module's item rows. They measure
kernel work on those checks, including search and replay. Native
execution and whole-compiler timings need separate measurements.

#### Choosing a mask or its complement

The [Myers scan](../../examples/owned-native/levenshtein.hthr) shows what
a single `rule` can already express. A pattern can inspect several
definitions while replacing just one destination with an operation on
available values. For instance, `masked_add_carries` follows the shift
back through an AND, OR, XOR and masked addition. It replaces the shift
with one XOR. Ordinary liveness drops the unused AND and OR. The
companion `xor_or_mask` bypasses a live XOR for one consumer. A policy
that only considers rewrites deleting instructions would miss that win.

The [larger saving](native-benchmarking.md#shortening-the-levenshtein-recurrence)
needs a coordinated edit. The [standard mask pass](../../lib/native/bytes_level/bytes_level_polarity.hthr)
recognizes a shifted mask and a consumer that inverts it. For arbitrary
64-bit words the two programs below give the same `ph` and `result`.

```text
ph     = ((y | ~t) << 1) | 1      keep   = (t & ~y) << 1
result = ~(v | ph)                  result = ~v & keep
                                    ph     = ~keep
```

Use the zero supplied by the shift. Compute `~v` independently and
recover `ph` only after combining the result. If `ph` is dead, ordinary
replay can discard that last complement. The longer pattern recognizes
a shared OR and the intervening shifted AND in the Myers equations.
It regroups the ORs and leaves the second use available to the two
word rules. Neither pattern assumes a valid edit-distance column.

**Writing a word pass.** A [`WordPass`](../../lib/native/bytes_level/bytes_level_patch.hthr)
takes the instructions at a candidate site and returns an optional
`WordPatch`. A patch contains the original nodes, their replacement,
lists of input and output ids, and a theorem about the two lists of
equations. For example the short pattern registers through ordinary
Heather functions. A client can use the same interface.

```heather
fn MaskUse::patch(self p: MaskUse) → WordPatch {
    WordPatch(p.old(), p.new(), [p.t, p.y, p.v], [p.plus, p.result], MaskUse::same(p))
}

register def mask_polarity: WordPass = WordPass(choose_polarity);
```

The theorem assumes each list of equations holds in its own valuation.
Given equal input words, it proves equal outputs. `MaskUse::same`
substitutes the equations and applies two bit-vector identities proved
with `bv_decide`. The framework discharges the remaining obligations.

1. Compare every proposed original node with a selected instruction, including
   operand ids, widths and constants. Refuse partial operations, memory
   access, self reads and writes to previously mentioned ids. Independent
   definitions may move past larger ids.
2. Collect the views that surrounding code can read, including branch
   conditions, loop turns and routine results. Check the unchanged code
   against those views. Inputs must remain unwritten. Every written id
   in either list must be dead outside the patch or a declared output
   observed only at 64 bits.
3. `WordPatch::sound` converts the equation theorem to `LeafSim`. The
   frame proof uses the untouched inputs for both runs and preserves
   every other observed word, all references, memory and I/O. The
   existing body and routine simulations compose these edits with
   control flow, loop passes and ordinary rule replay.

The [shared pipeline](../../lib/native/bytes_level/bytes_level_pipeline.hthr) reads the
registry in the client module. It merges leaves, runs loop passes, tries
word patches and finally searches for ordinary edits. Staged certificates
[share the check](owned-native-cli.md) for both schemas. Allocating
programs and `--no-optimize` skip this stage.

#### Matching across independent instructions

The mask pass anchors at the first instruction and follows operand ids.
For example, an independent OR can occur just before the OR that uses
`ph`. The pass asks for the next OR with `ph` on the right.

```heather
fn WordCursor::with_right(self c: WordCursor, id: Nat) → Option<WordHit> {
    c.seek(λ n => match n { BitOr(_, _, a, b) => capture_if(b.same(id), arg := a), _ => None })
}
```

A hit gives the output id, the captured word id (zero if unused)
and the cursor for the next search. The cursor carries one budget of
eight skipped computations for the entire match. Search is greedy.
If two identical constants both look suitable, it tries only the first.

`select_words` checks the proposal independently, including the skip
budget. It first proves that the skipped computations can follow the
selected nodes in their original relative order. For each pair that
changes order, it checks that the outputs differ and neither node
reads the other's output.
The checks use ids across all widths. Shared inputs are fine. Loads,
stores, partial operations and the end of a leaf stop the search.

`delay_step` proves that the move preserves every word at every width.
The skipped computations still run, so their reads contribute to
the live views. This catches a use of an earlier scratch value even
when the move itself would be legal. A chain of skipped computations
can use its own intermediate results.

Here is a native probe. Insert it alongside the functions in
[levenshtein.hthr](../../examples/owned-native/levenshtein.hthr).
The independent computations `aux` and `other` are both needed for
the answer. Moving them together after `next` exposes the whole mask
update to the same pass as in `scan`.

```heather
owned fn step_probe(eq, pos, neg: u64) → u64 {
    let xv = eq | neg;
    let xh = ((eq & pos) + pos).bxor(pos) | eq;
    let aux = eq + neg;
    let ph = ((neg | (xh | pos).complement()) << 1) | 1;
    let other = aux | eq;
    let mh = (pos & xh) << 1;
    let next = mh | (xv | ph).complement();
    next.bxor(ph & xv).bxor(other)
}
```

At `ccc378a14` the certificate contains both subsequent rules
(`xor_or_mask` and `masked_add_carries`). With inputs 42, 123456 and 8
the optimized and unoptimized native programs both returned 246996.

#### Multiple windows in a leaf

`plan_words` takes the first selected window in program order, breaking
ties in registry order. It resumes at the untouched suffix. Each match
consumes at least one original instruction. Empty patterns are ignored
and replacement instructions never enter the search. Each window gets
its own skip budget. This permits adjacent and separated matches, even
when a later window reads a declared output of an earlier one.

A `WordPlan` collects the views needed by the prefix, patch inputs,
skipped code and remaining windows. Once the whole routine's views
are known, `leaf_then` composes the proofs in program order. If the
check fails, the optimizer filters out proposals that failed the frame
or equation checks and retries once. It recomputes the views because
retaining the original instructions can expose new reads. A second
failure keeps the routine as it stood after loop passes.

#### Choosing when to run the skipped computations

`choose_order` can emit the skipped group before the replacement when
`can_advance` checks independence against every **replacement** node.
The previous check covered only the original instructions that the
group crossed. For example, a skipped read of a declared output may
legally follow the replacement but cannot precede its definition.
`advance_group` proves that the two orders agree at every width.

When both orders are legal, `word_pressure` walks backwards through
each candidate from the observed writes. Each step removes the word
defined there and adds distinct operands. The order with the smaller
peak number of live words wins. A tie leaves the skipped group last.
The estimate ignores immediate encodings, unrelated values live across
the window and register constraints. Correctness is independent of
the estimate, and a match with no skipped instructions bypasses it.

The [proof tests](../../lib/_tests/native/bytes_level/bytes_level_patch_tests.hthr)
cover budget exhaustion, overlapping reads and writes, rejected matches
beside valid ones and both execution orders. The
[native examples](../../examples/owned-native/word_scheduling.hthr)
exercise a pair of Myers columns and a sum that frees a register.
See the [measurements](native-benchmarking.md#multiple-windows-and-register-pressure).

### 12.3 Loop invariants and call arguments

Two questions about a boundary need different proofs.

* **What survives in the caller?** A call or loop can change the heap
  and bind output words. `Known::returned` discards stored-memory facts
  and every equation mentioning a returned word, including equations
  that read it. Other caller words keep their values. This works for
  arbitrary callees, including recursive ones.
* **What holds in a fresh frame?** `ArgumentFact::sent` checks one
  equation about the *parameters* against the *actual arguments*. A
  `FixedWord(x, n)` asks for a literal. `EqualWords(x, y)` asks whether
  the two words have the same source after following copies and known
  constants. Both operate at 64 bits, the width the boundary transfers.
  `source_of_sound` accounts for parallel reads and the order of binding,
  including the last write to a repeated destination.

**Loops in compiled code.** The
[simulation](../../lib/native/bytes_level/bytes_level_agree.hthr)
accepts any predicate on the original pass's locals. `Enters` requires
the predicate when the initial state binds successfully. `Preserves`
requires it again after a completed pass whose final turn is `Again`.
Induction on fuel then lets the optimizer assume the predicate on every
pass, even when the optimized run differs on dead words. A `Leave`
doesn't require another induction step.

For example, [stack_fill_u64](../../lib/lang/ownership/owned_stack.hthr)
compares its index against a saved length, then checks the store against
the slice length. They arrive in different parameters with the same
initial value. One is copied before the next iteration. The
[replayer](../../lib/native/bytes_level/bytes_level_replay.hthr) proves
the equality through that copy. Inside the true arm of the first test,
the second comparison now has a known result. Ordinary pruning and dead
code elimination remove the guard. The loop still handles a length of
zero. The certified x86-64 code for `distance` shrank from 634 bytes
at `d70e9ff61` to 627, excluding the start code and shim.
[CRC32](../../examples/owned-native/crc.hthr) also loses a redundant
fill guard. Its table builder carries the constant 256, so the branch
fact `i < 256` proves a trip from 64 bits to 32 and back redundant.
Together these changes take CRC32 from 820 to 810 bytes.

In the disassembly, each fill iteration loses a compare, a conditional
jump and a jump to the immediately following instruction. With the
shim's 256 entries, the fill executes 768 fewer instructions per call.
CRC32 also loses a `mov r8d, r8d` per table entry, for 1,024 fewer
instructions across its two setup loops. These counts follow from the
emitted instructions and trip counts. They do not measure elapsed time.

The first implementation tries one equation per loop. Repeated inputs
take priority over a constant carried unchanged. The checker walks the
original body, invalidating writes and tracking copies without filling
the fact window with unrelated arithmetic. It keeps the final arms
separate. The IR reads the turn condition *after* the pass, so a lost
condition requires checking both possible turns. A failed check gives
an empty header. The [controls](../../lib/_tests/native/bytes_level/bytes_level_replay_tests.hthr)
include a changed bound, a replaced condition, a clobbered call result
and an attempted reuse of another caller's plan.

**Specializing one call in Heather.** Given a caller context, actual
arguments and a routine, the following ordinary function call asks for
a version assuming that parameter 1 is 256.

```heather
site.specialize(args, routine, FixedWord(1, 256))
```

A successful [result](../../lib/native/bytes_level/bytes_level_specialize.hthr)
carries a routine and a `SameCall` proof. Supply a configuration satisfying
the site facts and the actual argument read. For any fuel and tables of
calls that agree, the two routine calls have the same outcome, including
the returned heap and I/O. The proof checks the argument transfer and
replays a plan under that equation. The default planner makes one walk
with all views live. This keeps the [scan example](../../examples/owned-native/levenshtein_specialize.hthr)
within the kernel budget. A pass can instead supply a planner with
`propose := λ tables old entry => routine_plan(tables.rules, tables, old, entry := entry)`
to recompute liveness and clean up dead code.

The example places the actual `scan` routine and supplies a caller
length hypothesis. With 256 words the only branch left is the loop
test. With 255 the fallback stays. Claiming 256 at the latter site
fails. A whole-program pass still needs to justify the caller's length
and route the call to that version. The stack length comes from the
external shim, and the current owned certificate covers every routine
at every argument list. The CLI therefore emits generic `scan`.
Interval joins, multiple simultaneous hypotheses and induction on
changing ranges are also open.

#### From a local certificate to a specialized call

In the current `distance` certificate, routine 0 receives three
pointer/length pairs. The last pair is the scratch table. These are the
calls in the placed body, with the IDs labeled by their roles.

```text
fill  (#1)   table, length, 0
masks (#3)   table, length, pattern, m
scan  (#5)   table, length, text, n, m   → score
```

A byte of text ranges from 0 to 255. At length 256 the lookup always
succeeds. At length 255, a text byte of 255 must yield the default mask
of zero. Consequently the useful fact is local to a particular call.
The optimization changes which path implements the lookup. It leaves
the memory safety obligations of the actual load in place.

1. Establish the fact in the **caller**. Here the length is word 5.
   The fill and update calls can change the heap, so forget store facts.
   Neither binds any result words, so an existing equation about word 5
   survives. The [example](../../examples/owned-native/levenshtein_specialize.hthr)
   models this with `returned([])` twice.
2. Transfer it by argument position. The second actual, word 5, binds
   word 1 in the fresh scan frame. `FixedWord(1, 256)` asks for that
   equation. Replay carries it through the loop header and combines it
   with the unsigned byte bound to select the load arm. The iterator's
   own end test stays.
3. Resolve the routine number and prove dispatch. In the placed
   `distance` program the example uses

   ```heather
   caller(n).direct(p.merged_with([]), 5, actuals(), FixedWord(1, n))
   ```

   The returned `DirectCall` contains the specialized target.
   `DirectCall::run_eq` equates its execution with the numbered
   `Body::Call` under the caller facts, including reading arguments
   and binding results at every fuel. Recursive calls use the original
   table at lower fuel. The example checks that index 5 at length 256
   yields one branch and that missing index 7 yields no certificate.
4. Install the target in the program. [RunsSame](../../lib/lang/ownership/owned_optimized.hthr)
   currently preserves all routine indices and the routine count.
   Appending a clone would require a relation on the original entry
   points and a check that existing calls retain their meaning.

**A case already used by the compiler.** For small leaf calls,
[owned reflection](../../lib/lang/ownership/owned.hthr) can inline
both arms and let checked replay eliminate a branch. The extra cost
test recognizes a literal in the most recent caller local and a leaf
starting with a literal and a conditional join. It allows up to 14
nodes on the predicted path and 20 in the full body. The prediction
only decides whether to inline. Replay still has to prove the branch
choice. In the [test](../../lib/_tests/lang/ownership/owned_inline_tests.hthr),
`il_mode(x, 0)` inlines while `il_mode(x, mode)` keeps its call.

**Where the first fact comes from matters.** The [stack array](../../lib/lang/ownership/owned_stack.hthr)
becomes a lent buffer. The System V shim loads 256 into R9, outside the
certified body. That body currently handles every lending. A proposal
to assume 256 simply because that immediate appears in the shim would
leave the first proof obligation unsatisfied.

**Loop versioning.** [The standard policy](../../lib/native/bytes_level/bytes_level_version.hthr)
now versions small byte-indexed table update routines such as
`levenshtein::masks`. It tests the incoming length for equality with
256. Lengths below and above 256 take the existing generic path.
The policy limits the size of the duplicated region and leaves the
longer, read-only scan alone.

`Version::sound` adds two scratch writes and branches to identical
copies of the body. A check against every live view protects the
routine's inputs and results. The ordinary replay then specializes
the copies independently. `Known::arm` recovers an equation on the
true arm of a 64-bit equality test against a constant. It checks the
actual condition and the continued validity of both equations.
Loop induction checks that the length survives every back edge,
including the move that returns the borrowed table. The byte load and
`below_yes` justify removing the fused guard on the fast path.
`--explain-optimizer` shows the dispatch and those replay steps.

**Materializing a known value.** Replay can know the result of a
comparison even if its id is live in another arm. The planner checks
the reads left on this path before allocating a register for that
literal. The lowering already knows how to record a bit without
emitting an instruction. For a loop parameter copied back to its own
slot, search can instead keep the copy. Replay checks that its source
is available. Register allocation can then keep the value in place.
This [removes two moves](native-benchmarking.md#eliminating-the-two-constant-moves)
from the fast builder while retaining the facts needed to prune the
guard.

A stronger solution is to certify the entry setup and carry its equation
to the calls. This would benefit the scan and avoid duplicating the
builder in the fixed-size entry.

### 12.4 Lowering a counted fill

The [fill lowering](../../lib/native/bytes_level/bytes_level_fill.hthr)
is a first example of selecting a machine loop in Heather. It works for
the optimized [owned stack helpers](../../lib/lang/ownership/owned_stack.hthr)
and for [ordinary owned loops](../../lib/_tests/lang/ownership/owned_fill_tests.hthr)
with the same operation sequence and input registers. For a 64-bit fill
it selects

```asm
mov rax, rdx
mov rcx, rsi
rep stosq
mov eax, 0
```

The destination already occupies RDI. For a 32-bit fill, `rep stosd`
stores the low half of RAX. The zero in EAX is the conventional answer
for a routine returning no words. Neither the fill value nor the length
has to be constant.

**Where the proof lives.** The [loop induction](#123-loop-invariants-and-call-arguments)
first removes the store guard. The bytes-level loop still specifies each
write and charges fuel at each back edge. Replacing that loop by a single
heap update would have to explain the intermediate heaps and the exact
prefix reached when fuel runs out. Instruction selection can keep this
specification intact.

1. `recognize_fill` produces a `FillMatch` with equality to the entire
   routine body, including its answer, and evidence for each argument's
   register. The recognizer samples fixed positions in a routine and
   reconstructs its body using the observed local IDs and either order
   of the two captured words. The equality check rejects changes to
   the stride, stored operand, back edge or any other effect. See
   the [negative tests](../../lib/_tests/native/bytes_level/bytes_level_routines_tests.hthr).
2. `fill_complete` and `fill_prefix` turn the loop facts into a
   `FillTrace`. At index `i` the address is `base + (i << shift)`
   and the remaining count is `length - i`. The pass guard proves
   that the index increment fits. Each trace entry supplies the precise
   successful heap write, including its location and bytes.
3. `stos_runs` consumes this trace. It proves writability and preserves
   code, frame and memory injection at each step. The [machine model](../../lib/std/arch/x86_64/x86_64_store.hthr)
   treats a nonempty repetition as one store with RDI advanced, RCX
   decremented and RIP unchanged. At zero it advances RIP without
   touching memory. These are semantic steps. Counting them cannot
   predict hardware throughput. The forward direction assumes the
   System V requirement that DF is clear. The modeled subset has no
   instruction setting DF.
4. `fill_emits` proves the returning case, including the zero answer.
   `fill_emits_stop` proves the lower bound on steps for fuel exhaustion.
   Both use the same `FillMatch`. Ordinary and [staged certificates](../../lib/native/bytes_level/bytes_level_staged.hthr)
   check the same lowering. Rust prints the staged closing equation.

This version retains the scalar plan to consume its placements and label
numbers. That keeps later routines on the same plan and preserves refusal
behavior. It also means compiler time still includes scalar planning.
An explicit `while` changes the numbers of the loop locals. Binding the
fill word to a local after reading the length reverses the order in
which the loop captures those words. In both cases the 64-bit test
program went from 47 to 23 certified bytes including its loop helper,
excluding the start code and System V shim. Unrolling, changing the
parameter registers or changing the sequence structure still falls back
to ordinary emission.

**Cost of matching.** A release `heather check --review --timings`
comparison with the earlier matcher at `1ff8a1c0f` used the same
independent copy of that revision’s `fill_body` on each side. The probes checked
`recognize_fill(sample_body(w, 34), 34, fill_file()).get(trivial).width = w`
by `refl` at each width, using the input file from the
[routine tests](../../lib/_tests/native/bytes_level/bytes_level_routines_tests.hthr).
The `scripts/timings` evaluator step counts rose from 20,670 to 20,877
for 32 bits and from 20,458 to 20,925 for 64 bits. The probe rejecting
`Leaf([])` with spare 0 fell from 159 to 128 steps. These counts include
checking the probe theorem. They do not measure end-to-end compile time.

### 12.5 Proving one loop pass in Heather

[LoopModel<C>](../../lib/native/bytes_level/bytes_level_refinement.hthr)
separates the proof of one pass from induction over fuel. Choose an
ordinary Heather type `C` for the state and supply the actual loop
parameters, pass facts and turn function. The other four fields say
what you want to establish.

| Field | Meaning |
|---|---|
| `words(c)` | The concrete words for the next pass, in parameter order |
| `valid(c, a)` | The invariant at the loop head, with heap and I/O in `a` |
| `step(c, a, d, b)` | The effect of taking a back edge from `c` to `d` |
| `leave(c, a, out, b)` | The result words and effects on exit |

For example, the [countdown proof](../../lib/_tests/native/bytes_level/bytes_level_refinement_tests.hthr)
uses this model.

```heather
fn model(spans: Spans, blocks: Blocks, answers: RoutineAnswers()) → LoopModel<u64> {
    LoopModel<u64>([word_id(0)], λ v a b => countdown().Holds(spans, blocks, v, answers, 0, a, b),
        λ v => countdown().turn(v), λ n => [n], λ n a => True,
        λ n a m b => m.toNat() < n.toNat(), λ n a out b => out = [0])
}
```

The subtraction runs even at zero. Its wrapped result can never enter
the next pass. `one_pass` proves `model(...).Refines()` by splitting on
the actual branch. On a back edge it supplies the next state, proves
its words match the turn, reestablishes the invariant and proves strict
decrease. On exit it proves that the returned word is zero.

Two ordinary theorem calls use that same proof.

* `complete` takes a postcondition, a proof for leaving and a way to
  extend a result back across one step. For countdown the returned
  word stays zero across every preceding step.
* `prefix` takes a postcondition indexed by fuel. Prove it at zero,
  when the pass itself stops, and across one back edge. For countdown
  the number of back edges cannot exceed the initial word. A loop
  stopped at fuel `k` has already entered the first pass, so the bound
  is `k + 1 <= initial.toNat()`. `Body::no_inner_stop` discharges the
  middle obligation for passes built from leaves, sequences, branches
  and turns. A call, exit or nested loop needs separate evidence.

Only facts in the model can be used by these inductions. The countdown
example makes no claim about preserving memory. The fill model needs
the exact write and preservation of I/O, so its step includes both.
`fill_refinement` packages the resulting complete and prefix traces as
`FillRefinement`. That is the interface to the machine proof. A future
recognizer for a different loop body could construct the same evidence
and reuse the REP STOS proof. The following extension point works one
level earlier, while the loop is still bytes-level IR.

### 12.6 Registered loop passes

[Guard fusion](../../lib/native/bytes_level/bytes_level_guards.hthr)
is a standard pass. The [shared pipeline](../../lib/native/bytes_level/bytes_level_pipeline.hthr)
imports it once for all clients. [Levenshtein](../../examples/owned-native/levenshtein.hthr)
needs no optimizer imports. The registration uses the same interface
as any additional pass supplied by a client.

```heather
register def fuse_guards: LoopPass = LoopPass::guarded(fuse);
```

`guarded` handles a loop shaped like `test; if bit { work } else { exit }`.
It lifts an edit of `work` across the test and leaves the exit alone.
The recognizer sees only the work it can replace.

```heather
fn fuse(body: Body) → Option<LoopEdit(body)> {
    match body {
        Seq(Leaf(before), Seq(Branch(first, Leaf(yes), Leaf(no)),
            Seq(Leaf(between), Seq(Branch(second, Leaf(hit), Leaf(miss)), tail)))) =>
            match between {
                Cons(_, Cons(_, Cons(_, _))) => None,
                _ => Guards(before, first, yes, no, between, second, hit, miss, tail).try_fuse(),
            },
        _ => None,
    }
}
```

**What has to be proved?** A [LoopEdit](../../lib/native/bytes_level/bytes_level_agree.hthr)
contains a replacement and a `SamePass` proof indexed by the original and
replacement bodies. For every starting configuration, block policy, call
table and fuel, the two runs must be equal. This includes failure, I/O
and every local. For every final valuation the turns must also be equal.
Replacing `Again` by `Leave` would satisfy the first obligation alone.
`Body::run_sim` combines these equalities with the existing simulation
of merged leaves. The author proves one iteration. The library handles
loop induction, surrounding control flow and the rest of the program.

**Why two checks can become one.** In `masks`, the read and write each
test whether the byte indexes the table. After the read, the usual join
forgets which arm ran. Instead, `follows` takes the facts through each
arm separately, including the intervening OR and second comparison.
On the first arm it asks for a known true bit, on the other a known
false bit. If both succeed, move the intervening instructions and the
appropriate second arm into each first arm. Each path still executes
its instructions in order. `after_leaf` covers failed instructions,
and `Known::bit_head` justifies the choice on success. Word replay
subsequently deletes the dead comparison and reuses the shifted index.
The [tests](../../lib/_tests/native/bytes_level/bytes_level_guards_tests.hthr)
also exercise a load overwriting the index and a miss changing the
length. Either invalidation makes the pass decline.

**Scheduling.** A general `LoopPass` receives inputs, parameters, the
merged inner body and outputs. [Merging](../../lib/native/bytes_level/bytes_level_search.hthr)
visits nested loops first. Each registered function gets one turn, in
registry order, on the preceding result. Returning `None` leaves that
result available to the next function. The [shared pipeline](../../lib/native/bytes_level/bytes_level_pipeline.hthr)
reads the registry at the importing client. Search and both certificate
schemas use those same passes before applying the word plan. Staged
replay checks the transformed input before sharing the plan proof.
`--no-optimize` and allocating programs skip this merge stage.

This interface preserves the loop boundary and all locals. A pass
that removes a live loop parameter, changes the number of back edges
or selects new machine code needs a different refinement argument.
The REP STOS selection above remains a separate lowering. Fusion copies
the intervening leaf into each arm. The standard recognizer limits that
leaf to two instructions before spending any work on fact transfer.
This covers an update and a repeated comparison. The underlying proof
works for longer leaves too. See the [runtime and
replay measurements](native-benchmarking.md#fusing-the-mask-table-guards).

### What does a library author write?

Suppose a codec repeatedly masks small values. The author proves one
word identity, writes a recognizer when matching needs help, and chooses
where to run it. Adapted from the existing [mask learner](../../examples/x86-native/own_learner.hthr).

```heather
rule theorem mask_low(x: u64, k, hi: Nat,
    small: x.within(0, hi), fits: hi < 2^k):
    x & word(2^k - 1) = x { ... }

register def remove_masks = on_compute(BitAnd, λ site => {
    let (x, mask) = site.operands()
    let k = low_mask_width(site.constant(mask)?)?
    let bound = site.ask(UpperBound(x))?
    site.apply(mask_low, x, k, bound)
})

def codec_pipeline = pipeline([
    analyze(ranges),
    walk([fold, combine, remove_masks, early_cse, memory]),
    prune_branches,
    dead_code,
])
```

Here `?` declines a candidate when a request fails. `site.apply` builds a
proposal with references to the evidence used. A learner can guess the
wrong mask width. Replay must then refuse the replacement. A user who
only adds a rule with directly matchable premises needs no recognizer.

Today, importing a module enables its registered rules and learners in
the default search. In this proposal, registration would make a strategy
available by name. A pipeline would select and order strategies through
the same interface for built-in and library passes. A codec could then
run its recognizer only on the routines that need it.

### Small edits in one walk

[Search](../../lib/native/bytes_level/bytes_level_search.hthr) and
[replay](../../lib/native/bytes_level/bytes_level_replay.hthr) already
support the edits below. The callbacks and indexes are proposed conveniences.
Give callbacks a view of the original program at the site. If a later
pass needs the edited program, run it on the accepted result. Scope
cached facts to that input and recompute invalidated facts on demand.

```heather
// InstCombine. Index matchers by the root operator.
fn combine(site) {
    for rule in site.rules_for(site.op) {
        if let Some(args) = rule.match(site) {
            site.try(Rule(rule, args))
        }
    }
}

// EarlyCSE. Only a dominating, still available value can be reused.
fn early_cse(site) {
    let key = (site.op, site.width, site.operand_versions())
    let prior = site.available.get(key)?
    if cheaper_to_copy(site) { site.try(Reuse(prior)) }
}

// Store-to-load forwarding and a deliberately narrow DSE.
fn memory(site) {
    match site.instr {
        Load(..)  => site.try(Forward),
        Store(..) => if site.next_memory_op_overwrites_here() {
            site.try(DropStore)
        },
        _ => skip,
    }
}

// DCE after rewriting. A word can be read at several widths.
fn dead_code(routine) {
    let live = demand_closure(routine.results, routine.body.roots())
    for op in routine.computes() {
        if !live.reads_any_view(op.output) { op.try(Drop) }
    }
}
```

The walk invalidates overwritten values and intersects availability at
joins. Replay checks the actual operands and widths. The current
`DropStore` checks a later store of the same width at the same place
with only eligible word operations between. Extending this to two
different references needs evidence about overlap. An unused result
alone gives no permission to remove an effect.

For speed, share the walk, index by opcode and stop trying edits at a
site after one is accepted. Recompute liveness after edits that remove
uses. The [fixed-point proof](../../lib/_tests/native/bytes_level/bytes_level_replay_tests.hthr)
applies when the only changing input is the live views. Adding facts
that change between rounds would require a stronger stopping test.

### Conditional propagation and SimplifyCFG

Consider `if zero_extend(b: u8) < 256 { use(b) } else { fallback() }`.
The interesting artifact is a short explanation for the branch. A
worklist deciding which values and paths to visit can stay in Heather.

```heather
// Search, in the style of sparse conditional constant propagation.
fn visit(edge, incoming) {
    let state = join_reachable(edge.target, incoming)
    if !state.changed { return }
    match edge.target {
        Compute(op) => publish(op.output, ranges.transfer(op, state)),
        Branch(c, yes, no) => match state.ask(Bit(c)) {
            Known(bit, why) => {
                propose(Prune(c, bit, why))
                enqueue(arm(bit, yes, no), state.assume(c, bit))
            },
            Unknown => {
                enqueue(yes, state.assume(c, True))
                enqueue(no,  state.assume(c, False))
            },
        },
        ...
    }
}

// One possible replay trace for the comparison.
r0 = within_narrow(b, 8)           // x = resize(b, 64), x in [0,255]
r1 = within_const(256)             // n in [256,256]
r2 = below_yes(x, n, r0, r1)      // x < n, after weakening n's upper bound
Prune(condition, True, r2)
```

A proposal is final only after the relevant incoming paths have been
accounted for. If a later edge widens a range, revisit dependent uses
and withdraw stale proposals. At a join, replay needs evidence from
every possible predecessor, including proof for any edge ruled out.
The smallest interval containing 3 on one arm and 7 on the other is
`[3,7]`. Taking either arm's constant would miscompile the program.

One way to make information propagation reusable is to let an analysis
provide a meaning and checked transfer operations ([domains, §9.1](optimizer-rules-design.md#91-domains-an-analysis-is-one-registered-thing)).
For example, the range join above could be supplied entirely in Heather.

```heather
register def ranges = Domain {
    holds = λ r x => r.lo <= x.toNat() ∧ x.toNat() <= r.hi,
    join = λ a b => Range(min(a.lo, b.lo), max(a.hi, b.hi)),
    join_sound = interval_hull_contains_either,
    transfer = derive_from(range_rules),
    ...
}
```

Each transfer must preserve `holds`. For a wrapping addition, return an
unknown range unless the bounds justify a tighter result. On a write,
invalidate facts about the old value. A loop header needs the induction
check below even if every individual word rule is sound.

The [local checker](#122-asking-for-a-local-fact) handles the straight-line
example above. The worklist and domain interface are proposals. In
particular, propagating different bounds from two incoming arms through
a join will require evidence covering both arms.

### LICM, strength reduction and unrolling

The interface changes for a pass that changes loop state. Give the
author a way to describe a simulation (§6). Provide reusable moves for
common simulations so most passes only choose where to use them.

```heather
fn licm(loop) {
    for op in loop.computes_in_dependency_order() {
        if op.pure_total() && loop.inputs_invariant(op) && worth_hoisting(op) {
            loop.try(Hoist(op, fresh_parameter()))
        }
    }
}

fn strength_reduce(loop) {
    let i = loop.induction_variable(start = 0, step = 1)?
    let offset = loop.find_word_product(i, 8)?
    loop.try(Carry(offset, init = 0, next = λ j => j + 8,
                   relation = λ i j => j == 8 * i))
}

fn unroll_small(loop) {
    if loop.small_enough() && budget.allows_copy(loop) {
        loop.try(Unroll(2))
    }
}
```

- **Hoist.** Compute the value once before the loop and thread it
  through every `Again`. Check availability on entry, operand stability
  and fresh names. A load or a division with an unknown divisor could
  fail on a path that never executed it. Start with total word operations.
- **Carry.** Prove `j = 8*i` at entry and after every back edge in the
  word's modular arithmetic. This says nothing about permission to
  dereference a pointer. A shift may already be cheaper than another
  live register, so let the cost model decline.
- **Unroll.** A new iteration runs the old body once, immediately honors
  `Leave`, and runs a second copy only on `Again` with its updated state.
  Preserve effect order and early exits. Check odd trip counts and exits
  from either copy. Current branch pruning explicitly excludes arms
  containing loop turns. This move needs its own loop proof.

[Section 12.3](#123-loop-invariants-and-call-arguments) already uses
entry and back-edge checks to certify an equation without changing the
loop. A richer search could use iteration or widening to propose ranges.

### Specialization at a call site

The [Levenshtein scan](../../examples/owned-native/levenshtein.hthr)
is an example where even perfect local range analysis falls short.
`distance` allocates 256 words. A standalone `scan` has a length
argument and treats a missing table entry as zero. The
[checked call example](#123-loop-invariants-and-call-arguments) covers
an exact length. An inlining policy for a lower bound could look like this.

```heather
fn specialize_table(call) {
    let len = call.length_of_argument(0)?
    let full = call.ask(AtLeast(len, 256))?
    if !budget.allows_inline(call) { return miss(CodeSize) }
    call.try(InlineWithFacts(call.callee, [full]))
}
```

Run propagation on the inlined copy. Transfer the proven length through
the argument binding and into the loop, combine with the byte bound,
then prune the lookup guard. Retain the public routine with its original
behavior. If code growth is excessive, try one length test outside the
loop with a fast and a generic body (§5). This is a natural place for a
library author to choose a policy. The caller's evidence still has to
reach each optimized use.

### How much must a pass author prove?

For existing edits the author writes only search. For a genuinely new
move, let a Heather library supply a checker with a theorem, shared by
any number of searches. One possible shape at program level is

```heather
record Move<W> {
    check: (p: Program, witness: W) → Option<Program>,
    sound: (p, q: Program) → (w: W) → check(p, w) = Some(q) → Refines(p, q),
}

register def unroll_move = Move(check_unroll, unroll_refines)
```

Here `W` might name just the routine, loop and factor. The checker builds
the result itself. A library combinator should lift a local loop proof
to the program theorem, so the author does not reprove the semantics of
calls and I/O. Compose accepted stages with `refines_trans`. If a stage
is refused or runs out of search fuel, keep the last checked program.
A strategy can change without updating the proof of the move.

### Reports and the first experiment

[`--explain-optimizer`](owned-native-cli.md#explaining-optimization) now
works on owned programs. The driver loads
[`owned_explain`](../../lib/lang/ownership/owned_explain.hthr) on request
and evaluates it in a separate fork. The module reads edits from the
same plan literal used for certification, including on a cache hit.
It uses the client's rule table and the
[rule printer](../../lib/native/function_ir/function_ir_explain.hthr)
to show each instance and the premises established along the way.

Loop and word passes shape the input to replay. Their decisions are
reconstructed from placement using the same registrations and checks,
including the word pass retry. `registered_names(T)` labels those passes
in registry order. Scheduling and explanations both call `pressure_peaks`.
Ineligible windows appear only in `=all`. That mode also inspects the
code left after replay for matching rules with unmet premises. Its facts
come from walking that code, so it cannot say which unsuccessful paths
search visited in an earlier round.

A future report could also identify the missing fact at a particular
call site, or distinguish a search budget from a failed replay. For
example, the range of a byte index alone cannot establish a lookup
guard without a lower bound on the table length. Such diagnostics
should stay outside the proof and off the default compilation path.

The following experiments would distinguish the design choices.

1. [The owned client](../../examples/owned-native/own_optimizer.hthr)
   now imports `sub_self` and a learner for `top_mask`.
   [The integration test](../../crates/cli/tests/native_owned.rs)
   compares code with and without them and checks the report for both
   the successful rewrite and the wrong-mask control.
2. [The range examples](../../examples/owned-native/README.md#checked-range-propagation)
   cover the 256 and 255 controls, a load in a loop, a guarded mask and a
   sum. Try sharing common derivations between two nearby consumers and
   measure how much work the extra bookkeeping saves.
3. Try the [Levenshtein and CRC32 table lookups](../library/levenshtein-design.md).
   Record search steps, replay cost, emitted bytes and runtime separately.
   Measure the default path with no user extensions too. That tells us
   whether to invest next in better facts, cheaper scheduling or stronger
   structural moves.
