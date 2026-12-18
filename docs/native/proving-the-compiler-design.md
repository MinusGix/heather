# Proving that the compiler will work

**Design proposal · 18 December 2026**

[Compilation vision](../compilation-vision.md) · [Current architecture](architecture.md) · [What compiling proves today](compiler-theorem.md)

The [native performance map](native-performance-map.md) compares the
remaining retry work with an alternative that shortens the emitted
assembly directly. Both need an execution argument at the export boundary.

Suppose a change to register allocation makes the compiler reject every
program. A theorem that says every accepted allocation is safe can still
hold. A user who has established that their program is in the supported
fragment should be able to rely on a stronger promise.

**For every supported input, the compiler produces code, and that code
meets its specification.** We want this of the individual passes as well
as of their composition. A compiler author changing the allocator should
have to show why it will still find a legal assignment.

This develops principles 3 and 4 of the [compilation vision](../compilation-vision.md).
Checked witnesses let us use a new algorithm before we know how to prove
it. For the compiler we ship, the long-term goal is to prove the algorithms
themselves, all the way from the source to the emitted bytes.

## Three claims worth distinguishing

Consider a producer `plan`, a checker `accepts` and a specification `Legal`.
The following are schematic propositions.

| Claim | What we prove | What a caller can rely on |
| --- | --- | --- |
| Checker soundness | `accepts(p, a) = True → Legal(p, a)` | Any accepted plan is legal, whoever supplied it. |
| Producer soundness | `plan(p) = Some(a) → Legal(p, a)` | Every plan this algorithm returns is legal. |
| Success on the supported fragment | `Supported(p) → ∃ a. plan(p) = Some(a) ∧ Legal(p, a)` | Calling this algorithm on a supported program yields a legal plan. |

The last claim identifies the algorithm. Proving that *some* legal plan
exists still leaves open whether our planner finds it. Likewise, a total
function returning an `Option` can always return `None`.

Define `Supported` in terms a caller can establish independently, such as
well-formed control flow, the instructions available on a target, and
explicit bounds on frame size and branch reach. Defining it as “the
planner succeeds” would make the guarantee circular. If one pass requires
an invariant, the preceding pass must establish it or the compiler must
expose it as an input condition.

Under those conditions a library client should be able to use
`compile(p, supported)` as a value that packages the code with its
correctness proof. There is no failure branch for the client to handle.
The CLI still needs to explain unsupported inputs and report operational
failures such as running out of memory. A mathematical proof of success
doesn't by itself give a bound on the resources needed to check the proof.

There is a separate question about **execution of the resulting code**.
The [FunctionIR compiler theorem](compiler-theorem.md#the-compilers-theorem)
already gives a terminating machine run under its premises. One premise
is a successful lowering. Proving that the lowering succeeds discharges
a different obligation. Similarly, a successful compilation of a guarded
owned program still permits the specified out-of-room stop at runtime.

## A small example that already works

Heather's [slot planner proof](../../lib/native/bytes_level/bytes_level_slots_check.hthr)
has exactly the shape we want.

```text
theorem Routine::slot_plan_complete(self r: Routine): r.accepts_slots(r.slot_plan()) = True
```

The [demand analysis](../../lib/native/bytes_level/bytes_level_demands_sound.hthr)
collects the widths each local needs. The proof shows that the indexed
plan covers the required reads, even across branches. A caller can apply
the theorem to an arbitrary routine. It need never rediscover coverage by
evaluating the check on that routine.

The boundary matters. This theorem establishes slot coverage. The emitter
still has to place each operation at the requested width. That requires
its own success theorem.

## A heuristic can be a proved algorithm

An allocator may choose registers by estimated cost. We can prove that
every choice preserves the live values, that spilling makes progress, and
that the process finishes within a stated frame bound. None of those
proofs requires a theorem that the cost estimate predicts the fastest
program. An inaccurate estimate should affect code quality alone.

There are several useful places to draw the boundary.

- **Built-in passes.** Prove their construction preserves meaning and
  succeeds on the stated domain. Where a checker already exists, proving
  that the producer always passes it lets us reuse its soundness theorem.
- **Optional optimizations.** Prove that the pass returns a valid program
  even when it finds no improvement. Give the unchanged case an explicit
  proof. If the pass promises to remove a particular construct, it owes
  that stronger postcondition too.
- **External solvers and experimental plugins.** Keep the checked-witness
  interface. To preserve the compiler's success guarantee, bound the
  attempt and provide a proved route through refusal, timeout or invalid
  output. A required external answer remains an explicit assumption.

The fallback proves something valuable about the *whole compiler*. It
doesn't prove that the experimental producer works. Track those two
claims separately so a permanently failing optimization stays visible.

## What a compilation should leave behind

The mathematical argument for a pass belongs beside its implementation in
Heather. The driver supplies the input and instantiates the argument. For a
proved pass, its result can be named by the expression that computes it.
For an external pass, the driver also supplies the choices the checker
needs. Both routes should expose the same semantic postcondition to the
next pass.

There is still a crucial last mile. A theorem about `compile(source)`
doesn't identify a file on disk. The export must connect the concrete
bytes to that expression, including layout, entry adapter and any startup
code within the claim. Preserve the [owned certificate's distinct
claims](owned-native-cli.md#2-the-certificate) about the reflected program,
the source agreement, the calling convention and the caller's obligations.
An independently supplied object can still use the checker.

This is where **proof by reflection** helps. Prove a theorem about a
decision procedure once, then discharge a particular premise by computing
on closed data. Reflection works equally well for a proved producer and
for a proposed witness. It answers how we establish a fact about this
output. The producer theorem answers why we can expect an output at all.

Keep intermediate statements available for inspection. A failure should
identify the pass, routine and violated condition. A successful build
should be able to explain its choices without elaborating that explanation
as thousands of extra declarations.

## First experiment — branch layout and emission

The existing [`Program::lower_both`](../../lib/native/bytes_level/bytes_level_plan.hthr)
tries near jumps first. It then identifies labels whose incoming jumps
appear to fit short encodings, tries lowering again and keeps the near
version if the second lowering refuses. This gives us a concrete sequence
of increasingly strong theorems to pursue.

1. **Preserve success.** Given successful planning and near lowering,
   show that `lower_both` returns a placement and program, and lowering
   at *that placement* produces *that program*. The fallback suffices
   for this claim.
2. **Justify the choice.** Specify an eligible label independently of
   `short_pairs`. Prove that the pass selects it and that the resulting
   branches really use short encodings. Account for every incoming
   edge, forward and backward displacements, and changes in instruction
   length. Test the signed-byte boundaries −129, −128, 127 and 128 and a
   label reached by both a nearby and a distant jump. An implementation
   that always falls back must fail this test.
3. **Discharge the starting premises.** State an independently recognizable
   fragment and prove the planner and near emitter succeed on it. List
   remaining restrictions explicitly. Extend the fragment as each
   restriction is discharged.
4. **Connect to export.** Reuse the [staged lowering lemmas](../../lib/native/bytes_level/bytes_level_staged.hthr)
   to establish the emitted bytes. Check that the actual
   [owned export path](../../crates/cli/src/owned.rs) is covered.
   Its `oc_bundle` uses `short_pairs` but makes its own choice between
   emissions. Either share the proved implementation or prove that this
   path satisfies the same contract.

### What is proved so far

The [branch proofs](../../lib/native/bytes_level/bytes_level_plan_sound.hthr)
import the planner. Running the planner incurs no proof work.

* **Success and execution.** `Program::lower_both_of_planned` proves
  step 1 from the single premise that `lower_planned` succeeded.
  `lower_at_plan_short` equates lowering the selected placement with
  the program returned by `lower_planned_short`. Either choice inherits
  the existing execution contract through `lower_planned_short_tracks`.
* **Selection.** `short_pairs_iff` characterizes membership using the
  near scan. The label must be above the reserved floor, belong to the
  indicated routine according to the scan, and have at least one incoming
  jump. Every such jump must find the label and satisfy both bounds.
  Forward distance is measured from the end of the near instruction
  because shortening it moves the target by the same amount. Backward
  distance is measured from the end of the two-byte instruction.
* **Encoding at a jump site.** `short_target_bytes` starts at the
  owning routine's placement row, with optional saves and slots and a
  body that does not start with `Short`. It proves that the emitter reads
  the selected flag and that both conditional and unconditional jumps
  encode the short displacement using the final offsets. This includes
  empty bodies followed by another row's short labels.
* **Whole-program layout.** [`Program::short_layout`](../../lib/native/bytes_level/bytes_level_shorten.hthr)
  takes only a successful lowering. Replacing every selected jump in
  that output with its short form passes all of `Prog::laid_out`.
  The [scan proof](../../lib/native/bytes_level/bytes_level_scan.hthr)
  relates every incoming edge and target to the assembler's offsets.
  The [distance proof](../../lib/std/arch/x86_64/x86_64_shorten_lands.hthr)
  bounds the gap between every label and every instruction boundary
  after all replacements. This covers crossing jumps, calls and any
  existing short branches. The [displacement lemmas](../../lib/std/arch/x86_64/x86_64_relative_fit.hthr)
  turn those bounds into the actual 8-bit and 32-bit landing checks.

### When the second lowering succeeds

Rewriting the near program gives a precise specification for a second
walk of the source. `Program::lower_at_short_pairs` proves that the
walk returns exactly this program given [`RetryPlan`](../../lib/native/bytes_level/bytes_level_retry.hthr).
At each routine the frame request and save count must agree. A successful
body emission must replay with the shortened prefix, preserve the file
and label supply, and leave related placement suffixes. The proof handles
routine opening and closing, guarded and plain walks, and the final
layout check. With at least one selected label, `lower_both_shortened`
then proves the planner takes that result. The fallback plays no role in
the retry proof.

A counterexample explains why the suffix matters. Put an `Exit` before
an empty identity routine followed by a branch. A zero-slot delimiter
used to appear at the front of the next row during shortening.
`frame_moves` read this `CallSlots(0)` as a copy from RAX to RAX and
refused because RAX was empty. The planner now puts a `Saving` tag
before slot counts and separates adjacent empty rows with `Saving(0)`.
[`Program::frame_moves_stop`](../../lib/native/bytes_level/bytes_level_plan_boundary.hthr)
proves that at any planned row boundary the move scan leaves the whole
suffix untouched, for any choice of short labels.

[`Program::retry_of_local`](../../lib/native/bytes_level/bytes_level_retry_local.hthr)
reduces the second walk to the framed body of each routine. Given a
successful plan and near lowering, the caller supplies an invariant on
the prefix of the **near** walk and proves `LocalEmissions` at the
canonical pair of placement suffixes. A successful body must emit the
shortened prefix with the same file, frame and label supply, and restore
the invariant at the next row. The proof accounts for the optional
`Saving(0)` delimiter itself. It derives [equal frame requests](../../lib/native/bytes_level/bytes_level_retry_request.hthr)
at every planned suffix and handles [entry copies, result reloads and
specialized fills](../../lib/native/bytes_level/bytes_level_retry_fill.hthr).

[`Program::retry_of_consumption`](../../lib/native/bytes_level/bytes_level_retry_consume.hthr)
states the obligation on the planner's body places directly. The
[row count](../../lib/native/bytes_level/bytes_level_retry_count.hthr)
determines which row to use. If its body does not start with `Short`,
[`Program::decode_row`](../../lib/native/bytes_level/bytes_level_retry_decode.hthr)
recovers the exact label list and the common body prefix, and proves
both following rows stop the move scan. A body must consume that prefix
and preserve the caller's invariant on the near walk. A routine with
stack arguments can leave matching result reloads before the boundary.
The theorem handles the reloads and restores the next row's alignment.

The local proofs separate three questions.

- **What can the emitter read?** [Frame moves](../../lib/native/bytes_level/bytes_level_retry_moves.hthr)
  consume the same part of a common prefix when both tails stop the scan.
  [Calls, system calls and exits](../../lib/native/bytes_level/bytes_level_retry_call.hthr)
  use that relation. [Leaf emission](../../lib/native/bytes_level/bytes_level_retry_leaf.hthr)
  covers ordinary and fused instructions, prefetch, indexed updates and
  allocation for unchanged placement. `Program::retry_leaf` discharges
  the stop-label condition for both guard policies.
  [Instruction planning](../../lib/native/bytes_level/bytes_level_retry_fusion_plan.hthr)
  proves the length and lookahead bounds for every successful
  `plan_instrs` on a list without allocation. Fused groups account for
  every skipped instruction. Only an eight-byte load or a resize can
  start the relevant scan, so even a final `Folded` can be safe.
  `retry_planned_instrs` consumes the exact plan with arbitrary,
  independently chosen suffixes.
- **Which jumps change?** [Label ownership](../../lib/native/bytes_level/bytes_level_retry_labels.hthr)
  connects a label occurrence after a routine entry to the short labels
  in its row. Reserved targets, including the guard stop, stay near.
  [`Body::nested_rows`](../../lib/native/bytes_level/bytes_level_retry_nested.hthr)
  proves by induction that successful ordinary and in-pass emission
  preserve the active routine when the incoming label supply covers
  the routine numbers. `Program::after_body_picks` uses this for an
  arbitrary preceding body and arbitrary branch arms.
  [Loop targets](../../lib/native/bytes_level/bytes_level_retry_loop_picks.hthr)
  cover the head and exit, plus the work label for rotation. The
  target choices use inclusion in the laid-out near program.
- **Which path does the emitter take?** [Branch proofs](../../lib/native/bytes_level/bytes_level_retry_cmov.hthr)
  handle conditional moves. [`retry_shared_body`](../../lib/native/bytes_level/bytes_level_retry_shared_plan.hthr)
  recovers both instruction walks from successful shared-exit planning
  and derives the label choices for allocation-free arms.
  [Loop proofs](../../lib/native/bytes_level/bytes_level_retry_loop.hthr)
  compose plain loops and the pass of a rotated loop.
  [`retry_again_leave`](../../lib/native/bytes_level/bytes_level_retry_pass.hthr)
  threads different tails through a test, a back edge and an exit.
  [Gated recognition](../../lib/native/bytes_level/bytes_level_retry_gate.hthr)
  depends only on the first three places. `emit_planned_cmov` derives
  emission directly from successful conditional-move planning for
  any suffix. [Loop decoding](../../lib/native/bytes_level/bytes_level_retry_rotation.hthr)
  recovers both register lists and keeps the rotation and threading
  markers distinct across suffix changes.
  [`retry_choose_loop`](../../lib/native/bytes_level/bytes_level_retry_choose_loop.hthr)
  handles the complete dispatch in order, including rejection and
  fallback to a plain pass. It requires agreement on success and failure
  of the inner marked passes. For [an immediate back edge](../../lib/native/bytes_level/bytes_level_retry_owned_latch.hthr)
  with three folded markers, `retry_owned_latch` derives the two
  jump choices and the second emission from a successful rotation,
  proves the exact remainder and accounts for four reserved names.
  [Threaded passes](../../lib/native/bytes_level/bytes_level_retry_thread.hthr)
  consisting of `Again` or `Leave` preserve both outcomes of the
  register shuffle. Only `Again` needs the head label choice.

**Open part of step 2.** Derive `RowEmissions` for every successful
plan. Show that body places cannot begin with `Short`, handle the two
places used by allocation and the separate indexed-update planner,
and derive `ThreadSteps`, `LatchSteps` and the plain pass retry for
general loop bodies. Composition must carry the supply and inclusion
of intermediate outputs in the near program through the walk.
The [local tests](../../lib/_tests/native/bytes_level/bytes_level_retry_tests.hthr)
prove the second lowering for an empty row followed by a branch with
two selected labels and exercise a fused load and comparison with
arbitrary following placements. They also check a folded constant
across different tails, shared-exit recognition, unmarked rejection,
a successful latch with a failing fallback, a refused threaded shuffle
and a loop inside a branch.

The [planner tests](../../lib/_tests/native/bytes_level/bytes_level_plan_tests.hthr)
cover the four boundary values, a shared target, and an example deriving
retry success from body proofs. They also compare the actual retry with
the specified rewrite for the `Exit` regression, guarded recursion and
a backward loop. Steps 3 and 4 remain open.

For the export step, compare against the existing certificate on small
programs and CutSat.
Independently corrupt a branch target, placement and output byte and
require rejection. Keep the existing public theorems and assumptions
visible throughout the experiment.

## What the performance experiment must tell us

On `60f3cd57d`, one CutSat export with warm module images, fresh lowering
and fresh proof verdicts took about 117 seconds. Certificate checking
accounted for 55 seconds. For 17,872 bytes of program code, the driver
generated 7.3 MB of Heather source, including 14,094 definitions and
5,938 theorems. These are observations from one development build.

An isolated experiment replaced the ownership checks for 68 functions
with one closed proof by `refl`. The staged proof took about 3.1 seconds.
The single proof ran out of kernel fuel. The [untrusted evaluator](../infrastructure/untrusted-evaluator-design.md)
computed the predicate in about 166 ms. Only the staged proof established
the result for all 68 functions in that experiment.

For lowering and byte emission, aim for **400 ms** against roughly
27 seconds of attributed work. Measure data construction, closed evaluation
and proof checking separately. Compare fresh verdicts at the same worker
count, record peak memory and evaluation steps, and report cache hits
separately. A 50× improvement in the full export would also require
addressing dependency loading and optimization.

The most valuable work to remove is a computation whose answer follows
from a general theorem, as with slot coverage. For computations that
remain, a [compiled evaluator](../infrastructure/testing-architecture-design.md#33-needs-heather-in-heather-first)
is a longer-term possibility. Before it can justify kernel decisions we
need an adequacy argument connecting the closed term, its representation,
execution and decoded answer, with an independent way to check the
bootstrap. A compiler correctness theorem is one ingredient in that
argument. Until then the untrusted evaluator can suggest answers and
measure costs, and the kernel checks the evidence.
