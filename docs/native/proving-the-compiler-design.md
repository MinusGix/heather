# Proving that the compiler will work

> Taken up in [The native compiler](compiler-design.md#8-results-that-carry-their-proofs), which also
> says when a proof can replace a check.

**Design proposal · 18 December 2026**

[Compilation vision](../compilation-vision.md) · [Current architecture](architecture.md) · [What compiling proves today](compiler-theorem.md)

The [native performance map](native-performance-map.md) records the
cost of shortening emitted assembly directly and the remaining work
to prove the producer succeeds on all supported inputs.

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

The nonallocating [owned compiler](../../crates/cli/src/owned.rs)
now emits each routine with near jumps once. Its
[`direct_emission`](../../lib/native/bytes_level/bytes_level_direct.hthr)
joins those fragments for a global scan, shortens the fragments with one
label index, then joins the result for layout and encoding. The stop
after the last routine is part of both layouts for guarded programs.
Allocating programs retain their own lowering.

There are two distinct questions. Does the producer always deliver
well-laid-out assembly once near emission succeeds? Will every such
result pass the execution and byte checks? The layout proof answers the
first. Every certified export still checks the second on its own output.

### What is proved so far

The [branch proofs](../../lib/native/bytes_level/bytes_level_plan_sound.hthr)
import the planner. Running the planner incurs no proof work.

* **Reference implementation.** `Program::lower_both_of_planned` proves
  the old two-pass implementation succeeds if `lower_planned` succeeds,
  allowing a fallback to near jumps.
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

### What direct shortening buys us

* **One decision per label.** [`Prog::shorten_indexed`](../../lib/native/bytes_level/bytes_level_relax_sound.hthr)
  proves that testing the label index gives the same program as using
  the specification at each jump. `Program::lower_direct_of_near` gives
  the exact shortened program and layout success, with no second
  emission premise.
* **Composition.** [`join_shortened`](../../lib/native/bytes_level/bytes_level_fragments.hthr)
  and its guarded variant commute the rewrite with joining fragments.
  [`direct_emission_eq` and `direct_emission_layout`](../../lib/native/bytes_level/bytes_level_shorten.hthr)
  instantiate this for the compiler. Given one fragment per plan row,
  the code equals whole-program relaxation, the flat places agree with
  `placed_parts`, and a valid near layout stays valid. These statements
  are independent of loop recognition, fusion and register allocation.
* **Certificate data.** [`placed_rows`](../../lib/native/bytes_level/bytes_level_placed_rows.hthr)
  retains a shared suffix per routine. If an empty routine precedes a
  short-label row, `Saving(0)` delimits the row even when no registers
  are saved. `Program::placed_rows_stop` connects the serializer to the
  proof that frame moves stop at a planner boundary.
  [`emit_staged`](../../lib/native/bytes_level/bytes_level_staged.hthr)
  records cuts during near emission. Each cut refers to instruction
  counts, which survive shortening, and takes its final placement length
  and short-label flags when serialized. `write_cut_shortened` proves
  the local change of suffix for the actual assembly rewrite.
* **Independent checking.** The generated proof still establishes
  lowering at the final placement using the exact proposed fragments.
  It also establishes assembly at the final offsets. `BytePrefix`
  combines the checks of each byte window and its natural-number
  spelling, carrying both facts into the next window. No stored answer
  from the near layout justifies executing shortened bytes.

### Remaining producer guarantees

1. Prove that the staged near emitter agrees with ordinary near
   lowering and produces one fragment per planned routine, including
   the guards and rooms the compiler supplies. Derive the near layout
   premise from that agreement.
2. Prove that the generated cuts and shortened fragments satisfy the
   checker for every supported input. A possible simplification is to
   certify near fragments and transport execution for **compiler-generated**
   code. Relate instruction boundaries, fallthrough, stack return
   addresses and final observations. An arbitrary callee can observe a
   changed saved return address. Layout alone gives no such equivalence.
   Keep checking final lowering until a replacement proves the same claims.
3. Give an independently recognizable input domain and prove planner
   and near-emitter progress on it, including frame bounds. Extend the
   domain explicitly for allocation. Preserve the success and execution
   results for the reference API until its remaining callers migrate.

The old conditional retry proofs are available at `ec13b44f4`.
[Regression tests](../../lib/_tests/native/bytes_level/bytes_level_plan_tests.hthr)
compare the direct rewrite with a forced second lowering for guarded
recursion, loops and empty rows. They force short instructions so a
near fallback cannot mask a missed optimization.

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
