---
title: The bytes-level register planner cannot hold more values than registers
status: open
labels: [native,x86,planner,bytes-level]
area: heather-in-heather
created: 2026-12-01
updated: 2026-12-03
milestone: [nh-ownership]
blocked-by: [bytes-level-frame-slot-place]
---

The bytes-level register planner (`lib/native/bytes_level/bytes_level_plan.hthr`,
`Program::plan`) walks each routine over the lowering's own register file and
tries each candidate register by the lowering's own step, so every plan it
returns is one `Program::lower` accepts (the lowering checks every place
anyway). Since 2026-12-02 it:

- uses the callee-saved registers (`Saving(n)`): a value read after a later
  call takes one first and is never put in RAX; a routine with no call takes
  them only for room. Nine caller-saved and six callee-saved registers hold
  fifteen live values (fourteen in a program that guards, which keeps RBP);
- folds 64-bit constants every read of which takes an immediate, and a
  comparison read only as its leaf's branch or exit bit (`Folded`);
- plans a branch's arms yes-then-no and, where that join loses a value
  read after, no-then-yes too (the call-answer-in-RAX join);
- keeps a loop's next words and a routine's answers out of the registers
  the sequential close moves write before reading them (`PlanCx::avoid`);
- emits `Short(name)` for labels in a byte's reach (`Program::plan_short`,
  lowering twice; `Program::plan` stays near-only for its kernel cost);
- explains a refusal: `Program::plan_refusal`, `Program::refusal(places)` and
  `Program::lower_planned_refusal` (`bytes_level_refusal.hthr`) name the
  routine, the path into the body, the node, its place, the registers'
  contents and the file's knowledge.

What it still cannot do, each a refusal (safe, but a program that does not
reach x86):

- **Hold more live values than registers.** The lowering has no place for a
  value in a frame slot outside a call's own saves, so general spilling is a
  lowering change first ([[bytes-level-frame-slot-place]]).
- **Keep a call's answer past a later call.** The answer lands in RAX, which
  the next call's answer takes; the bytes level has no copy the planner can
  insert, and a call's `Spilling` mask cannot restore an answer register.
  The program has to compute from the answer (or `Copy` it) before the next
  call. Pinned by `twice_why` in the probes.
- **Some two-word answers after a call in one arm** (a scanner's return
  tuple `(kind, next)`, `next` a loop call's answer): the planner reports
  "its answer: the words (4, 5) cannot be moved to the result registers,
  where rdx holds 5". Pinned by `scan`
  and `second_kind` in `lib/_tests/lang/ownership/owned_multifn_tuples_tests.hthr`,
  which check, place and run but do not lower.
- **A loop whose next words are a cycle of its state words** (`next = [s1,
  s0]`): the close moves one after another, so one of the cycle's moves
  clobbers another's source. `PlanCx::avoid` keeps fresh next words out of
  the way; a pure permutation needs a parallel move in `plain_close`.
- **Cost under the kernel.** A plan is a few hundred thousand kernel steps
  per small routine; a `refl` probe gets about a million. Real kernels are
  planned by the compiler (`compile-x86`), not in closed theorems.

Probes: `lib/_tests/native/bytes_level/bytes_level_plan_tests.hthr`.
Related: [[function-ir-values-in-kept-registers]], [[planner-branch-output-from-call]]
(the FunctionIR planner's counterparts), [[bytes-level-translation]] (item 5's
entry 6, the refusal report), [[owned-lifted-loop-words-past-eight]] (a
routine of nine words, which no plan can take; a loop's dead words are now
trimmed after placement).

## Log

- 2026-12-01: filed. The first planner used only the caller-saved pool, never
  folded, never shortened, and lost RAX across calls.
- 2026-12-02: the planner above. Findings on the way, each fixed in the
  planner: a folded constant cannot be a compare's left operand nor a
  subtraction's or bitwise node's right one (the lowering loads neither), so
  those reads keep it in a register (`node_hard`); a loop's close clobbered a
  next word placed in a later state word's register (`PlanCx::avoid`); a hinted
  register was tried twice. The ownership customers (owned_customers, surface,
  placement probes) plan and lower as before.
- 2026-12-03: A return tuple's answer close: `scan` (`→ (kind: u64, next: u64)`, `next` a loop call's answer in one arm) is refused at routine 0, "its answer: the words (4, 5) cannot be moved to the result registers, where rdx holds 5"; `second_kind` (two calls of it) likewise. Both check, place and run (lib/_tests/lang/ownership/owned_multifn_tuples_tests.hthr). Listed above.
