---
title: Meet a Wp callee contract from a lowered function's theorem
status: closed
labels: [native,x86,proofs]
area: heather-in-heather
milestone: [hih-pl-wp]
created: 2026-10-24
updated: 2026-12-24
---

`Wp`'s `CallTo` enters a function by its `Callee` contract
(`lib/std/os/linux/linux_x86_64_wp.hthr`), and `Callee::Returns` is met
either by `Wp` over the function's body (`Callee::returns_by`) or by steps to
its return (`Callee::returns_of_steps`). S4's verified lowering proves a
lowered function as `Site::Returns` (`lib/std/arch/x86_64/x86_64_stack_runs.hthr`):
machine steps over a `Stack<M>`, the program resident at the site, a
postcondition over the states. Nothing yet turns the second into the first,
so a compiled function cannot be the callee of a `Wp` program.

## Scope

- A view that holds of a stack region (`DataRegion::stack`) and the
  program's code gives what `Site::Returns` asks: `Site::Resident`, RSP at
  `stack.at(i)` with the return address read there.
- The bridge: from `Site::Returns(stack, entry, pre, post)`, a `Callee` whose
  pre/post are those read through the view, with `Callee::Returns` proved by
  `returns_of_steps` (`linux_steps_of_machine` turns the machine steps into
  Linux's). The view after the call is read off the memory the callee
  returns with; for the buffer view that is the region's cells.
- One control: a FunctionIR function, lowered and proved by S4, called from a
  `Wp` program.

## What it assumes from elsewhere

- **[[wp-stack-items]]** owns `Callee` and the `CallTo` arm.
- **[[function-ir-verified-lowering]]** owns `Site::Returns` and the lowering's
  theorem.
- **[[io-image-process-stack]]** owns the process's stack region. Assumed
  here: only that `DataRegion::process_stack(size, top, depth, placed)` is a
  `DataRegion` of the ELF theorem's profile `X86Profile::process(size, top,
  depth)` whose top is the entry RSP (landed 2026-10-31).

## Log

- 2026-10-25: S3.2's compiler did not need this ([[native-effect-source-compiler]], closed): it refuses `Call` regions and proves its code without `Wp`. A leaf that calls a lowered function would, so this is on [[native-compile-wider-leaves]]'s path.
- 2026-10-31: the process stack region landed ([[io-image-process-stack]]): the ELF theorem's process relies on a stack below the entry RSP, so a compiled callee can spill into `DataRegion::process_stack` instead of the frame.
- 2026-12-24: Closed: done. A compiled function's theorem is stated for one thread, and a proved function can be called from other code. lib/x86/Thread/Calls.hthr, calls and resumes; lib/x86/Thread/Programs/Call.hthr; lib/native/examples/machine.hthr, sum_right
