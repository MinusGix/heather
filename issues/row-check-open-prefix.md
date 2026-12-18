---
title: Checking a retry with a symbolic program prefix exhausts the memory budget
status: open
labels: [elaboration,performance]
area: language
created: 2026-12-18
updated: 2026-12-18
---

The second body of the two-routine placement test is cheap to check
with the actual first routine's code. Generalizing the program prefix
to a variable exhausted a 6 GiB address-space budget in the original
test module. A separate one-theorem probe reproduces the problem at
2 GiB, even with warm dependencies.

Reproduce on `ec13b44f4`, which still contains
`bytes_level_retry_tests::RowCheck`, by saving this probe as
`target/row_open.hthr`. Direct shortening removed that client. The
underlying conversion cost remains unresolved.

```heather
import bytes_level_retry_tests;
import bytes_level_plan;
import function_ir_lower;
import function_ir_lower_calls;
import x86_64;
import x86_64_asm;
import list;
import logic;

theorem open_step(prog: Prog): RowCheck(1, worker(), [], prog, 2, RoutinePlan([], [Folded, Into(Rax), Into(Rax)])) {
    ⟨refl, Exists([], ⟨refl, ⟨⟨refl, refl⟩, refl⟩⟩)⟩
}
```

```sh
HEATHER_KERNEL_WORKERS=1 HEATHER_MODULE_WORKERS=1 HEATHER_RUNS=off \
  target/debug/heather check --limits dev,cpu=23,memory=2G --no-daemon \
  --cache-dir target/cli-check-images --timings target/row_open.tsv \
  --deny-axioms target/row_open.hthr
```

The rail reports `row_open::open_step`. For a control, remove the
parameter and substitute `first_code()` for `prog`. Under the same
limits the control passed with about 13 ms charged to the declaration.
The committed two-row regression uses the concrete first routine.

Isolate the expensive conversion or diagnostic step. It is still
unknown whether the symbolic proof should close by reduction alone.
The checker should accept or diagnose it within the same budget.
