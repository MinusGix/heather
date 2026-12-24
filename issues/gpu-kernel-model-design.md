---
title: Choose the GPU execution model and kernel-language level to prove against
status: open
labels: [gpu,semantics,design,research]
area: gpu
milestone: [gpu-model]
created: 2026-10-20
updated: 2026-12-24
---

Write kernels for GPUs in a language about as high as Triton, and prove them correct against a model of the GPU, as the native compiler does for x86. This issue owns the first step, a design note that settles:

1. **The model.** Threads, warps and blocks, the kinds of memory, and which rules about order and synchronisation come first.
2. **The level of the language.** Whole tiles, as in Triton, or lower. And what "efficient" means as a statement: a cost in a model, not measured time.
3. **What it takes from the rest.** Heather has a concurrent model of x86 (`lib/x86`) and a compiler from ordinary functions to proved machine code (`docs/native/compiler-design.md`). Can a GPU kernel be an ordinary Heather function too, with ownership of parts of a buffer for its threads? Floating point is [[floating-point-formalization]].

Nothing gets built until the note exists and Minus has read it.

The text before the move to K1: `git show legacy-final-2026-12:issues/gpu-kernel-model-design.md`.
