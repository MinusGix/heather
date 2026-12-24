---
title: Design how Heather would check a GPU kernel
reviewed: 2026-12-23
milestone: gpu-model
---
## Done when
We have a design that explains how several threads can safely add up parts of a dot product, where they must wait for each other and what we could prove about the cost.

## Evidence
Heather has a detailed model of an x86 processor, including several threads and their memory. The GPU proposal still leaves open how threads share memory and which operations a Heather program would describe.

## Remaining
Work through the same example one thread at a time and in whole tiles. Show what goes wrong if someone removes a necessary wait.

## Resume
Write the design from [[gpu-kernel-model-design]]. Trace a partial final tile, shared-memory visibility and synchronization. Compare proof obligations and distinguish operation counts from elapsed time.

## Handoff
The roadmap asks for a design at this stage. Leave a worked example, a rejected variant and the first test a future implementation should pass.
