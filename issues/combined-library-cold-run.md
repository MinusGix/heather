---
title: Make the first combined library check reliable on a cold Cloud checkout
status: open
labels: [testing,performance]
area: infrastructure
created: 2026-12-30
updated: 2026-12-30
---

On clean master 5fcd8dd7a60c21f2f86a976e6cc8071cbf961326 a fresh target
directory and `scripts/test --library` reached the check of std, native,
heather, K1, x86 and std_together, then stopped with SIGKILL (137).
The process had the normal 16 GiB address space and 1,500 CPU second
limits. This was a four-CPU Cloud worker also running other checks.
No assertion failed. There was no cgroup OOM kill recorded. The signal
alone does not identify which limit, if any, was responsible.

Repeating that command's library check with the resulting cache passed
58,492 declarations and 70 tests in 1,866 files. The run reused 1,774
entries and checked the remaining 92. On the JavaScript branch the
cold check also stopped and the warm one passed. This had happened
on 026547ebf5ef9b10a616513af2ef62ca87de83fc as well.

Measure elapsed time, CPU, address space and exit signal together on
a cold run. Separate time spent checking source from reading already
checked imports. The first run should finish under the normal limits
and report the expensive modules even if the process is interrupted.
A retry from a partial cache cannot establish that.
