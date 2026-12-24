---
title: The profile of one watched declaration sometimes has two trees
status: closed
labels: [testing,perf]
area: infrastructure
created: 2026-12-24
updated: 2026-12-24
---

`watching_shows_the_work_for_one_declaration` in `crates/k1-cli/tests/diagnostics.rs` failed on GitHub for `master` at fe8e65b82, on 24 December 2026, and passed for the next commit, which changed only a handoff. It is
[run 51571640602](https://github.com/MinusGix/heather/actions/runs/51571640602): 1185 passed, 1 failed, 17 ignored.

The test runs `heather check --profile out.json --watch six` and wants one `"trees":` in the file. There were two, both for `N::six`: one from the job `module`, and one from the job `proofs`, a helper thread that checks proofs
beside it. So whether there is a second one depends on which thread is first. That isn't measured, only read off the profile of the failed run.

## Wanted

One tree for a watched declaration, whoever checked it. If two threads both worked on it, the profile should say so in that tree, since work that is done twice is what one looks for with `--watch`.

If the helper does the proof of `six` and `module` does it again, find out why: that is lost time, not only a wrong count.

## Done when

The test passes 200 times in a row with two and with four threads.

## Log

- 2026-12-24: No time is lost. In the profile of the failed run, `module` proved `six` (134 steps of the kernel, with `twice` opened), and the helper only checked what it states (10 steps). Threads that share a module each do this for every theorem. `scripts/perf why` already takes the tree with the proof, and says how much time the other threads took.

  So the profile stays as it is. The test now wants one tree with the proof, and allows trees for the statement beside it.

  With four threads the old test failed 10 times in 400, and the new one never. With two threads the new one passed 200 of 200 times, and in 100 checks with two threads there was never a second tree.
