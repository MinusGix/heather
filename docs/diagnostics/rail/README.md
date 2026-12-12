# rail: a run stopped at a resource limit

The run was stopped at one of its resource rails (`--limits`,
`HEATHER_LIMITS`, the workspace's `[defaults] limits`; `heather env` says
which it ran under and where they came from). The exit code is 3. What the
run reported before it stopped is in its record (`heather show run:last`);
the stop names the declaration that was running.

- `rail/cpu`: the run used its CPU time. The soft CPU limit is two
  CPU-seconds under the hard one; at the soft one the run reports and
  ends, before the hard one's `SIGKILL`. Usual causes: a declaration whose
  conversion or proof search is slower than it should be
  (`docs/proof-patterns.md` has the usual costs), or a whole-library run
  under a rail meant for one module. Measure before raising it:
  `--timings <file.tsv>` attributes the time per declaration, and after
  a stop `<file>.open.tsv` names the one that was running
  (`heather show run:last#timings`). If it is expected to be slow, raise the
  rail for that run: `--limits dev,cpu=600`.
- `rail/memory`: an allocation was refused at the address-space limit (or
  a thread's stack could not be mapped). The line before the report says
  how large the allocation was. Deep conversion workloads are
  memory-superlinear; a term that grew far beyond its source is the usual
  cause. Raise it deliberately for one run: `--limits dev,memory=16G`.

A run killed outright — at the hard CPU limit, by the kernel's
out-of-memory killer, by `kill -9` — cannot report: its record has no
`end.json`, and `heather show runs` says it did not finish.

An interrupt (`SIGINT`, Ctrl-C) is not a rail and has no code: the run
says it was interrupted and what it was checking, and exits 130.
