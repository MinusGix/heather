---
title: Thirteen std::world proofs exceed the small-kernel replay budget
status: closed
labels: [kernel,performance,testing]
area: kernel
milestone: [none]
created: 2027-01-01
updated: 2027-01-01
---

## 🔴 ALSO FAILING ON MASTER

On 2027-01-01, a clean checkout of `master` at `1ab363b1e600165c73351bb27f336e1a42542938` failed 1 of 1 selected tests. It reported 13 proofs outside the recorded list. The names match all 13 from the workspace run on `perf/100x-wave-a` at `f51f8db12d34`.

```sh
scripts/test --release -p heather-k1-cli --test library the_rest_of_std_in_the_small_kernel
```

The test checked 16,878 declarations with a budget of 5,000,000 steps apiece. Of 456 unfinished names in total, 443 were on the list of 459. The remaining 13 are below. The report groups step and depth limits together.

| Module in `std::world` | Declarations |
| --- | --- |
| `multi_disk` | `MultiDisk::ask_preserves_tickets`, `MultiDisk::less`, `SplitDisk::Example::demo_spec`, `SplitDisk::Example::open_step_ok`, `SplitDisk::ask_preserves_tickets`, `SplitDisk::copy_preserves_ticket`, `SplitDisk::copy_two_open_files_conserves`, `SplitDisk::less`, `SplitFile::less` |
| `open_fd` | `StandardDisk::ask_read_byte_at_less`, `StandardDisk::ask_read_chunk_less`, `StandardDisk::read_raw_line_len::loop_eq` |
| `open_fd_list` | `OpenFdList::paste_round::loop_eq` |

## Done when

The test passes at the current budget without adding names to the list. Check the terms emitted for the loop equations and the shared definitions that the other proofs unfold. Leave the independent small kernel intact.

## Resolution on Wave A

On 2027-01-01 the same release test passed (1 of 1). The budget and the list stayed unchanged. No change to `crates/k1` was needed.

- `1de7ace82` factors the answers for zero and failed requests. `copy_preserves` keeps a property of the reader over each read, including both ways the copy can fail. Applying it to tickets lets the proof reason about the two closes separately.
- `030369fc6` reuses the inferred equation for a word range with an early exit. `fc0670138` moves reading one byte and pasting one column out of their respective loop bodies.

These step counts come from replaying the linked declarations one at a time in `k1::Env`.

| Declaration | Steps |
| --- | ---: |
| `SplitDisk::copy_preserves_ticket` | 1,398 |
| `SplitDisk::copy_two_open_files_conserves` | 4,547,389 |
| `SplitDisk::Example::open_step_ok` | 1,055,181 |
| `SplitDisk::Example::demo_spec` | 635,932 |
| `StandardDisk::read_raw_line_len::loop_eq` | 40,856 |
| `OpenFdList::paste_round::loop_eq` | 34,131 |
