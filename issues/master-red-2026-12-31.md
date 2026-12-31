---
title: Master red 2026-12-31 (library.rs the_rest_of_std_in_the_small_kernel, lints)
status: open
labels: [testing, sentinel]
area: infrastructure
created: 2026-12-31
updated: 2026-12-31
---

Nightly sentinel on master `9ced6fcdb429040c8194d68d66f61900b469055c` (docs(perf): record broad narrow-part breadth sweep and top-10 priorities).

`== suite: 1603 passed, 1 failed, 11 ignored ==` and `== lints: FAILED ==`. Last full run where everything passed:
`89a28c84b946` (2026-12-30, 1545 passed).

These are separate causes: nine new declarations that the small kernel doesn't finish, and four clippy warnings in two files of Rust.

| Failure | Broken by, in the record | What the logs add |
|---|---|---|
| `the_rest_of_std_in_the_small_kernel` | `99090f71e` Merge branch 'perf/scale-bench-and-arch' | That commit broke it for `word_stop`, which is mended. The nine names that fail now came with `5594bb686` |
| lints | `5fcd8dd7a` Merge remote-tracking branch 'origin/master' into std-ergonomics-wave1 | True for the warning in `calls.rs`. The three in `elf.rs` are in code that `1f7210f19` added later |

## the_rest_of_std_in_the_small_kernel

`scripts/test -p heather-k1-cli --test library the_rest_of_std_in_the_small_kernel`

```
---- the_rest_of_std_in_the_small_kernel stdout ----
std: 16842 declarations, 454 unfinished of 459 on the list, 9 new, 0 that don't exist any more

thread '<unnamed>' (23118) panicked at crates/k1-cli/tests/library.rs:106:9:
std: the small kernel doesn't finish these in 5000000 steps:
  std::world::multi_disk::MultiDisk::ask_preserves_tickets
  std::world::multi_disk::MultiDisk::less
  std::world::multi_disk::SplitDisk::Example::demo_spec
  std::world::multi_disk::SplitDisk::Example::open_step_ok
  std::world::multi_disk::SplitDisk::ask_preserves_tickets
  std::world::multi_disk::SplitDisk::copy_preserves_ticket
  std::world::multi_disk::SplitDisk::copy_two_open_files_conserves
  std::world::multi_disk::SplitDisk::less
  std::world::multi_disk::SplitFile::less
Did your change make them more expensive? If it has to be so, or they are new, run `UNFINISHED=write scripts/test -p heather-k1-cli --test library std`. The commit says why.
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
```

The test broke twice since the last green run, so the record names the first commit. Run by hand in the sentinel's checkout, or
taken from the logs of its search:

| Commit | What the small kernel doesn't finish |
|---|---|
| `ed0f35c88` | passes |
| `99090f71e` | `std::memory::heap::setup::word_stop` |
| `1504c6b05` | `word_stop` |
| `5594bb686` Add unified PCM resource-algebra IR pass, soundness proof, and MultiDisk/SplitDisk | `word_stop` and the nine of `multi_disk` |
| `724339545` fix(std): simplify word_stop proof in heap setup for small-kernel fuel | the nine of `multi_disk` |
| `9ced6fcdb` | the nine of `multi_disk` |

## lints

`scripts/test --lints` (clippy of Rust 1.100.1)

```
warning: this `if` can be collapsed into the outer `match`
  --> crates/k1-arena/src/calls.rs:70:21
   |
70 | /                     if self.try_congruence(l, r, |k| k.same_elim_nat(*el, xl, *er, xr))? {
71 | |                         return Ok(None);
72 | |                     }
   | |_____________________^
   |
   = help: for further information visit https://rust-lang.github.io/rust-clippy/rust-1.100.0/index.html#collapsible_match
   = note: `#[warn(clippy::collapsible_match)]` on by default
help: collapse nested if block
   |
68 ~                     if self.open.is_none() && xl.len() == xr.len()
69 ~                     && self.try_congruence(l, r, |k| k.same_elim_nat(*el, xl, *er, xr))? => {
70 |                         return Ok(None);
71 ~                     }
   |

error: `heather-k1-arena` (lib) generated 1 warning (run `cargo clippy --fix --lib -p heather-k1-arena -- --no-deps` to apply 1 suggestion)
error: `heather-k1-arena` (lib test) generated 1 warning (1 duplicate)
warning: manual implementation of `.is_multiple_of()`
   --> crates/k1-cli/src/inspect/elf.rs:512:54
    |
512 |                 if sh_entsize != 4 || sh_size < 4 || sh_size % 4 != 0 || !range_fits(sh_offset, sh_size, n) {
    |                                                      ^^^^^^^^^^^^^^^^ help: replace with: `!sh_size.is_multiple_of(4)`
    |
    = help: for further information visit https://rust-lang.github.io/rust-clippy/rust-1.100.0/index.html#manual_is_multiple_of
    = note: `#[warn(clippy::manual_is_multiple_of)]` on by default

warning: manual implementation of `.is_multiple_of()`
   --> crates/k1-cli/src/inspect/elf.rs:525:39
    |
525 |                 if sh_entsize != 4 || sh_size % 4 != 0 || !range_fits(sh_offset, sh_size, n) { return (0, 23); }
    |                                       ^^^^^^^^^^^^^^^^ help: replace with: `!sh_size.is_multiple_of(4)`
    |
    = help: for further information visit https://rust-lang.github.io/rust-clippy/rust-1.100.0/index.html#manual_is_multiple_of

warning: manual implementation of `.is_multiple_of()`
   --> crates/k1-cli/src/inspect/elf.rs:551:16
    |
551 |             if p_filesz % 16 != 0 || !range_fits(p_offset, p_filesz, n) { return (0, 22); }
    |                ^^^^^^^^^^^^^^^^^^ help: replace with: `!p_filesz.is_multiple_of(16)`
    |
    = help: for further information visit https://rust-lang.github.io/rust-clippy/rust-1.100.0/index.html#manual_is_multiple_of

error: `heather-k1-cli` (lib) generated 3 warnings (run `cargo clippy --fix --lib -p heather-k1-cli -- --no-deps` to apply 3 suggestions)
error: `heather-k1-cli` (lib test) generated 3 warnings (3 duplicates)
error: warnings are denied by `build.warnings` configuration
```

The search saw only the warning in `calls.rs` at `5fcd8dd7a`, and none at its first parent `a85897536`. Its code is from `92b104f28`
(k1-arena: compare Rec/Proj/ElimNat spines by congruence and spell neutral Val::Var/App), which that merge brought in.
The three in `elf.rs` are in lines that `1f7210f19` (k1-cli: add heather inspect, --proof verification, and automatic zero-axiom
--audit) added, according to `git blame`. Clippy was not run on that commit and its parent.

## GitHub

GitHub's run on the same commit failed too, in `small-kernel` and `result`: https://github.com/MinusGix/heather/actions/runs/52899906064

## Done when

A full run of the suite on master passes, lints included.
