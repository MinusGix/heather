---
title: Master red 2026-12-29 (library.rs the_rest_of_std_in_the_small_kernel, read_back.rs native_reads_back)
status: open
labels: [testing, sentinel]
area: infrastructure
created: 2026-12-29
updated: 2026-12-29
---

Nightly sentinel on master `48f9dc492bef7ac1e45c6b8c46fb15901ebe7222` (Merge branch 'std-api-wave4' into master).

`== suite: 1475 passed, 2 failed, 11 ignored ==`, lints passed. Last full run where everything passed:
`6c936e66503c` (2026-12-25, 1415 passed).

These look like two causes: the messages differ, and each came in with its own commit.

**Both tests pass at `2bf3321ab`**, a newer commit of master. Only these two tests ran there, not the full suite.

## The record is incomplete

`scripts/sentinel run` was stopped by the 2-hour limit of the background command, during its search for the commits. The suite
had finished. The published record has the counts and the failures, stands at `"phase": "search"`, and **names no commit for
either failure**. The commits below come from running the one test by hand on a commit and on its parent, in the sentinel's checkout.

| Test | Broken by | Its parent |
|---|---|---|
| `the_rest_of_std_in_the_small_kernel` | `e57bca79d` elf: page-separate PF_R headers (0x400000) and code (0x401000), name errno 32 | `16c4f2d19` passes |
| `native_reads_back` | `76b2fbe71` elf: prove validate_elf64_u64 sound and complete against Elf::Raw::parse_elf | `b54799630` passes |

Both broken commits fail with the same names as master does.

## the_rest_of_std_in_the_small_kernel

`scripts/test -p heather-k1-cli --test library the_rest_of_std_in_the_small_kernel`

```
---- the_rest_of_std_in_the_small_kernel stdout ----
std: 16467 declarations, 1048 unfinished of 1081 on the list, 1 new, 0 that don't exist any more

thread '<unnamed>' (31786) panicked at crates/k1-cli/tests/library.rs:106:9:
std: the small kernel doesn't finish these in 5000000 steps:
  std::world::error::Error::says_broken_pipe
Did your change make them more expensive? If it has to be so, or they are new, run `UNFINISHED=write scripts/test -p heather-k1-cli --test library std`. The commit says why.
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
```

`f4d0597d2` (ci: list Error::says_broken_pipe in unfinished/std.txt alongside other Error::says_* Refl tests) is on master since.

## native_reads_back

`scripts/test -p heather-k1-modules --test read_back native_reads_back`

```
---- native_reads_back stdout ----
native: 8743 of 8745 statements read back

thread 'native_reads_back' (1547) panicked at crates/k1-modules/tests/read_back.rs:80:5:
2 statements in native:
native::elf::sound::Elf::Raw::err10_ne_ok reads back as `u64` instead of `BitVec(64)`
    printed: native::elf::sound::Elf::Raw::err10_ne_ok: 10 != Elf::Raw::ERR_OK
native::elf::sound::Elf::Raw::err8_ne_ok reads back as `u64` instead of `BitVec(64)`
    printed: native::elf::sound::Elf::Raw::err8_ne_ok: 8 != Elf::Raw::ERR_OK
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
```

[[three-native-statements-read-back-as-bits]] (closed) was an earlier failure of the same test, in other statements.

## The search follows the test's name, not its message

For `the_rest_of_std_in_the_small_kernel` the search had narrowed to `9d0f18e0bdf3` before it was cut off: it fails there, and
`2a8dfa260c55` before it passes. That is another failure of the same test. From `9d0f18e0bdf3` to `4ffe6b978410`, the commits
that were tried stop at

```
lib/std/text/regex/walk.hthr:386:12: error: unknown name `std::data::list::window::nth_from`
```

and `d9aee5c8bcf7` fails for `std::data::hash::xor_filter::XorFilter::sample_auto_builds`. Neither is in the failure at
`48f9dc492`. So `scripts/sentinel` can name the wrong commit if a test broke, was mended and broke again since the last green run.

## Done when

- A full run of the suite on master passes.
- The search in `scripts/sentinel` compares what failed, or that has an issue of its own.
