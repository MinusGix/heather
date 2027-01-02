---
title: The native compiler returns Overflow on block, memory and ELF examples
status: open
labels: [k1,native,testing]
area: heather-in-heather
milestone: [nc-programs]
created: 2027-01-01
updated: 2027-01-01
---

On a clean checkout of `master` at `1ab363b1e600165c73351bb27f336e1a42542938`,
the full `scripts/test` run reported two failures out of three in
[`blocks.rs`](../crates/k1-cli/tests/blocks.rs). Both builds stopped with
`the kernel can't run the compiler on it (Overflow)` before reaching the
C caller.

| Test | First export refused |
|---|---|
| `a_block_lies_in_the_room_that_c_gives` | `square_through_block` |
| `small_items_lie_packed_as_in_c` | `through_8` |

The third test, `a_run_of_bytes_in_a_room_of_words`, passed.
The same checkout also failed one of the four tests in
[`contracts.rs`](../crates/k1-cli/tests/contracts.rs). In
`with_memory_program_contract_and_note`, compiling `main` in `mem.hthr`
returned `Overflow` before writing the ELF or contract.

The single test in [`cross_arch.rs`](../crates/k1-cli/tests/cross_arch.rs)
failed at the export of `Elf::Raw::validate_elf64_deep_u64` in
`lib/native/elf/parse.hthr`, with the same compiler message. One of three
tests in [elf_corpus.rs](../crates/k1-cli/tests/elf_corpus.rs) failed
there too, `proved_native_elf64_validator_hillclimbs_corpus_and_live_toolchains`.
The diagnostic does not identify which operation overflowed. The independent
file-channel pass is absent on this commit.

In [executables.rs](../crates/k1-cli/tests/executables.rs), 11 tests passed
and six failed on the same checkout. Five builds reported `Overflow` at
`main`. One reached the proof check and hit a size limit. Record that
case separately when looking for the cause.

| Test | Source | Last diagnostic |
|---|---|---|
| `a_program_gets_its_arguments` | `all.hthr` | Compiler overflow |
| `a_program_takes_its_arguments_apart` | `copies.hthr` | Compiler overflow |
| `segment_stack_runs_under_small_ulimit_s_with_args_and_disk` | `app.hthr` | Compiler overflow |
| `static_pie_executables_cover_all_bss_shapes_and_segment_stack` | `app.hthr` | Compiler overflow |
| `the_output_of_a_program_waits_in_a_page` | `marks.hthr` | Compiler overflow |
| `a_program_runs_with_empty_argv_argc_zero` | `count_args.hthr` | Kernel size limit building `count_proof.hthr` |

Two of three tests in [executables_with_files.rs](../crates/k1-cli/tests/executables_with_files.rs)
also failed. Building `hgrep.hthr` reported a call from `main` to a function
without machine code, followed by the same `Overflow`. Building `cat.hthr`
failed directly at `main`. The third program, `a_program_shows_files_by_their_names`,
compiled and ran.

In [executables_with_memory.rs](../crates/k1-cli/tests/executables_with_memory.rs),
two tests passed and nine failed with the same `Overflow`. Six programs
failed at `main` in `last_first.hthr`, `bytes.hthr`, `squares.hthr`,
`again.hthr`, `grow.hthr` and `small.hthr`. Two tests build `grow.hthr`
with different options, segment stack and static PIE. The remaining two
failures in `keeps.hthr` and `runs.hthr` identified a function called by
`main` without machine code.

In [executables_with_resources.rs](../crates/k1-cli/tests/executables_with_resources.rs),
four of six tests reported `Overflow`. Two built `copy_two.hthr`, one
with a note and contract. The others built `paste.hthr` and
`cat_rev_roomvec.hthr`. These are the earlier `OpenFd` examples on master.
The deferred cat and the resource diagnostics tests passed.

In [extern_c.rs](../crates/k1-cli/tests/extern_c.rs), the build of
`calc` in `ext_math.hthr` reported `Overflow`. This failed
`extern_c_links_and_runs_pure_and_readonly_abi_types`. The other seven
tests passed.

In [front_door.rs](../crates/k1-cli/tests/front_door.rs),
`documented_commands_work` reported the same overflow on a callee of
`sum` for [the getting started command](../book/src/getting-started.md)
`heather run main::sum 10,20,12`. Of the 15 tests in this binary, another
one hit the kernel step limit on two [search table proofs](let-table-kernel-steps.md).
The other 13 passed.

## Wave B integration check

The three new file programs built on `wave-b-pattern-b-files` at
`b1846f74ce5b0ee7582f7966daf2214cdfe0cfe2`. Combining that revision
with the master commit above in an isolated checkout gave tree
`0f2bf04f28e5e1fc09b992601be0c35c3898c6d4`. All three builds on that
tree failed at `main` with the same `Overflow` diagnostic. These programs
are absent from master, so the three results are separate from its test
count.

I built the debug CLI on both trees and used the same flags with separate
caches. On Wave B the profiles reach `compile the program` and `check the
proof`. All three executables, contracts and proof files match the release
build byte for byte. On the combined tree the last compiler question is
`compile a routine` in all three profiles. Each has already checked linear
resources and lowered file channels. Both `reverse_files` and `paste_files`
also reached the end of memory planning. The error does not identify the
kernel operation that overflowed.

From either tree, run this in Bash. Run it again with `name=reverse_files`
and `name=paste_files`, setting `flags=()` for both.

```bash
CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked -p heather-k1-cli --bin heather
export HEATHER_LIB_DIR="$PWD/lib"
name=file_copy
flags=(--pie --stack segment)
work=$(mktemp -d target/files.XXXXXXXX)
cp "examples/world/$name.hthr" "$work"
(
    cd "$work" || exit
    MEMORY_GIB=7 CPU_SECONDS=4700 ../../scripts/capped ../debug/heather build \
        "$name.hthr" --timings --profile "$name.json" --proof "${name}_proof.hthr" \
        --contract "$name.contract" --note "${flags[@]}" --root . --cache ../k1-cache
)
```

## Done when

`scripts/test -p heather-k1-cli --test blocks` builds and runs all three
examples and their C callers with the normal kernel limits.
`scripts/test -p heather-k1-cli --test contracts` also builds the memory
program with a contract and a note. The `cross_arch` test runs the
validator on the AArch64 and RISC-V samples. The `elf_corpus` validator
and the programs in all four executable test files compile with their proofs.
The pure and read-only C examples link and run, and the getting started
example prints the sum.
