---
title: The native compiler returns Overflow on block and memory examples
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
returned `Overflow` before writing the ELF or contract. The diagnostic
does not identify which operation overflowed. The independent file-channel
pass is absent on this commit.

## Done when

`scripts/test -p heather-k1-cli --test blocks` builds and runs all three
examples and their C callers with the normal kernel limits.
`scripts/test -p heather-k1-cli --test contracts` also builds the memory
program with a contract and a note.
