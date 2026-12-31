# When can a copy scan first?

The [bounded string copy in libuv 1.52.1](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/strscpy.c#L25-L38)
assigns one character at a time. Can we find the first zero and then
call `memmove` once? Both implementations handle separate buffers. A
caller might also pass the same allocation twice. **The answer then
depends on which bytes were there before the call and whether the caller
uses the result.**

For example, take the five bytes `A B 0 C D`. Read at offset zero,
write at offset one and give the function a capacity of four.

| Implementation | What it reads | Final allocation | Return |
| --- | --- | --- | --- |
| Original loop | A A A A | A A A A 0 | `UV_E2BIG` |
| Scan first | A B 0 | A A B 0 D | 2 |

Here `0` denotes a zero byte. The first store replaces the B. The
second replaces the zero which would have stopped the scan. Reversing
the direction makes both versions stop after copying B and a zero.
The [original source proof](../../examples/c/strings/cases.hthr)
includes both directions.

## Exact replacement rule

Start with any call for which the original returns successfully in the
[byte memory model](../../examples/c/store/space.hthr). This includes
returning a negative error. The [theorem](../../examples/c/strings/replacement.hthr)
compares **all** cells pointwise, and lets the caller choose whether
to compare the signed return as well. Failure of the test rules out
a successful edit with those observations on that input.

1. At capacity `n = 0` both return zero without touching either pointer.
2. For separate allocations, a destination at or before the source, or
   a destination starting at least `n` bytes later, the edit works.
3. Otherwise let `g` be the distance from source to destination in the
   same allocation. If the first `g` source bytes contain a zero, it works.
4. Otherwise, for every `i < n - 1` the initial source byte at `i`
   must equal the initial byte at `i % g`. The initial byte at `n - 1`
   must also be readable. If the caller observes the return and
   `n - 1 <= SSIZE_MAX`, that byte must be nonzero.

That last exception matters. With `A 0 ?`, lead one and capacity two,
both write `A 0`, but the loop returns the error and the scan returns
one. If instead the second byte is absent, the loop still succeeds
and the scan fails in this model. [Both examples](../../examples/c/strings/witnesses.hthr)
are checked. An absent cell describes a conservative fault on a direct
read. This is a modeling choice about indeterminate bytes. We make no
claim that every such read has the same status in every C dialect.

The [test](../../examples/c/strings/compatible.hthr) only uses the
initial state. The proof of [sufficiency](../../examples/c/strings/sufficient.hthr)
recovers the two accessible ranges from the last successful source
access. It requires no capacity-sized allocation for a short terminated
string. [Necessity](../../examples/c/strings/necessary.hthr) uses the
fact that an earlier zero in the edit would be visible in a nonzero
position of the original buffer. If the zero falls in the last slot,
the memory agrees and only the return can still distinguish the two.

For [stable reads](../../examples/c/strings/stable.hthr) Heather also
proves the converse about definedness. A successful scan can be
replayed as the original loop. The [two-way theorem](../../examples/c/strings/equivalent.hthr)
applies to disjoint ranges and to a read-only source. If the first
zero is at `k`, both versions [succeed exactly when](../../examples/c/strings/extent.hthr)
the destination can hold `min(n, k + 1)` bytes, with no destination
required at zero. The proof supplies an unchanged frame and the copied
prefix followed by zero on every nonempty success.

## What Heather checked

The [reader](../../examples/c/strings/read.hthr) consumes the complete
expanded function, the declarations of `size_t` and `ssize_t` and
the start of the enum through `UV_E2BIG`. The [driver](../../examples/c/strings_input.py)
keeps the conditional return and rewrites the loop in a scratch expansion.
It checks the `memmove` prototype, adding an ordinary declaration on
Linux when the expansion lacks one. In the edit, a hit at `i` moves
`i + 1` bytes. A full nonempty scan moves `n` bytes, then clears the
last one. Zero capacity bypasses the call.

The parsed [assignment](../../examples/c/store/effect.hthr) returns the
byte just written. [Statements](../../examples/c/store/returning.hthr)
can exit directly from a loop. Both the [original](../../examples/c/strings/domain.hthr)
and [edit](../../examples/c/strings/scan_domain.hthr) terminate with
a value and cells or a modeled fault. The edit uses the [library
contract](../../examples/c/store/memmove.hthr) for a snapshot copy.
The ordinary loop can read one of its own writes. The
[origin proof](../../examples/c/strings/origin.hthr) gives the exact
initial byte responsible for each read. This is why division by the
lead appears in the rule even though the function contains no division.

For the original, the reason for stopping and all cells agree across
the four builds. [The return values](../../examples/c/strings/agreement.hthr)
agree precisely when the two constants agree or the result is a
representable count. The constants are −7 on Linux and −4093 on
Windows, selected on truncation or a count above `SSIZE_MAX`.

| GNU11 x86-64 build | Data model | Original bytes checked | Decoded instructions |
| --- | --- | ---: | ---: |
| Linux GCC 14.2 | LP64 | 76 | 22 |
| Linux Clang 22.1.8 | LP64 | 66 | 20 |
| MinGW GCC 14-posix | LLP64 | 96 | 41 |
| MinGW Clang 22.1.8 | LLP64 | 69 | 20 |

The [object proof](../../examples/c/strings/member.hthr) checks the
ELF symbol or a bounded COFF interval, including any padding in the
interval. The [machine proof](../../examples/c/strings/refine.hthr)
follows the actual load, store, branch, truncation and return paths.
It starts with the ABI arguments, a faithful address map, memory and
rights for the accessed prefix and a valid return. It gives the full
64-bit RAX, the represented C cells, preserved registers and equality
of every machine byte outside the written range. The Clang paths need
conditional moves. The [linked theorem](../../examples/c/strings/machine.hthr)
starts at a measured near call, checks its target under a common load
bias and accounts for the eight-byte return slot through resumption.
It requires the stated processor, isolation and progress hypotheses.

## What we ran

[Reproduction commands](../../examples/c/README.md#check-an-overlapping-string-copy)
use the two existing libuv build inventories. The driver checks source,
expansion, object and archive membership, recompiles the expansion and
checks equality of the original text section. Each platform has two
caller compilers, two providers and two implementations. Windows runs
under Wine. GCC emits three direct calls in the [client](../../examples/c/strings/client.c),
Clang one. The generated certificate includes all sixteen original
call sites across eight links.

Each executable sees the same 75,286 calls. These include all zero
patterns and all pairs of capacity-sized subranges of an eight-byte
array, periodic data, 256 calls into fresh storage, 72 at `SIZE_MAX`
and a zero-length null call. [The oracle](../../examples/c/strings_cases.py)
checks the input rule against the two expected outputs separately from
comparing them with the programs. Of the 8,943 cases with a forward
overlap, 5,937 preserve both observations. In each paired comparison
544 change only the return, 459 only the memory and 2,003 both.
Discarding the return leaves 2,462 distinctions. In all, 1,204,576
calls give 602,288 comparisons and 24,048 differences.

The generated proof checked 22,390 declarations and replayed 30,170
arena entries with zero axioms. Both kernels also replayed the
1,042-entry dependency closure of the general rule, termination
proofs, comparison, postcondition and two overlap witnesses. A separate
1,156-entry closure includes the two-way and exact size proofs. On each
platform the controls rejected fourteen input changes and four
alterations to linked code or its addresses.

There is a sharp difference between replay of the general theorem
and replay of the reader on concrete inputs. A 1,099-entry closure
including all eight original and edited parses completed in the arena.
The small kernel at 100 million fuel per declaration left the eight
parse proofs unfinished and four dependents unchecked. Raising fuel
to 1.8 billion exhausted a 1,800 CPU-second process budget. Even the
isolated header, lexing and bound-reading computations for Linux Clang
exceeded 1.2 billion apiece. We counted none of these as successful
small-kernel replays.

The build inventory, preprocessing, choice of byte intervals, image
map, compiler identity and measurements are external. The programs
operate on ordinary byte arrays with stable live blocks. They exclude
races, volatile accesses and callbacks. The edit has source proofs
and executable tests. The machine refinement above concerns the
original objects. The bounds of the test array place no bound on the
checked source rule.

For a real caller that satisfies the condition, see
[the error-name API](c-libuv-errname.md).
