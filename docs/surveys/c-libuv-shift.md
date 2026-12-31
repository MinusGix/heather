# Moving overlapping bytes inside libuv

The [IPv6 reader in libuv 1.52.1](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/inet.c#L211-L297)
has a loop that expands `::`. It moves the trailing address bytes to
the end of a 16-byte array, then the function copies the array to the
caller. The loop works. We tried replacing just that loop in four
scratch builds and keeping the rest of the translation unit and the
public caller. **Clearing as many bytes as we moved can silently change
the address.** All three edits below return success on the same inputs.

For example, `::1:2:3:4:5:6:7` has fourteen bytes to move and only
two bytes of space to fill. Clearing fourteen erases the first twelve
bytes we just moved. The caller gets `::7`. Both `::` and `::1`
miss this difference. The [checked witness](../../examples/c/move/witness.hthr)
uses seven copies of `101` in hexadecimal so that all fourteen bytes
are one.

## Which changes preserve the result?

Let `p` be the position saved at `::`, `n` the number of bytes written
since then, and `g` the remaining space. Write `a` for the number of
bytes before `p`. On the successful branch `a + n + g = 16` and `g > 0`.
At each iteration from the last byte to the first, the loop loads
`p[i]`, stores that byte at `p[g+i]`, then writes zero at `p[i]`.
The pointer in the function is called `colonp`.

The edits use `memmove(endp - n, colonp, (size_t)n)` if `n != 0`.
They then use `memset` starting at `colonp`. Here are **necessary and
sufficient** conditions on the incoming bytes. Half-open intervals
with the upper endpoint below the lower one are empty.

| How many bytes to clear | When the entire memory agrees with the loop |
| --- | --- |
| `min(n, g)` | Always, even with a dirty unused tail |
| `g` | Every byte in `[n, g)` is already zero. This follows from initialization if the intervening parser leaves that tail untouched. |
| `n` | Every byte in `[0, n - g)` is already zero. Overlap alone does not imply a difference. |

The [general result](../../examples/c/move/edits.hthr) applies to arbitrary
lengths, positive gaps and initialized source bytes in a writable array.
The [accesses](../../examples/c/move/loop.hthr) go through the ordinary
C store model. The [index proof](../../examples/c/move/index.hthr)
relates `-i` at the end and `n-i` at the source to the decreasing
index and bounds signed arithmetic. The
[frame](../../examples/c/move/result.hthr) fixes every other cell,
including those in other allocations. Equality refers to the contents
of memory and the final cursor, with ordinary nonvolatile memory,
a conforming library and no concurrent observer of intermediate stores.

[The bulk operation](../../examples/c/move/bulk.hthr) reads the incoming
state as if through a temporary. This also preserves a complete set of
[pointer fragments](../../examples/c/move/pointers.hthr) and commutes
with projection to bytes, independently of how a pointer is encoded.
The library contract for `memcpy` permits the two ranges exactly when
`n <= g`. Even when all of the bytes happen to be zero, `memcpy` on
overlapping nonempty ranges does not meet the contract. The guard
avoids passing the one-past destination to a zero-length call.

## What was read and what was proved?

[The driver](../../examples/c/move.py) replays each recorded preprocessor
command, checks the source and object hashes, compares the archive member
and recompiles the whole expansion. The original `.text` must agree.
Compiler assertions check the byte range, IPv6 array size, signed count
width and widths of the size and pointer difference types.

The [Heather reader](../../examples/c/move/source.hthr) takes three byte
intervals of each expansion. It checks the local declaration, zero
initialization, cursor and end setup, then the count, error guard, exact
loop or calls and final cursor assignment. It uses the same names across
intervals. It requires the actual escaped character in the initializer.
[The comparison](../../examples/c/move/compare.hthr) includes a successful
source run of **each** edit. The counterexample therefore cannot arise
merely from a missing permission or an unspecified return. The theorem
begins with a live array, a non-null saved position, an initialized
suffix and unchanged unused tail. Selection of the three intervals,
the surrounding declarations and the parser establishing that state
remain external obligations.

Here are the four original scalar loops. Offsets are in `.text` in
the **archive member**, including the final conditional branch and
excluding the instruction at the end offset.

| Target | Compiler | `inet_pton6` starts | Loop interval | Bytes per turn | Text relocations inspected |
| --- | --- | ---: | ---: | ---: | ---: |
| Linux ELF | GCC 14 | `0x110` | `[0x2a0, 0x2b7)` | 1 | 23 |
| Linux ELF | Clang 22 | `0xba0` | `[0xfe0, 0x1003)` | 2 | 61 |
| Windows COFF | MinGW GCC 14 | `0x120` | `[0x280, 0x297)` | 1 | 21 |
| Windows COFF | Clang 22 targeting MinGW | `0xb00` | `[0xf20, 0xf49)` | 2 | 66 |

[The interval check](../../examples/c/object/inside.hthr) reads a
complete relocatable file, checks the text and symbol tables, finds
the file-local function, rules out patches in the loop bytes and
checks the bytes at the resulting file offset. ELF supplies the size.
For COFF the check insists that the proposed interval ends by the
next primary symbol in the section or its end. This is an upper
bound. The name and bound do not show that execution reaches the loop.

[The decoder](../../examples/c/move/code.hthr) and
[execution proof](../../examples/c/move/repeat.hthr) start at the first
scalar load with the code loaded, the specified register and sentinel
values, a positive number of whole turns and accessible memory. GCC
uses two pointers. Clang uses an index, two loads and four stores. Its
second load sees the first two stores. The proof discharges the branch
condition each time, establishes termination, fixes the exit PC, and
describes the whole resulting machine memory. A machine sentinel one
byte before the array does not require forming such a pointer in C.

[The combined theorem](../../examples/c/move/file.hthr)
connects those executions to the **parsed** original and all three
edits. For every injective placement of live cells meeting the entry
conditions, the machine memory
[represents](../../examples/c/move/refine.hthr) the original result
and the two correct edits. It represents the third exactly under
the zero-prefix condition above. This also proves the reverse
implication when the two results differ, by reading the differing
live byte. It requires no theorem of compiler correctness.

This claim is conditional on reaching that scalar loop head. It leaves
open the entry path, zero-count bypass, Clang's other paths, the final
copy to the caller, and the code generated for the replacements.
These four intervals add **zero** whole-function proofs to the
[libuv inventory](c-libuv-coverage.csv).

## What happened through the public API?

[Run both targets](../../examples/c/README.md#replace-an-overlapping-byte-shift)
to produce the tables and proofs again. Each target combines two client
compilers, two providers and four versions in 16 executables. Each
[client](../../examples/c/move/client.c) calls `uv_inet_pton` and checks
the return and eight canary bytes on each side of the destination.
The [driver](../../examples/c/move_clients.py) compares every output
byte with the known bytes used to make the address text.

The 36 placements of `::` cover all nonnegative even `a` and `n` with
`a + n < 16`. For each placement the input generator uses zero bytes,
the sequence starting with one, and each nonzero value in each
occupied byte with the other bytes zero. Some cases coincide. The
counts are calls, not distinct strings. This is a sample of the data
values. It omits invalid text and dotted IPv4 tails.

| Across both targets | Executables | Calls | Changed addresses |
| --- | ---: | ---: | ---: |
| Original loop | 8 | 686,016 | 0 |
| Clear the gap | 8 | 686,016 | 0 |
| Clear the count | 8 | 686,016 | 138,816 |
| Clear the smaller length | 8 | 686,016 | 0 |

Each of the eight links with the bad edit changed 17,352 of 85,752
answers in exactly 12 of the 36 layouts. Every changed and unchanged
byte matched the prediction. The test runs Windows binaries under
Wine with MinGW headers and runtime, without a native Microsoft C
compiler. Neither a matching output nor having the same number of
changes tells us which instructions ran in an individual call.

Each target replayed 24,605 entries with zero axioms, unfinished
entries or dependent entries in the arena. Eight changes to the C
intervals and five changes per provider to the register, immediate,
branch, relocation or claimed symbol start must all fail at the
corresponding check. The [instructions](../../examples/c/README.md#replay-one-named-theorem)
also let you replay only the source rules. Both kernels checked the
559-entry closure for `compare`, `changed`, the two index bounds and
the two pointer representation results.
