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

[The bulk operation](../../examples/c/store/bulk.hthr) reads the incoming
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

## Which loop actually runs?

The scalar proof alone would miss a successful input as simple as
`::1:2:3:4`. Clang copies all eight bytes at once. To cover that
case we moved the entry point back to the check for a full array,
just after establishing that the saved position is non-null. The
[GCC proof](../../examples/c/move/gcc.hthr) and
[Clang proof](../../examples/c/move/clang.hthr) start with registers
and stack slots describing the parser state. Neither requires the
caller to choose a loop or supply its sentinel.

| Build | Start in `.text` | Next PC after the shift | Intervals | Instructions | Bytes checked |
| --- | ---: | ---: | ---: | ---: | ---: |
| Linux GCC | `0x25f` | `0x2b7` | 2 | 23 | 88 |
| Linux Clang | `0xd5d` | `0x1003` | 11 | 69 | 264 |
| Windows GCC | `0x24c` | `0x297` | 2 | 22 | 75 |
| Windows Clang | `0xcd2` | `0xf49` | 11 | 69 | 262 |

These are static counts across the alternatives. The proof establishes
the following choices for a positive gap and an even suffix. The call
counts classify the input generator for **one** link. They are predictions
from the input, without instruction tracing.

| Condition | Example | GCC | Clang | Layouts | Calls |
| --- | --- | --- | --- | ---: | ---: |
| `n = 0` | `1::` | Bypass | Bypass | 8 | 14,296 |
| `n > 0` and either `n < 8` or `g < n` | `::1:2:3:4:5:6:7` | Bytes | Pairs | 27 | 69,414 |
| `n = g = 8` | `::1:2:3:4` | Bytes | One word | 1 | 2,042 |

Clang first tests the size and then compares addresses. If it has at
least eight bytes to copy and the ranges are disjoint, `8 <= n <= g`
and `g + n <= 16`. This forces `n = g = 8`. Thus the test against 32
cannot take the vector path, and there is no remainder. The
[word proof](../../examples/c/move/word_effect.hthr) accounts for the
little-endian load, store and clear. Its [agreement with byte stores](../../examples/c/move/blocks.hthr)
is pointwise, including all bytes outside the two ranges. The scalar
path's odd-byte prologue is unreachable for an even suffix.

The [GCC entry](../../examples/c/move/gcc_math.hthr) needs the saved
pointer, the current cursor and the right to read their stack slots.
The [Clang entry](../../examples/c/move/clang_layout.hthr) also uses
the even count and the absence of address wrap for its comparisons.
Both require the given end of the array relative to the stack pointer,
the indicated low canonical branch destinations, a sound machine
configuration and readable code. The
[combined result](../../examples/c/move/capture.hthr) gives termination,
the exit PC, unchanged stack pointer, the complete memory effect and
the three comparisons with the parsed edits.

## Did the linker change those instructions?

The [block check](../../examples/c/object/region.hthr) uses one
placement for the entire region. Each jump must land at the offset of
the [corresponding block](../../examples/c/move/segments.hthr) in
the original file. Instructions are checked by the x86 decoder. For
some frequent reductions we give [the proposed instruction](../../examples/c/object/decoded_line.hthr)
alongside the bytes and a checked equality, so further proofs need
not evaluate the decoder again.

GCC's region is contiguous. Clang's jumps skip parts of the IPv4
parser, including a call. Here are the link-time addresses of the
first instruction in each region. Each client was linked separately.

| Provider | GCC client | Clang client | Changed byte positions in each region, relative to `.text` in the object |
| --- | ---: | ---: | --- |
| Linux GCC | `0x157f` | `0x161f` | None |
| Linux Clang | `0x20bd` | `0x211d` | `0xe55–56`, `0xe5a–5d`, `0xe81–82` |
| Windows GCC | `0x1400016ac` | `0x1400018ac` | None |
| Windows Clang | `0x140002122` | `0x140002322` | `0xdb7–b8`, `0xdbc–bd`, `0xde3–e4` |

The [link proof](../../examples/c/object/linked.hthr) compares **every**
byte from the guard up to the exit. A difference must lie inside a
four-byte relocation in the original file. Since every interval used
for execution is clear of patches, [a difference in one of them is
impossible](../../examples/c/object/patches.hthr). This says nothing
about the values computed by the relocations in the skipped code.
GNU `objdump` supplies the executable symbol and section map to the
[extractor](../../examples/c/move_links.py). The result applies whenever
the measured interval is loaded at the entry PC, including at a new
base address.

Reaching the guard from function entry, copying the array to the
caller and executing the compiled replacements remain separate questions.
These intervals add **zero** whole-function proofs to the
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

Each target replayed 25,631 entries with zero axioms, unfinished
entries or dependent entries in the arena. The controls change eight
C inputs, 16 object bytes or symbol claims, and four linked intervals
per platform. These include a relocation starting one byte before the
guard, a long jump past other code and the zero stored by the word
path. When changing the linked bytes the test even updates the list of
differences. The new position must still fail the relocation check.
The [instructions](../../examples/c/README.md#replay-one-named-theorem)
also let you replay only the source rules. Both kernels checked the
559-entry closure for `compare`, `changed`, the two index bounds and
the two pointer representation results.
