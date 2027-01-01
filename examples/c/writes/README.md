# Prove a block of field assignments

[Start with the complete Heather example](client.hthr). The source bytes are

```c
(p)->status=(BUSY);
p->active.count++;
p->notify=done;
p->data=0;
```

The caller describes the fields and inputs, supplies a 24-byte writable
region `g` and tells us that the counter currently contains `n`. The
postcondition lists the four ordered writes, with the count now `n + 1`,
the actual callback pointer and a null data pointer. Its proof is

```hthr
by c_init(by c_writes(g), ⟨by c_reload(old), Triv⟩)
```

Read this inside out.

1. `c_reload(old)` proves the value at byte 4 after writing the tag at
   byte 0. Each read needs evidence in the heap at **that point**.
   `Triv` terminates the list of reads. A plain assignment needs none.
2. `c_writes(g)` checks all four destinations against the same region.
   `c_span` recovers the exact minimum extent of a writable prefix for
   a nonempty list on one base. For two bases use `c_both(g, h)`.
   For several, `c_grants` takes a [list of regions](sequence.hthr).
   Regions can overlap. The rules infer no independence from their names.
3. `c_init` consumes the complete input, resolves field paths and checks
   the effect of each step. Even an empty proposal needs successful
   parsing. Unknown fields, duplicate matches and incompatible signatures
   fail. For a function with a larger grammar, [parse once](syntax.hthr),
   [resolve the statements](resolve.hthr) and use `c_trace` on the
   resulting actions. This keeps parsing out of subsequent proof edits.

## Reuse a parse when editing a proof

[The reset example](../tactic/handler_tests.hthr) reads a whole function
including both parameters and both braces.

```c
void reset(Data*p,int s){ p->size=0; }
```

First give `c_scan(pieces, leading)` the leading whitespace and a
list of pairs, each a token and the whitespace after it. The proof
target names **both** the input bytes and the list of tokens.
[The scanner proof](../source/scan.hthr) reconstructs the bytes, checks
the token boundaries against the following bytes and proves the result
of the usual `ByteText::stream.whole`. The pieces can come from an
untrusted helper. Splitting `->`, hiding a semicolon in a gap or
joining `- -` into `--` fails. See [four examples](../source/scan_tests.hthr)
including the character constant `'\0'`. For line markers, use the
ordinary reader. The shortcut requires plain whitespace.

Name the resulting theorem `tokens`. Now prove the write plan with

```hthr
by c_clear_handler(b"p", b"s", b"size", tokens)
```

[The grammar proof](signature.hthr) checks the complete callback
against `Handler::read` for the supplied function and record names.
The proof covers one unparenthesized `p->field = 0;` statement in a
`void` callback with parameters `T *p, int s`. It checks the name
restrictions and resolves the unique member in the supplied layout,
including width, alignment and extent. Here that yields a four-byte
unsigned zero at offset eight. In [libuv's example](../threadpool/application.hthr)
the same spelling of zero gives a null pointer at offset zero.
The heap and machine proofs still have to establish that the store
can run and that it has the claimed effect.

For the 65-byte `delivered` definition, direct reduction left the
final proposition unfinished in the reference kernel at 200 million
fuel. Splitting the same claim into a token proof and a grammar proof
checked all 505 entries with 40 million fuel in the reference kernel
(2.69 s) and in 50 ms in the arena kernel. These are single replay
measurements. The [end-to-end check](../threadpool/README.md#check-the-two-symbols-in-every-returning-executable)
also includes the linked code and the application result.

## How much follows from that proof?

| Result | Read the proof | What still needs checking |
| --- | --- | --- |
| Source execution | [Execution](execute.hthr) and [trace](actions.hthr) | Supply a valid interface and values for the parameters. |
| Exact typed heap | [Ordered assignments](block.hthr) | Prove any claimed preservation. A scalar can tear a pointer and a later assignment can overwrite the same field. |
| Bytes in a machine layout | [Trace projection](traced.hthr) and [write projection](lower.hthr) | Provide an initial representation. A compiler that delays, combines or reorders stores needs a separate argument about the instructions. |
| Actual displacements | [Projection example](projection.hthr) | `by c_lower` folds nested offsets. It requires the same order, widths, locations and encoded values. |
| Protected stack and heap together | [Frame proof](stack.hthr) and [request example](../submit/framed.hthr) | A stack slot used as scratch must lie outside live C storage and miss the saved frame. Prove the permissions and the actual instruction path separately. |

The reader accepts named pointer and scalar inputs, unsuffixed zero for
pointers and unsigned fields, and discarded postfix increments or
decrements on 32- and 64-bit unsigned fields. A destination starts at a
named pointer and follows one `->` and zero or more `.` selectors. It
requires a declared path, natural field offset alignment and space in
the declared record. The caller checks the actual type declarations,
the base alignment and object lifetimes, which union member is in use,
and the identity of each pointer input. This is sequential reasoning
with no hidden calls, volatile accesses, atomics or racing writes.

Run `python3 examples/c/tactic_checks.py` after setting up
[the C checks](../README.md). Try replacing the callback with a pointer
of another type, or write one byte of the count before reusing the
initial value. The regression suite requires both proofs to fail.
