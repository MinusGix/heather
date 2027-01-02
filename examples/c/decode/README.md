# Check small x86-64 decoding proofs in both kernels

A one-byte `ret` costs surprisingly much to check directly. The
[decoder](../../../lib/x86/Decode/Decoder.hthr) filters the instruction
table first by byte, then by escape, then by encoding. It must read the
right operands, respect the prefix bits, and take every input byte.
`Code::decoded` checks the whole computation by reduction in the
[usual proof](../object/decoded_line.hthr). The arena kernel does this
quickly. Replaying the last line of an optimized record update in the
reference kernel exhausted 320 million steps just for `c3`.

[The return proof](ret.hthr) concludes `AsmLine::Right` for those
actual bytes. This includes a positive length and `Decodes` on every
modeled processor in long mode, for either APX setting. The reference
kernel replayed the selected proof in 0.55 seconds with 16 million
steps available per declaration, including its dependencies. The
arena replay took 56 ms. These are single runs on the investigation
checkout. Neither kernel nor the imported decoder was changed.

## Why it works

* [Bounds](bounds.hthr) joins the byte and escape tests using a single
  interval on the full opcode key. This avoids dividing every candidate
  by 256. It also checks that the start of the line is in the requested
  map. It works even for a proposed line that crosses a map boundary.
* [Lookup](lines.hthr) uses the existing `Select::getD_range` lemma.
  [Combining the filters](lookup.hthr) keeps the full ordered list,
  including duplicate or overlapping forms. [A proposal](table.hthr)
  has to equal that list. Guessing a form that decodes successfully
  would leave earlier forms unchecked.
* [Selection](strict.hthr) uses the decoder's own `firstFit`, both
  vendor-specific alternatives and the reserved-field check. It requires
  proof that checking high registers leaves the state alone and choosing
  the AMD rule takes no extra byte and yields the plain choice.
* [Consumption](accept.hthr) checks the actual prefix parse and remaining
  operand bytes. It uses the existing `Parser::feed` proofs to return to
  `Encodable::decodeBytes` and checks the 15-byte limit.
* [`Return::width`](ret.hthr) proves a 64-bit operand for the near
  return in long mode without a `66` prefix. That restriction matters
  because AMD can honor `66` here. The final proof checks the prefix
  condition on the actual input.

The proof is about decoding. [Execution](../writes/leaf.hthr) still needs
the location, bytes in memory, CPU features, permissions and a proof of
the instruction path.

## Prove a line from its bytes

Import `examples::c::decode::rules`. This [example](demo.hthr) is the
second store in Clang's System V build of the libuv queue initializer.

```hthr
theorem sys8:
    AsmLine::Right(AsmLine::mk(b"\x48\x89\x7f\x08", Asm::store(Size::b64, Asm::after(Gpr::rdi, 8), Gpr::rdi)))
{
    by c_decode
}
```

The [rules](rules.hthr) work from the bytes. They infer the instruction,
then require it to equal the one in the goal. For `89`, bits 3–5
of the ModRM byte give the low bits of the source register, and bits
0–2 those of the base. Bits 6–7 select no displacement, a signed byte
or a signed four-byte displacement. The address uses the data segment.
Stack addresses, SIB bytes, RIP-relative addressing and register
destinations need other rules.

* [Reads](reads.hthr) distinguish loading the ModRM byte from reusing
  the cached value. A [base](base.hthr) proof builds the address,
  including the segment, and returns the unread suffix.
* [Operands](operands.hthr) takes the width from the header and checks the source
  register against the extended-register limit. [The store](store.hthr)
  uses the actual two-opcode `88–89` line. [The last step](finish.hthr)
  proves no unused prefix fields or extra bytes survive and checks
  both vendor alternatives.
* The [initial examples](demo.hthr) cover `ret`, both queue fields on System V
  and Win64, and stores with distinct registers at +16 and −8.
  [Negative tests](../decoder_checks.py) change the width, direction,
  registers, length, REX prefix and displacement. They also exercise
  valid addressing modes outside the rules. Run them together with
  the other [C tactics](../tactic/README.md#check-the-tactics) via `python3 examples/c/tactic_checks.py`.

Two changes mattered for reference replay. Selecting a concrete store
reader by reduction exhausted 32 million steps. Proving the same
selection once for an arbitrary reader keeps its body out of that
calculation. Similarly, a short displacement goes through multiplication
by the tuple scale. Proving `x * 1 = x` lets readers share that work.
The seven proofs together took about 1.15 seconds in the reference
kernel and 80 ms in the arena kernel in one local run (3,475 reachable
slots, 16 million steps available per declaration). These times exclude
elaboration, slicing and execution of the instructions.

## Decode a spill and a direct transfer

[Scalar selection](indexed.hthr) separates finding the reader from running
it. The selection checks the prefix parse with an arbitrary suffix, the
row against the imported table, the vendor alternatives and the unused
fields. The operand proof must consume the exact suffix on any CPU in
long mode.

* [Stack](stack.hthr) covers the 16 unprefixed register forms of PUSH
  and POP. The low three bits select the register. REX and operand-size
  overrides are outside this rule.
* [Relative](relative.hthr) covers E8 and E9. The four bytes specify a
  signed displacement from the next instruction. The proof reuses the
  branch-width rule from RET and the signed reader for memory addresses.
  The separate [site check](../tactic/site.hthr) establishes the target.

[Examples](control_tests.hthr) include a call by −256. Rewriting the
negative immediate with `Immediate::minus` before `by c_decode` avoids
evaluating its unsigned 64-bit representative. The reference kernel
checked all 16 stack instances and five examples in a 3,726-entry
closure at 40 million steps per declaration. The accompanying
[checks](../decoder_checks.py) include the opposite operation, wrong
register, wrong endianness, zero extension and surplus bytes.

## Decode an argument store

[The prefix proof](rex.hthr) reads the header for each allowed
combination of W, R and B. W selects 64 bits instead of 32, R adds
eight to the number of the source register and B adds eight to the
base. The same [rule](rules.hthr) handles the unprefixed form.

| Bytes | Source | Destination |
| --- | --- | --- |
| `89 37` | ESI | [RDI] |
| `44 89 41 04` | R8D | [RCX + 4] |
| `4c 89 49 08` | R9 | [RCX + 8] |
| `48 89 97 88 00 00 00` | RDX | [RDI + 136] |
| `4d 89 88 fc fe ff ff` | R9 | [R8 − 260] |

The last two rows share the [signed four-byte reader](base.hthr) with
immediate operands. The four bytes for −260 also exercise sign extension
to a 64-bit address. [The example](demo.hthr) uses
`Immediate::minus` to establish the magnitude before invoking `c_decode`.
Changing the mode to use a one-byte displacement leaves three spare bytes
and [fails](../decoder_checks.py), even when all three are zero.

The 17 individual instructions and the block proof together replayed
in both kernels at 16 million reference steps per declaration. The
reference kernel checked 3,774 entries in 3.27 seconds on this checkout.
This measures decoding, excluding instruction execution.

## Look up an escaped opcode

The first pass works well for `c3`. For `66 0f 6c c0` the natural key
is `0xf6c`. Even comparing it to every row with a Peano comparison
took more than 80 million reduction steps in the reference kernel.

The [index](index.hthr) proves a change of coordinates. For each map
`m`, [the offsets](maps.hthr) satisfy both of these properties.

* Every offset `x` is less than 256.
* Mapping `x ↦ x + m × 256` over the offsets yields **exactly** the
  list of first opcodes of the imported lines. In this order of
  addition the reference kernel recurses on the small number.

`Index::valid` proves by induction that it is enough to look up the
matching map and compare offsets there. It reads the width of a line
from the original table, so one line may span multiple opcodes.
`Index::routes_eq` joins all nine lists in decoder order. This includes
both escape-zero lists and repeated opcodes within a list. No variant,
condition or reader is copied into the index.

The 1,739 offsets are hints. To refresh them after a decoder change,
read `l.first` for each line of the changed map in order and subtract
the map number times 256. Keep duplicates. The map's `_right` theorem
checks the result by reflexivity and fails on a stale offset or length.
The complete index proof took 0.90 seconds in one reference replay.
It is shared by all uses of `Index::routes_eq` in a proof file.

## Check a function with a vector store

Import `examples::c::decode::sse` for `by c_decode_with` on a single
`AsmLine::RightWith` or `by c_decode_block` on `Code::RightWith`.
This [example](sse_tests.hthr) needs just one proof for four lines.

```hthr
theorem linux: Code::RightWith(features, code) { by c_decode_block }
```

Here is GCC's complete 13-byte System V function. The Windows version
changes the last byte of the first instruction to `c1` and of the third
to `01`, selecting `rcx` for both uses of `rdi`.

| Bytes | What the decoder must establish | CPU hypothesis |
| --- | --- | --- |
| `66 48 0f 6e c7` | [MOVQ](movq.hthr) reads a 64-bit integer into XMM0 after ruling out the MMX and 32-bit alternatives | SSE2 |
| `66 0f 6c c0` | [PUNPCKLQDQ](dup.hthr) uses the low 64-bit lanes of XMM0 and XMM0 | SSE2 |
| `0f 11 07` | [MOVUPS](movups.hthr) uses the unaligned store form at the address in RDI | SSE |
| `c3` | [RET](ret.hthr) uses the 64-bit return address | None |

The [selection proof](variants.hthr) checks the guards of rejected
forms in order. For `0f 11` the register form consumes `07` before
failing. The memory form must therefore take its address from the
cached ModRM byte. Reading a fresh byte there would fail even on this
three-byte instruction. The [tactic](sse.hthr) checks the supplied
feature list and the [tests](../decoder_checks.py) include removing
each feature, changing a lane or register, using the wrong addressing
mode and moving a store.

The reference kernel checked the block and four other examples
together in 2.11 seconds in one run. These 3,623 reachable entries
include the index proof. [The record importer](../record_object.py)
uses this method on covered functions and keeps the existing direct
decoder proof for other instruction forms. Both produce the same
`Code::RightWith` statement. See the [ten-object comparison](../record/README.md#what-the-caller-gets)
for the separate proof that each sequence implements the source update.

## Check a change to a field

Import `examples::c::decode::block`. [Two five-instruction
proofs](change_tests.hthr) use `by c_decode_block` on code from
[the same C function](../record/before.c). The table shows where
the platform changes what the decoder must prove.

| Update | Linux GCC | Clang targeting the Microsoft ABI |
|---|---|---|
| Set the first field to 7 | `c7 07 07 00 00 00` | `c7 01 07 00 00 00` |
| Increment an unsigned long | `48 83 47 08 01` adds 1 at offset 8 to a 64-bit word | `ff 41 04` increments a 32-bit word at offset 4 |
| Store the second argument | `48 89 77 10` at offset 16 | `48 89 51 08` at offset 8 |
| Clear a pointer | `48 c7 47 18 00 00 00 00` at offset 24 | `48 c7 41 10 00 00 00 00` at offset 16 |
| Return | `c3` | `c3` |

GCC increments the counter **first**. Whether that schedule implements
the source requires a [separate proof](../tactic/README.md#move-an-increment-before-a-store).
The decoder reports the instruction order it finds.

For a grouped opcode, bits 3–5 of the next byte select the operation.
[Selection](group.hthr) and the [memory operand](suffix.hthr) consume
that byte just once. [The rules](changes.hthr) cover `C7 /0` (store a
four-byte constant), `FF /0` and `FF /1` (increment and decrement), and
`83 /0` and `83 /5` (add and subtract a signed byte). They accept 32-
and 64-bit destinations with a simple low or high base register and
zero, one or four bytes of displacement. A locked update needs a different proof.

For small constants `by c_decode` suffices. Large unsigned values make
direct reduction expensive in the reference kernel. To check a store
of −1 to a 64-bit field, state its value as `bv(1, 64).neg()`, import
`examples::c::decode::magnitude`, and use the [two lines](change_tests.hthr)
from `C::Decode::Changes::signed`.

```hthr
rw(-Immediate::minus(64, b"\xff\xff\xff\xff", 1));
by c_decode
```

[The proof](magnitude.hthr) reads the sign from the last byte and
checks the magnitude using the complements of the individual bytes.
`Immediate::plus` checks nonnegative literals. Both must agree with
the actual input suffix. In one run, both kernels checked the two
blocks and eleven instruction examples together. Reference replay
took 2.70 seconds for 3,881 declarations at 16 million steps each.
[The rejection tests](../decoder_checks.py) include the wrong operation
in a group, reading a negative byte as positive, and treating a
four-byte −1 as zero-extended when writing a 64-bit field.

## Separate an offset from an immediate

Updating a field through a third pointer argument can put its address
in `r8` on Windows. MinGW GCC emitted `41 83 68 0c 01` for a decrement.
The same update compiled by Clang used `41 ff 48 0c`. Both decodes use
`by c_decode`, with different instruction claims.

| Bytes | Prefix | Operation | Base and displacement | Immediate |
| --- | --- | --- | --- | --- |
| `41 83 68 0c 01` | extended base | subtract, 32 bits | `r8 + 12` | 1 |
| `41 ff 48 0c` | extended base | decrement, 32 bits | `r8 + 12` | none |
| `49 c7 81 88 00 00 00 ff 01 00 00` | extended base, wide operand | store, 64 bits | `r9 + 136` | 511 |

The last example tests two adjacent four-byte values. [The prefix](prefix.hthr)
selects a register bank and a width. The addressing mode fixes the number
of bytes to read before the immediate. [The displacement proof](rules.hthr)
leaves the entire remaining list intact. [The next proof](literal.hthr)
must consume exactly that list. In a run of [all 21 examples](change_tests.hthr)
including both blocks, both kernels checked 3,929 entries. Reference replay
took 7.28 seconds with a limit of 40 million steps per declaration.

## Decode a whole caller

The [two-call tests](../two_calls/decode_tests.hthr) check the following
blocks with `by c_decode_block`. Each displacement occupies four bytes.
The next instruction address is the base for each transfer.

| Form | Save and restore | Stack adjustment | `call` | `jmp` |
| --- | --- | --- | --- | --- |
| System V | `53` and `5b` | none | 9 + 23 = 32 | 18 + 30 = 48 |
| Windows using RBX | `53` and `5b` | −32 and +32 | 13 + 19 = 32 | 26 + 22 = 48 |
| Windows using RSI | `56` and `5e` | −32 and +32 | 13 + 19 = 32 | 26 + 22 = 48 |

[Register mode](register.hthr) of `89` moves the pointer into a saved
register and back into an argument register. [Register mode of
`83`](arith.hthr) consumes a signed immediate. The same byte identifying
RSP would require another byte in memory mode. Separate [call](../tactic/site.hthr)
and [tail jump](../tactic/tail_site.hthr) proofs use the decoded instruction
boundaries, operation and destination. Swapping MOV operands, treating
a memory store as a register move and using a call site as a jump all fail.

The [four-byte encoder](../object/imm32.hthr) keeps the length visible
for symbolic offsets. Its proof reduces long division to the ordinary
quotient and remainder formula for every natural number. Direct reduction
of the old formula exhausted the reference check on all three blocks.
With long division, both kernels checked the 4,085-entry slice at 40
million steps per declaration. Normalizing a large literal this way
can still exceed the reference limit.

## Decode conditional moves

[Two four-instruction blocks](choice_tests.hthr) exercise `by c_decode_block`.
The GCC block compares EDI with ESI, copies ESI to EAX and takes EDI on
unsigned below **or equal**. The Clang block copies RCX to RAX before
comparing RDX with RCX and takes RDX on unsigned **above**. Both end in
RET. These checks establish what the instruction bytes mean. Interpreting
the flags to prove a result is a separate step.

[Compare](compare.hthr) checks register CMP (`39 /r`).
[Conditional](conditional.hthr) reads the operands in the opposite
direction. [CMOV](cmov.hthr) covers all sixteen conditions from `0F 40`
through `0F 4F` with register operands, either no prefix or `41`, `48` or
`49`. The platform must advertise `Feature::cmov`. A conditional move
from memory would need a read even on the path that keeps the old value.
The tactic refuses that form.

The common proof checks that `0F` selects the second map, rules out
both vendor fallbacks and checks the winning guarded row in the imported
decoder. Recomputing the opcode from bits throughout that lookup took
141,784,340 reference steps for the row theorem alone. Proving the
conversion once took 658,411 steps, lookup took 5,146,047 and assembly
of the row proof took 7,211,797. Both kernels replayed the six
[example proofs](choice_tests.hthr) and their 3,585 entries at the
usual 40 million steps per declaration. [The rejection tests](../decoder_checks.py)
include the wrong tie policy, missing feature and register/memory confusion.
