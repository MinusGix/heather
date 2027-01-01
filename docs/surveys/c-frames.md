# What can Heather prove about an unfamiliar object?

The [checker](../../examples/c/frame.py) accepts directories or individual
x86-64 ELF and COFF objects. It needs no list of known functions and
does not run them. It starts with every global text definition reported
by `nm` as `T`. It tries to prove termination, return to the caller,
preservation of registers and a bound on the data it can touch. For a
single store it also proves the value and the preservation of the other
bytes. The function's **return value is unconstrained**.

## Which functions passed?

| Source and target | Compiler | Global names in objects | Only the return word | Also one read | Also one write | No verdict |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| zlib 1.3.2 Linux | GCC 14.2 | 108 | 4 | 0 | 0 | 104 |
| zlib 1.3.2 Linux | Clang 22.1.8 | 108 | 4 | 0 | 0 | 104 |
| libuv 1.52.1 Linux | GCC 14.2 | 469 | 13 | 25 | 5 | 426 |
| libuv 1.52.1 Linux | Clang 22.1.8 | 469 | 13 | 25 | 5 | 426 |
| libuv 1.52.1 Windows | MinGW-w64 GCC 14 | 483 | 15 | 24 | 5 | 439 |
| libuv 1.52.1 Windows | Clang 22.1.8, GNU target | 483 | 15 | 24 | 5 | 439 |
| **Total** | | **2,120** | **64** | **98** | **20** | **1,938** |

[Every candidate and refusal](c-frames.csv) is counted once per input
object and build. The left columns refer to GCC and the right to Clang.
There were 91 names when counted once per library and system with a
proof on both sides. The two compilers used identical bytes in 75,
agreed on the frame in 82 and needed different reads in nine.
Six differences were on Linux, including `uv_fs_get_system_error`.
The other three were `uv_has_ref`, `uv_is_readable` and
`uv_is_writable` on Windows.

All 174 translation units are from static CMake
targets. The Linux builds use `-O2 -DNDEBUG`. The Windows builds use
`-O3 -DNDEBUG` and the [compatibility flag](c-source-survey.md#what-worked-on-unchanged-sources)
for libuv's Windows headers. No symbols were filtered by the source
reader. A name in an object need not be exported by the eventual library.

The 182 proofs answer a different question from the [source to object
survey](c-zlib-functions.md). They overlap those results. One cannot add
the totals. `compressBound`, `compressBound_z`, `gz_intmax` and
`zlibCompileFlags` pass here in both zlib builds. These builds are
independent of the twelve used for that survey.

## What does the contract buy a caller?

* `uv_timer_set_repeat` stores the second argument as eight bytes at
  offset 136 in the object addressed by the first. GCC and Clang on
  both systems do that. On Linux the arguments arrive in RDI and RSI.
  On Windows they arrive in RCX and RDX. The store requires borrowing
  those eight bytes disjoint from the return address.
* `uv_stop` writes the four-byte integer 1 at offset 48. The three
  `set_data` functions write the second word at offset zero. These
  cover all 20 store cases. The caller must still establish that a
  live, mutable object of the intended C type grants those bytes.
* `uv_is_active` on Linux needs one byte at offset 88 with GCC and
  four with Clang. Both are inside the same four-byte field.
  `uv_fs_get_result` reads eight bytes at offset 88 on Linux and
  136 on Windows. A single permission copied from the other build
  could be insufficient or cover the wrong field.
* `uv__io_active` shows why a difference in assembly is only a lead.
  GCC ANDs an argument with a four-byte field at offset 40. Clang
  uses TEST with memory as the second operand. The proofs agree on
  the access. The rule for TEST and CMP came from this discrepancy.

A frame check cannot tell whether `uv_is_active` tests the correct bit,
or whether a search stops at the first match. In fact two test functions
that return **different constants** pass with exactly the same contract.
[Checking the source of five libuv functions](c-libuv-flags.md)
settles which bits they test and proves the result in each build.
See also [the byte search](c-source-survey.md#did-the-compiler-preserve-the-edit)
and [the zlib caller](c-zlib-migration.md).

## Why trust the reports?

The rows, disassembly and suggested contract are proposals. The
[generator](../../examples/c/footprint.py) asks Heather to prove each
of the following claims.

1. [The file](../../examples/c/object/leaf.hthr) has this external
   symbol in `.text` with the listed bytes. The proof checks the
   symbol and string tables, position and relocation constraints.
   Large COFF files [check the tables in stages](../../examples/c/object/directory.hthr).
   ELF has to agree on the function size. COFF proves the bytes
   from entry through RET. Padding has no role.
2. The instruction list decodes from the bytes. Each instruction must
   be valid for all the processors in the model with the stated
   features. The eight conditional-move cases require CMOV.
3. The symbolic run of [the actual instructions](../../examples/c/frame/contract.hthr)
   on an arbitrary entry state must satisfy the contract. RET returns
   to the eight-byte word at RSP and advances RSP by eight. RBX, RBP,
   R12–R15, the other state tracked by `HasReturned` and all vector
   registers are preserved. Windows also preserves RDI and RSI. DF
   starts and ends clear. The model requires a low return address.
4. With the stated permissions the data accesses suffice. A read-only
   function leaves memory unchanged. A [setter](../../examples/c/frame/writes.hthr)
   gets write access to one field. It gives a word equal to the input
   or literal when read back, and preserves every other byte.
5. [The machine theorem](../../examples/c/frame/machine.hthr) applies
   under the existing `Stands` and `Undisturbed` assumptions, including
   the supplied code at the entry address and sound permissions.
   This leaves loading, binding and the environment explicit.

The rest of the ABI, layout of the actual arguments, validity of
source expressions, runtime resolution, asynchronous events, unwind
metadata and equivalence with a C return statement need separate checks.
Nothing here automatically discharges a Heather import.

## What happens when something fails?

The producer currently proposes straight-line paths of up to 32
instructions with no calls or stack locals. It allows at most one
fixed-offset operand relative to the first argument. A store has
to be the first instruction and supply either an immediate or a
full second register. Most candidates stop at control flow, stack
operations or a relocation. `no verdict` records the first obstacle.

The driver batches promising entries by file, certifies each batch
and replays it with the arena kernel. If a proposed proof fails, the
driver splits the batch, even down to individual symbols, and retains
only the entries in successful replays. An isolated failure is
`unproved` and the command exits unsuccessfully. An incomplete batch
stays `unchecked`. None of these statuses means incorrect code.

[Controls](../../examples/c/frame_checks.py) ask the checker to accept
a permitted load and store, then reject a clobbered RBX, a short grant,
a wrong field, a store with read-only permissions, a wrong stored value
and a set direction flag. The failed proof must point at the actual
claim about the return. No control executes those bytes.

### Reuse a proof for two instructions

For `movq $constant, displacement(first argument)` followed by `ret`,
[`Immediate::leads`](../../examples/c/frame/immediate.hthr) checks the
write, read of the return word, final memory and ABI for both RDI and RCX.
The theorem works with a symbolic value and displacement. A caller still
has to prove that the bytes of the named function decode that way.
For example, the assembler encodes `movq $-1, 24(%rdi)` with four immediate
bytes. Both the claim that it writes `0x00000000ffffffff` and the claim
that it writes at offset 16 fail at `decoded`. The accepted claim writes
eight bytes of `ff` at offset 24.

[`Routine::Leads`](../../examples/c/object/routine.hthr) separates the
obligations of one instruction path from the general `Program::run`
theorem. This lets the two kernels replay a short path on its own.
The complete certificate requires the symbol, decoder and placement
proofs before applying the execution theorem.

[Reproduction and use](../../examples/c/README.md#check-returns-and-memory-access)
