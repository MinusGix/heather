# Does the object return the value of this C definition?

[larger.c](larger.c) takes two `unsigned long` arguments. On x86-64
Linux this means 64 bits. On Windows it means 32, including when the
caller supplies arbitrary high halves of the two argument registers.
Here is one command to check both interpretations.

```sh
cargo build --release -p heather-k1-cli --bin heather
cargo build --release -p heather-k1-modules --example proof_slice
python3 examples/c/select_objects.py examples/c/select/larger.c larger \
  --compile all --out target/larger --controls
```

Or try `--compile linux-gcc` by itself. The GCC route uses `-aux-info`
and runs without Clang. Pick drivers with `GCC`, `MINGW_CC` and `CLANG`.
Choose `--prove-as minimum` or `--prove-as maximum` to supply the claim.
By default the script proposes one from the unsigned conditional move
in each object. Heather checks that choice against both inputs.

## What changed between compilers?

These are the instructions observed at `-O2` on [larger.c](larger.c)
and [inclusive.c](inclusive.c). Both take ties, though they can select
different argument registers when the values are equal.

| Profile | Object | First two instructions | `larger` | `smaller` |
| --- | --- | --- | --- | --- |
| `linux-gcc` | ELF | CMP, MOV | CMOVAE, 64 bits | CMOVBE, 32 bits |
| `linux-clang` | ELF | MOV, CMP | CMOVA, 64 bits | CMOVB, 32 bits |
| `mingw-gcc` | COFF | CMP, MOV | CMOVAE, 32 bits | CMOVBE, 32 bits |
| `mingw-clang` | COFF | MOV, CMP | CMOVA, 32 bits | CMOVB, 32 bits |
| `clang-msvc` | COFF | MOV, CMP | CMOVA, 32 bits | CMOVB, 32 bits |

The last instruction in each row is RET. Each body occupies 8 bytes
for 32-bit words and 11 for 64-bit words. The last profile uses Clang
targeting the Microsoft ABI. These results cover the individual objects
checked here and make no claim about Microsoft's compiler.

## What did the kernels check?

Open `selection.hthr` under the output directory. Each build contributes
six conclusions to `selection/proof.k1`. The script replays the full
export in the arena and all dependencies of those conclusions in both
kernels, with a reference budget of 40 million steps per declaration.
The result and hashes go in `report.json` only after all checks pass.

| Conclusion | What it establishes |
| --- | --- |
| `Parsed` | The [C reader](../function_proof.py) reads the selected typedefs and definition. The Clang route also agrees with the graph proposed from its AST. |
| `verified` | For **every** pair of unsigned arguments the selected C graph has [only the specified result](extremum.hthr), including ties. |
| `checked` | The [directory reader](../directory/README.md) finds the symbol and bytes in the object. The decoder checks instruction boundaries, feature requirements and operands. |
| `trace` | [`c_pick`](../tactic/pick.hthr) proves the instruction schedule. The only data request in the modeled path is the return address read, eight bytes at RSP. |
| `certified` | The [same certificate](call.hthr) binds the C name, linkage and target type environment to the checked symbol, ABI and schedule. |
| `returned` | In a [system run](machine.hthr) satisfying the assumptions, the thread returns the unique C result in the low bits of RAX. This code zero-extends a 32-bit result, advances RSP by eight, and preserves memory, vector registers and every other general register. |

The system statement takes a machine run, a view of its current thread,
an undisturbed environment, sound rights within the available rights,
feature support, the selected bytes at the instruction pointer and
the [call preconditions](../../../lib/x86/Thread/Calls.hthr). It does
not load an operating system. The request list is about the modeled
instruction path, excluding instruction fetches and microarchitectural
activity.

## Check two functions from one file

In [CN's `rmap.c`](https://github.com/rems-project/cn/blob/79e22b503af135b02c69395ba4f50cd586a218b0/runtime/libcn/src/cn-executable/rmap.c#L189-L195),
`min_k` and `max_k` are local inline functions on the 64-bit `rmap_key_t`.
Point `CN` at that checkout and `MINGW_ROOT` at your x86-64 MinGW sysroot.
The commands compile the complete translation unit. `-fno-inline` keeps
these called helpers available for inspection. This says nothing about
what happens to the inlined copies in a default build.

```sh
lib="$CN/runtime/libcn"
for name in min_k max_k
do
  python3 examples/c/select_objects.py "$lib/src/cn-executable/rmap.c" "$name" \
    -I "$lib/include" --no-inline --controls --compile linux-gcc --compile linux-clang \
    --out "target/cn-linux-$name"
  python3 examples/c/select_objects.py "$lib/src/cn-executable/rmap.c" "$name" \
    -I "$lib/include" --no-inline --controls --compile mingw-gcc --compile mingw-clang \
    --sysroot "$MINGW_ROOT" --out "target/cn-mingw-$name"
done
```

The two invocations for each profile produced identical object hashes.
Here are the observed **file offsets**, in bytes. Each returning sequence
was 11 bytes. Clang put the larger-key function first. The proof uses
the symbol table to find each function independently of the order.

| Profile | File size | `.text` relocations | `min_k` offset | `max_k` offset | Conditional moves for min / max |
| --- | ---: | ---: | ---: | ---: | --- |
| Linux GCC 14.2 | 13,440 | 20 | 400 | 416 | CMOVBE / CMOVAE |
| Linux Clang 22.1.8 | 12,592 | 69 | 3,184 | 3,168 | CMOVB / CMOVA |
| MinGW GCC 14 | 8,640 | 49 | 652 | 668 | CMOVBE / CMOVAE |
| MinGW Clang 22.1.8 | 9,324 | 140 | 3,604 | 3,588 | CMOVB / CMOVA |

Both kernels checked the six conclusions for each of eight function and
object combinations. All 72 controls were rejected, including the two
[relocation overlaps](../directory/README.md#a-leaf-in-a-larger-translation-unit)
per combination. The source proof starts at the expanded definition and
its typedefs. This check covers those two functions, leaving their callers,
the preprocessor, the compiler and the rest of the range map outside the claim.

## Check a saved object

```sh
python3 examples/c/select_objects.py examples/c/select/larger.c larger \
  --object linux-clang=target/larger/linux-gcc/input.o \
  --object mingw-gcc=target/larger/clang-msvc/input.o \
  --prove-as maximum --out target/reuse --controls
```

Here the profile selects the **preprocessor**. The file after `=` supplies
the bytes without recompilation. No compiler provenance assumption is
needed. Replacing the object with one built after swapping `<=` for `>=`
in `larger.c` makes the check fail even though the symbol and ABI match.

`--controls` also tries the other calling convention, opposite result,
wrong type model, missing CMOV feature, empty symbol, displaced entry
and truncated return interval. Each error must occur on its intended
declaration. Timeouts and exhausted budgets fail the test.

## Limits

The [input reader](../select_input.py) records the original file, the
preprocessor output and the entire object. Selection of byte ranges,
preprocessing, includes and correspondence to the original file are
external. The proof starts at the quoted declarations and function text.
The object proof starts at the actual object bytes. ELF uses the symbol
size. In a bounded COFF interval the script proposes an extent ending
at RET. This proves a returning path without assigning subsequent
padding to the function.

Use a leaf with two same-width unsigned parameters and a return of that
width, implemented by a comparison, a move, an unsigned conditional
move and a return. A discarded `static inline` has no symbol to check.
GCC's retention flags worked on [branch.c](../syntax/branch.c). Clang
discarded that unused definition here. An unsupported input or failed
proof does not by itself establish that the compiler got it wrong.
