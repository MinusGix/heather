# Which function did main call?

**Every answer was right even when the replacement was never called.**
We replaced two functions from [zlib 1.3.2](https://github.com/madler/zlib/blob/v1.3.2/compress.c)
on Linux x86-64. For each of four compilers we kept the same client object
through four links. We asked Heather to distinguish two claims.

1. The code that actually runs satisfies the C calculation.
2. The first call actually goes through the new wrapper.

The first holds in all sixteen files. The second holds in the two intended
replacement stages per compiler. The four controls contain the new wrapper
and its alias, and provably bypass them. They gave the same answers in
every runtime test. This experiment follows two functions from the
[larger inventory](c-zlib-functions.md) into their callers. The inventory
counts each definition and build once.

[Rebuild the experiment](../../examples/c/README.md#replace-the-wrapper-first)
or start with the [comparison theorem](../../examples/c/external/migrate.hthr)
and the [control](../../examples/c/external/control.hthr).

## The unchanged client

These are the 89 bytes selected from the compiler's saved `.i` file in
the loop in [zlib_caller.c](../../examples/c/zlib_caller.c).

```c
uint64_t wrapper = compressBound((uLong)n);
        uint64_t direct = compressBound_z(n);
```

The first declaration begins at the `u`, after its indentation. All four
preprocessors preserved the same bytes. The input `n` has already been
read. On these LP64 builds all three types are 64-bit unsigned words.
[The declaration reader](../../examples/c/source/declarations.hthr)
uses the same grammar, name resolution and typed statements as the
whole-function reader. Live values become inputs. Newly declared names
and widths are outputs. The [proof](../../examples/c/external/statements.hthr)
takes four statement-machine steps, two requests and their two replies,
and resumes with both locals initialized. The continuation is arbitrary.
No extra `return` or made-up enclosing function is parsed.

For each input `n`, the result in both locals is the smaller of
`UINT64_MAX` and the mathematical sum

```text
n + floor(n/4096) + floor(n/16384) + floor(n/33554432) + 13
```

This follows from the [expanded callee](../../examples/c/source/zlib.hthr)
and [wrapper](../../examples/c/source/caller.hthr) through the typed
execution proofs. The [Heather callee](../../examples/c/size.hthr) checks
the space left before adding the overhead. In C, the addition happens
first and the result is compared to the input. The [replacement proof](../../examples/c/replacement.hthr)
equates the two for all `2^64` inputs. The first input reaching the cap is
`18441115742217722098`. Windows x64 has a different `uLong` and a
[different wrapper proof](../../examples/c/source/relink.hthr).

## Can both declarations have the right width and still conflict?

Yes. This client includes `zlib.h` and Heather's generated `bound.h`.
The compiler sees these declarations of the same function.

```c
extern z_size_t compressBound_z(z_size_t sourceLen);
uint64_t compressBound_z(uint64_t n);
```

The names of the arguments can differ. The result and parameter types
must be compatible. In the original Linux client `z_size_t` goes through
`size_t` to `long unsigned int`. The other spelling goes through
`__uint64_t` to `unsigned long int`. Those two orders name the same
type. This matters even on a machine that passes both values in RDI.

In a separate copy of each client expansion we changed one typedef.

```diff
-typedef __uint64_t uint64_t;
+typedef unsigned long long uint64_t;
```

Every width in the two environments is still the same. The prototypes
now name different integer types. GCC 14, 15, 16 and Clang 22 accepted
the original file and diagnosed conflicting types for `compressBound_z`
in the changed one. The [independent check](../../examples/c/external/headers.hthr)
proves both equality of the widths and impossibility of a common
signature in this fragment. See [WG14 N1570](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf)
sections 6.2.5, 6.2.7 and 6.7.6.3 paragraph 15. The edited inputs are
syntax checks only. The sixteen links use the originals.

The [typedef parser](../../examples/c/source/typedef.hthr) starts from
an empty scope in each file. The [prototype parser](../../examples/c/source/prototype.hthr)
checks the selected declarations in both translation units, plus the two
definitions and the declarations cut from the generated headers. Only the
size header was included in the client. We check the wrapper header in
the same type environment. The accepted interfaces here have one named
unsigned argument and an unsigned result. The definition and statement
readers then use the widths from those checked environments.

## Four links of one object

Both C functions are in `compress.c.o`. Pulling `compressBound_z` from
`libz.a` brings the original wrapper into the executable too. We gave the
[Heather wrapper](../../examples/c/external/wrapper.hthr) its own name,
`checked_bound`, and left the original definitions alone.

| Link | How the first call binds | Second call |
| --- | --- | --- |
| Original | C `compressBound`, with the size calculation inlined | C `compressBound_z` |
| Mixed | Heather `checked_bound` calls C `compressBound_z` | Same C leaf |
| Replaced | Same Heather wrapper calls the separate Heather `compressBound_z` | Same Heather leaf |
| Control | Original inlined C wrapper, even though `checked_bound` is present | Same C leaf |

GNU ld's [`--wrap`](https://sourceware.org/binutils/docs/ld/Options.html)
redirects the undefined reference from `main.o`. Both replacement links
use `--defsym=__wrap_compressBound=checked_bound`. The control keeps
that alias and omits only `--wrap=compressBound`. When both functions
have been replaced, the client no longer needs `libz.a`. This changes
which object answers a call from the client. It does not redirect an
already inlined call inside zlib.

## The five bytes that decide it

Addresses below are linked virtual addresses, before a common load bias.
The displacement in `e8` is a signed 32-bit little-endian offset measured
from the end of the instruction. With GCC 14 the call starts at `0x10f5`.
Adding `0x1c6` to `0x10fa` reaches `0x12c0`. Changing just the third
instruction byte from `01` to `03` adds another 512 bytes to the target.

| Client | Mixed CALL | Goes to | Control CALL | Goes to | First answer kept in |
| --- | --- | --- | --- | --- | --- |
| GCC 14.2.0 | `e8 c6 01 00 00` | `0x12c0` | `e8 c6 03 00 00` | `0x14c0` | R15 |
| GCC 15.3.0 | `e8 d6 01 00 00` | `0x12c0` | `e8 d6 03 00 00` | `0x14c0` | RBX |
| GCC 16.2.0 | `e8 a6 01 00 00` | `0x1280` | `e8 06 04 00 00` | `0x14e0` | RBX |
| Clang 22.1.8 | `e8 be 00 00 00` | `0x1300` | `e8 ce 02 00 00` | `0x1510` | RBP |

The single-byte comparison concerns the selected instructions. ELF build
IDs also changed. Conversely the first CALL has identical bytes in the
mixed and fully replaced links for each compiler. Its own address changed,
so it reaches a different address. Both addresses hold the intended wrapper.

The machine proof starts at the load of `n` just before the first CALL
and ends 23 bytes later, immediately after the second CALL. GCC reads
`[RSP+8]` twice and saves the first result after the second load. Clang
uses `[RSP+16]` and saves the result before the second load. The GCC 14
and GCC 15/16 size bodies use opposite operand orders in an address
calculation. Both are 47 bytes. Clang's is 50 bytes. The Heather size
body is 66 bytes.

## What the kernel checks

The [driver](../../examples/c/migrate.py) builds a private copy of zlib
with CMake. It locates the static `compress.c` compilation, reimports the
two definitions using its preprocessing command, checks the imported
graphs and source spans against the committed inputs, and compares the
object to the actual member of the archive. It compiles the client once
with `-O2 -std=c17 -fPIE -save-temps=obj`. Python uses `nm` and
`objdump` to propose ranges. Every generated proof contains literal
object bytes, all four executable files and both generated headers.

- [Input objects](../../examples/c/external/patch.hthr). Read `main`
  from `.text.startup` or `.text`. Check the two `R_X86_64_PLT32`
  relocations, their names, zero fields and addends of −4. Recompute
  the 23 linked bytes for each binding. Do the same for the six-byte
  Heather wrapper and its one relocation. Check the selected leaf
  against the ELF symbol and the exact code its proof expects.
- [Output files](../../examples/c/external/disk.hthr). Read every
  executable as an unstripped x86-64 ELF `ET_DYN` file. Check the
  symbol extents, the alias in the substituted links, the `.text`
  offsets and the executable `PT_LOAD` mapping. In the accepted subset
  the recorded RELA targets all start past that segment.
  [Indexed reads](../../examples/c/external/pages.hthr) check each
  page's length and agree with the flat byte list. The
  [header and table theorem](../../examples/c/external/tables.hthr)
  equates the result to `Elf::Raw::parse_elf` on that list.
- [Execution](../../examples/c/external/twice.hthr). Check the
  instruction decodes, destinations, CPU features and stack access.
  Follow both calls and returns. RAX and the saved register hold the
  two C values. RSP is restored and `n` is unchanged. The first and
  second calls write their return addresses to the same eight bytes
  below RSP. Only a nested call writes the next eight bytes. The
  postcondition gives the exact memory contents.
- [Placement](../../examples/c/external/image.hthr). The general
  [path theorem](../../examples/c/external/path.hthr) works under a
  common bias, with execution and stack premises. A separate
  [instantiation](../../examples/c/external/exercise.hthr) checks
  these premises at bias `0x400000` with a disjoint stack, arbitrary
  input and arbitrary remaining initial state.
- [Control](../../examples/c/external/control.hthr). Check the
  existence, bytes, alias, relocation and provider of the unused
  wrapper. Show that assigning the first call to it would contradict
  the decoded displacement. The successful execution through the
  original function remains in the same theorem.

The driver also runs 34,780 pairs per file, including neighborhoods of
powers of two, the cap and 32,768 seeded random inputs. That makes
556,480 pairs across the sixteen executables. The tests exercise the real
loader, headers and surrounding I/O. The universal claims come from
the proofs.

## A separate check through the Heather compiler

The [composition proof](../../examples/c/external/composed.hthr.in)
checks the two generated object proofs without editing either one.
`--extern compressBound_z` leaves a call obligation in the wrapper.
The original C object satisfies it through
[the instruction proof](../../examples/c/zobject/run.hthr) and a
[bridge to the internal machine convention](../../examples/c/external/bind.hthr).
After the second replacement, `Elf::compose_exported` discharges it using
the second generated proof. Both yield [the same caller observation](../../examples/c/external/outcome.hthr)
under the compiler's linking and frame assumptions. The direct instruction
proof above also covers the linked versions without assuming this abstract
link succeeded.

**An external symbol alone does not give a C calling convention.**
Ordinary x86-64 [System V](https://gitlab.com/x86-psABIs/x86-64-ABI)
entry here has RSP congruent to 8 modulo 16. The six-byte wrapper is
`CALL rel32` followed by `RET`. It pushes another word immediately.
[The inner entry](../../examples/c/external/exercise.hthr) therefore
has RSP congruent to 0. These particular leaf implementations touch
only the return word and their proofs require no stronger alignment.
An arbitrary compiled C callee can depend on ordinary entry alignment.
A C import facility would need to model the entry stack, scratch and
preserved registers, effects and function-specific assumptions.

This is evidence about selected code under the modeled x86 semantics.
The project revision, preprocessing, selected source ranges, completeness
of the declarations, archive membership and actual tool invocations still come
from outside the kernel. So do the OS loader and runtime setup. The
machine proof covers neither `scanf` nor the loop and print logic.
The ELF checks select file ranges and validate the relevant relocations.
They do not prove GNU ld or glibc correct in general.
