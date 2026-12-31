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
counts each definition and build once. [A follow-up test](#what-if-the-callee-needs-stack-alignment)
caught a stack alignment error in the original wrapper. We repaired the
compiler, repeated the test and [tried a typed import](#what-can-the-typed-import-prove)
against both proved providers.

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
  the 23 linked bytes for each binding. Do the same for the 14-byte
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
  below RSP. The nested call leaves the next word untouched and
  writes its own return address 24 bytes below the initial RSP.
  The postcondition gives the exact memory contents.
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
the proofs. On the current build each GCC case checked 33,113
declarations and replayed 44,155 entries. The Clang case checked
33,112 declarations and replayed 44,154 entries. Each replay finished
with zero axioms and no unfinished or dependent entries.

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
entry here has RSP congruent to 8 modulo 16. The current wrapper
reserves a word, makes the call and restores RSP.

```text
00   48 83 ec 08       sub rsp, 8
04   e8 00 00 00 00    call compressBound_z
09   48 83 c4 08       add rsp, 8
0d   c3                ret
```

The placeholder starts at offset five. The pushed address is nine
bytes from the start of the wrapper. [The inner entry](../../examples/c/external/exercise.hthr)
again has RSP congruent to 8. These particular leaves touch only
the return word and their proofs did not require that alignment.
[The next experiment](#what-if-the-callee-needs-stack-alignment)
shows why a general caller must provide it.

This is evidence about selected code under the modeled x86 semantics.
The project revision, preprocessing, selected source ranges, completeness
of the declarations, archive membership and actual tool invocations still come
from outside the kernel. So do the OS loader and runtime setup. The
machine proof covers neither `scanf` nor the loop and print logic.
The ELF checks select file ranges and validate the relevant relocations.
They do not prove GNU ld or glibc correct in general.

### What can the typed import prove?

The [typed declaration](../../examples/c/external/typed.hthr.in) is
enough to build a caller without modeling the callee in advance.

```heather
import std::word;

extern C fn from_c as "compressBound_z"(n: u64) → u64;

fn checked_bound(n: u64) → u64 { from_c(n) }
```

**The default checker refuses this declaration.** There is one axiom.
The generated proof of the caller also has one axiom. The system
contract and C header state the requirements on the implementation
behind `compressBound_z`. The signature, calling convention and
purity requirement leave the zlib arithmetic unspecified.

Here is how [the second check](../../examples/c/typed.py) removes a
dependency on the axiom for this particular machine-code result.

1. Build the imported version, saving the generated C header, object,
   contract and conditional proof separately. No optional note goes in
   either object. Ask each C compiler to check both function types
   in the presence of the actual zlib declarations.
2. Compare the **entire 945-byte object** to the earlier `--extern`
   object. K1 checks equality, including the relocation symbol.
   The headers differ because the typed header documents the C
   assumptions. K1 checks the actual typed prototype at its new position
   in the new header under the saved C declarations for each client.
3. Use the theorem about the existing concrete bytes with either of
   the two separately proved providers. The generated `from_object`
   takes a provider certificate for the C definition. The generated
   `after_replacement` uses the second Heather object. Both give
   `Replaced`, the concrete caller observation under the same load
   and frame assumptions. The proof file imports neither the typed
   axiom nor the proof which depends on it. Its replay has zero axioms.
4. Relink the same client with the imported object. The driver compared
   all bytes of each of the **twelve** new executable files to the
   respective files already checked in the migration. They matched,
   including the four controls. All 417,360 pairs of answers passed.
   This file comparison and the runtime tests are external to K1.
   The original program contains no wrapper to exchange.

This argument establishes a result about the supplied object files
and code. It does not assign a definition to `from_c` in Heather's
logic or make the general declaration safe to trust. Change the
object or the callee and the application needs fresh evidence. A
different relocation symbol and a misplaced prototype were each
rejected in a separate control.

[Repeat the comparison](../../examples/c/README.md#use-a-typed-c-import)

### What does the object promise?

We also built `checked_bound` separately with `--contract --note`
and compared the result to `readelf -rW`. The wrapper has 14 bytes
of code and one relocation. Its addend is −4. The linker needs a
`R_X86_64_PLT32` call to `compressBound_z`. There is no reference to
a constant in the object's read-only data.

Two descriptions were misleading. The original report counted every
relocation as `R_X86_64_PC32` and described any missing stack bound
as recursion. Even a proof of the report bytes passed. It established
agreement with the formatter, which made those two assumptions.
The call proof above had to examine the relocation itself.

The [report](../../lib/native/contract/object.hthr) now counts the two kinds
separately and states the assumption about calls out to other objects.
The C and Rust bindings report an unknown bound when the depth of an
import is unknown. The [test with both relocation kinds](../../crates/k1-cli/tests/multi_object.rs)
compares the contract and note independently to `readelf`. Try the
following on the same Linux installation.

```sh
target/release/heather build examples/c/external/wrapper.hthr --root . \
  --export checked_bound --extern compressBound_z --cache target/k1-cache \
  --obj target/import.o --contract target/import.txt --note \
  --header target/import.h --rust target/import.rs --proof target/import.hthr
readelf -rW target/import.o
readelf -p .note.heather target/import.o
cat target/import.txt
target/release/heather check --root . --cache target/k1-cache \
  --wire-out target/import.k1 target/import.hthr
target/release/heather replay --arena --fuel 3000000000 --json target/import.k1
```

The ELF note describes System V for callers of `checked_bound`.
It also gives `rela_pc32=0`, `rela_plt32=1`,
`imports=heather-internal` and `stack:unknown`. The migration links
use the object without this optional note. On the aligned build the
note and report agree with the relocation at offset five. The object
with the note is 1,503 bytes. Its certificate checked 31,967 declarations
and replayed 42,259 entries with no axioms or unfinished entries.

In the earlier experiment with the six-byte wrapper, the generated
certificate originally imported the Linux executable startup proofs
even for an unlinked object. At the time that meant
8,108,992 nodes, above the command's limit of 8,000,000. Importing the
object contract on its own brought it down to 7,536,665. The resulting
**42,235** entries replayed with zero axioms, unfinished entries or
dependencies on unfinished entries. Comparing every named section of
the original and corrected objects, only `.note.heather` changed,
from 440 to 476 bytes. The six instruction bytes and the relocation
were identical.

## What if the callee needs stack alignment?

We tested the precondition that the zlib leaf proof happened not to
need. All **834,720** size results were right in each run. Before the
change to Heather, the observer received an address eight bytes away
from the required alignment in **139,120** calls. After the change
**all 834,720** calls met the alignment requirement. We did not have
to change the C client, the C callee or its build flags.

The [test](../../examples/c/align.py) links a new diagnostic client.
It keeps `wrapper.o` and `libz.a` from the previous experiment.
GNU ld's `--wrap=compressBound_z` routes an ordinary call to this
[measuring function](../../examples/c/alignment/trace.c). All eight
actual `.i` files contain exactly the following 154 bytes, including
the final newline.

```c
z_size_t observed(z_size_t, unsigned char *);

z_size_t measured(z_size_t n) {
    _Alignas(16) unsigned char block[16];
    return observed(n, block);
}
```

In C the array has the stated alignment and `block` in this call points
to the first element. See [N1570](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf)
sections 6.2.8, 6.7.5 and 6.3.2.1. The mapping of an address to the low bits of
`uintptr_t` is specific to the implementation. In a separate translation
unit [the observer](../../examples/c/alignment/client.c) records
`(uintptr_t)p & 15` in a volatile unsigned int, then jumps to the real
`compressBound_z`. It never reads uninitialized bytes. Before every
measurement the client sets the observation to 16 and requires it to
change. It checks the zlib result separately.

Each compiler reused the same client, forwarders, zlib archive and
inputs across its two links. Only the measuring function changed, with
`-mstackrealign` for the second link. These are GCC 14.2, 15.3 and
16.2 and Clang 22.1.8 on Linux x86-64. Each cell gives the observed
address modulo 16 in **all 139,120** calls on that path, 34,780 per compiler.

| Path from the C client to `measured` | Ordinary `-O2` | With `-mstackrealign` on `measured` |
| --- | ---: | ---: |
| Direct call | 0 | 0 |
| Through [a C forwarder](../../examples/c/alignment/via.c) | 0 | 0 |
| Through the original six-byte Heather wrapper | **8** | 0 |
| Through the corrected 14-byte Heather wrapper | **0** | 0 |

The first two rows are repeated in each run. The last two rows
show the path that changed.

We kept the C forwarding call with `-fno-optimize-sibling-calls`. GCC
subtracts eight from RSP. Clang pushes RAX. Both put RSP at a multiple
of 16 before CALL. The CALL itself pushes eight bytes. Thus `measured`
starts with RSP congruent to eight. Its `sub rsp,24` puts the array
at a multiple of 16, and `mov rsi,rsp` passes that address to `observed`.

Heather's original six-byte wrapper went straight to `CALL`, followed by `RET`.
Its callee starts with RSP congruent to zero. Subtracting 24 now puts
the array at eight modulo 16. With realignment both compilers save RBP,
round RSP down with `and rsp,-16` and reserve 16 bytes. This repairs
the observed alignment in this test. It cannot discharge a general
import contract. A compiler targeting C calls needs to establish the
ABI at each call site, including calls to code it does not control.

The repair [allocates an odd number of words](../../lib/native/machine/program.hthr)
in a routine that calls out, in both stack allocation paths. With
a return word at the usual entry address, [`aligned_body`](../../lib/native/machine/routine.hthr)
derives the alignment of the live RSP from the machine invariant.
A separate [regression test](../../crates/k1-cli/tests/extern_c.rs)
observes the entry stack and checks the seventh and eighth arguments.
An aligned call alone gives no guarantee about what the callee does
with its registers or memory.

### What the alignment proof establishes

- [A reader](../../examples/c/alignment/source.hthr) consumes the prototype
  and definition together. It checks both names in the call and recovers
  the array bound and alignment independently. Moving the passed pointer
  one byte into the array is outside that rule.
- [The machine proof](../../examples/c/alignment/route.hthr) starts at
  either forwarder. It checks each decoded prefix through two relative
  calls. Given the usual incoming alignment and the stated memory and
  code permissions, [the low bits](../../examples/c/alignment/stack.hthr)
  follow for every stack address and argument. The direct path in the
  table is a runtime control.
- In [a concrete placement](../../examples/c/alignment/image.hthr)
  each linked prefix is placed at bias `0x400000` plus its actual virtual
  address. The forwarding function enters with RSP `0x700000000ff8`.
  The stack and the global word are writable. The code ranges are
  disjoint and executable. All input values and initial scratch
  registers are allowed.
- [The combined claim](../../examples/c/alignment/requirement.hthr)
  checks the argument against the parsed requirement at observer entry.
  For any such entry [the store proof](../../examples/c/alignment/observer.hthr)
  gives the word read back from `seen` at the jump to zlib. Both the
  numeric residue and whether it meets the declaration are explicit
  in each generated theorem.

The sixteen paths in each run share one replay of 30,138 entries,
including dependencies. The arena checker reported zero axioms,
unfinished entries and dependent entries for both. The driver’s `--controls` mode
edits one fact at a time. We checked that each edit fails at the
corresponding theorem.

| Edit | What stopped checking |
| --- | --- |
| Replace `_Alignas(16)` with `_Alignas(8)` in the expanded C | The parsed request still claimed 16. |
| Increase the first CALL displacement by one, including its encoded bytes | The instruction no longer reaches the selected callee. |
| Move the claimed location of `seen` up four bytes | The address disagrees with the observer’s store. |
| Reverse whether the computed residue meets the original requirement | The conclusion disagrees with the computed alignment. |

With the first edit we also changed the request and the conclusion to
match the new declaration. That proof passed. It asks the narrower
question whether this address meets an eight-byte requirement. We did
not rebuild the C with this edit. A 16-byte local array can have a
stronger ABI alignment requirement regardless of that declaration.

The original diagnostic exercises an entry outside the C convention.
Its result is a machine observation and proof about these bytes.
It gives no portable C behavior after violating the precondition.
The theorem stops at the observer's tail jump. The host tool checks
its destination, compares the callee bytes with the original migration,
and tests actual returns. It trusts GNU binutils for the selected symbol
and section ranges. The connection of the selected address to the C
object, the meaning of `z_size_t`, the calling convention and the
front-end and linker inputs remain explicit interpretation choices.
This check uses the prefixes above. The full ELF comparisons earlier
in this report cover the original sixteen files.
