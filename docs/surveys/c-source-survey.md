# Loading and proving real C in Heather

Investigation, updated 1 January 2027. The [example](../../examples/c/README.md)
is runnable. The [proposal](../../work/design-c.md) leaves the priority of
[replacing Linux code](../../work/linux-replacement.md) unchanged.

For the short version, see the [feature tables](c-features.md).
They distinguish readers, executable models, proofs and observations
from real builds, with one example and a limitation for each feature.

| If you want to… | Start here |
| --- | --- |
| Try a change to an intrusive list | [Universal proof, singleton counterexample and all 120 orders](c-libuv-queue.md), [runnable commands](../../examples/c/queue/README.md) |
| Pick a language version | [Profiles](#which-c-to-target) and [compiler acceptance](#what-worked-on-unchanged-sources) |
| Prove a recurring obligation quickly | [Tactic guide](../../examples/c/tactic/README.md), [proof edit sessions](../../examples/c/tactic/README.md#edit-a-proof) and [checks on identical goals](../../examples/c/tactic/README.md#measure-the-same-statement-two-ways) |
| Follow registration through a later callback | [Caller and initializer](../../examples/c/README.md#start-at-the-call-that-registers-the-callback), [the lock body](../../examples/c/README.md#prove-the-wrapper-called-by-the-callback) and [the linked provider](../../examples/c/README.md#continue-from-registration-to-the-lock-provider) |
| Follow the compiled loop through the application and back | [What reaches the caller](c-libuv-return.md), [eight different postconditions](../../examples/c/queue_metrics_clients.py) and [commands](../../examples/c/notify/README.md) |
| Decide whether equal bytes suffice | [A pointer representation experiment](c-pointer-bytes.md) and [the exact source domain](../../examples/c/representation/eval.hthr) |
| Use an existing semantics | [CompCert and Rocq](#what-to-reuse), [Cerberus and CN](#an-executable-comparison-for-the-difficult-cases) and [other systems](#other-targets-worth-borrowing-from) |
| Import or replace a function | [The short example](../../examples/c/README.md#load-a-function), [carry a proof through a source edit](#a-different-loop-and-a-real-counterexample), [how many bytes are required](#when-do-the-searches-have-a-result), [the build](#getting-from-a-checkout-to-a-theorem) and [the replacement rule](#what-a-replacement-theorem-should-mean) |
| Check many functions without a source proof for each | [Automatic checks of returns and memory access](c-frames.md), [every candidate](c-frames.csv) |
| Load named code from objects | [The command](../../examples/c/README.md#decode-an-existing-function), [initial 571 symbols](c-libuv-decoded.md), [all four linked libuv builds](c-libuv-linked.md) and [function lookup](c-libuv-linked.csv) |
| Check a linker optimization | [When the load and direct address in two real ELF links are interchangeable](c-libuv-relaxation.md) |
| Check a compiler against an existing build | [A return expression, two overflow policies and linked calls or jumps](c-scalar.md) |
| Prove a change safe for one caller | [The precondition, two compiled callers and the exact point where they differ](c-caller-range.md) |
| Replace part of a function | [An overlapping IPv6 shift, three edits and the original loops in ELF and COFF](c-libuv-shift.md) |
| Decide if a buffer edit preserves a caller's observations | [An exact test for replacing a loop by a scan and `memmove`](c-libuv-strscpy.md) |
| Justify a replacement inside a public C API | [One copy edit, 85 error names and two number spaces](c-libuv-errname.md) |
| See what identical executables can hide | [An edit to libuv](c-identical-objects.md) and [what carries over from Clight](c-libuv-clight.md) |
| Compare real calls on two operating systems | [Windows jump tables and the Linux result](c-libuv-dispatch.md), [the combined inventory](c-libuv-coverage.csv) and [how to run it](../../examples/c/README.md#compare-body-proofs-and-frame-proofs) |
| Compare the emitted code | [zlib](c-zlib-functions.md), [the linked client](c-zlib-migration.md), [a store and getter from different compilers](c-libuv-updates.md), [function identity in Windows DLLs](c-windows-identity.md), [libuv on Windows](#can-a-correct-getter-give-a-different-answer), [SQLite](c-sqlite-frames.md) and [libuv through glibc](c-libuv-errno.md) |
| Decide what to implement | [Wishlist and tests](#where-heather-needs-work), [trusted inputs](#what-was-checked-and-what-is-still-trusted) and [replay costs](#replay-measurements) |

## Recommendation

Start with **functions in actual translation units**. Keep the source, the build
that gives it meaning, and the call contract together. Select the build in
`compile_commands.json`, take its expanded `.i` file or preprocess one file
with Clang. Have a compiler resolve declarations, conversions and layout.
Import one named function as data. Prove termination, safety and behavior of that data in Heather.
Keep unsupported statements visible at their source locations. Change one
function behind the same C interface and link the unchanged caller again.

For a first pass, [give Heather a directory of ordinary objects](../../examples/c/README.md#check-returns-and-memory-access).
It proved termination, preservation of registers, return and memory
access for **182 of 2,120** global text definitions in six builds of
zlib and libuv, including 20 stores. Nine paired functions needed
different reads in the two compilers. A proof here leaves the value
in the return register open. These counts overlap the source checks.

The [zlib comparison](c-zlib-functions.md) starts with twelve CMake builds.
Of 1,910 combinations
of definition and build, Heather checked **84**, seven functions in each of
twelve builds. Eighty cover a body. Four follow a jump through a resolved
linkage slot. The other 1,826 have no verdict. Changing a linker flag would not have
replaced Clang's inlined calculation. Changing a compiler flag did make
the call replaceable.

We also [replaced the wrapper first](c-zlib-migration.md), leaving
an actual GCC or Clang function behind a Heather import. Then we
replaced its callee. We checked the same two C declarations through
the linked code and both returns for every input. **All four controls
gave the right answers while bypassing the replacement.** In one
GCC build the difference is a single byte in the client's first CALL.
In [a separate type check](c-zlib-migration.md#can-both-declarations-have-the-right-width-and-still-conflict)
we kept every width and changed one typedef. All four compilers rejected
the new declarations. Heather shows why the types now conflict.

We tried Heather’s [`extern C fn`](c-zlib-migration.md#what-can-the-typed-import-prove)
on the same call. The typed declaration introduces one axiom. The
resulting object is byte-for-byte identical to the one whose caller
and providers we proved independently. We could therefore check this
particular substitution without adding any axiom.

A [stack alignment test](c-zlib-migration.md#what-if-the-callee-needs-stack-alignment)
went further. An ordinary C callee passes a 16-byte-aligned array to
another function. In **139,120** calls the address was eight bytes
off, even though all numeric answers were right. We changed Heather
to pad the caller’s frame. The same test now gets **zero** misaligned
addresses. The machine proofs check the actual argument and the word
stored by the observer against the alignment read from C in both runs.

The [libuv experiment](#where-a-complete-translation-unit-gets-in-the-way)
discovers short functions by shape, reads their expanded C in Heather
and checks the object files. In [the first inventory](c-libuv-functions.csv)
94 of 2,794 build-specific definitions passed. The
[combined run](c-libuv-coverage.csv) checks **144** bodies from the
same build inputs. Another **44** have frame proofs only. The other
2,606 have no verdict. This worked even when Clang couldn't parse a single Linux
translation unit preprocessed by GCC. For a concrete comparison, GCC
reads eight bytes and Clang reads four for [the same signed
return](#when-the-machine-reads-half-the-member). Both meet the
contract. We also [proved agreement between linked clients](#one-caller-two-compilers)
mixing the two compilers on each target.

[The integer expression checker](c-scalar.md) adds five functions
per Linux build. In `uv_translate_sys_error` the machine unconditionally
negates a value that could be `INT_MIN`. The C expression avoids that
negation. The proof checks that the result is still right for every
input, then follows 26 linked calls through their returns. Another
example demonstrates why one substitution between ordinary C and
`-fwrapv` builds is valid in only one direction.

In [a one-line edit to libuv](c-identical-objects.md) both GCC and
Clang produced byte-for-byte identical objects before and after the
edit. So did all four combinations of library and client at link
time. The revised C lost exactly one defined input. Heather proves
both that the proposed source substitution fails and that the
measured machine calls still meet the original contract. You can
[check that source question](../../examples/c/README.md#compare-two-source-expressions)
before compiling either version.

If the caller supplies a smaller set of inputs, the answer can change.
In an [index comparison](c-caller-range.md), limiting the length
can make a sign test redundant. We gave Heather the proposed condition
as a third C function. It checked the condition and the instructions
preparing the arguments in two compiled callers. Increasing the limit
by one changed which implementation was safe to use.

We [gave CompCert and Cerberus the identical expanded definitions](c-libuv-clight.md).
Cerberus identifies the undefined negation. Rocq proves that both
Clight functions return the same number on every input. Clight defines
the negation. A separate machine check shows exactly what an assembly
observer can still distinguish about the use of stack space.

The [Windows version](c-libuv-dispatch.md) of `uv_translate_sys_error`
has a hundred explicit cases. Both compilers use three jump tables.
They split the cases differently. GCC uses a shift and a bit mask
for one group. Clang sometimes jumps straight to a return. We checked
all 828 relocated table entries across the two libraries. On the
same input, **36 pairs of actual Linux and Windows call sites** give
the same integer exactly when the input is nonpositive or 4094.
That last input falls through to the Windows default, `UV_UNKNOWN`.

We also [put the compilers on opposite sides of a store](c-libuv-updates.md).
GCC sets a timer's repeat interval, Clang reads it back, or vice versa.
The wrapper itself can come from either compiler. In all 16 linked
executables the theorem follows the actual call and tail jump through
to the return. It says which field changes, which other bytes must stay
the same and which incoming register supplies the result. The field is
at the same offset on both platforms. The records have different sizes.

[Changing one comparison in a second timer function](c-libuv-due.md)
changes GCC's instructions on both platforms. Clang uses the carry
from subtraction for both versions. Heather follows a pointer from
the timer to a loop, checks the two versions of the C and proves
all eight objects give the same remaining time for every valid call.
The clock lives at offset 544 on Linux and 64 on Windows.

[Five flag tests](c-libuv-flags.md) take the automatic checks all the
way to the C result. For every word, GCC and Clang agree within each
target. Two functions have a different answer on some inputs across
targets. A real client requesting `UV_UDP_RECVMMSG` produced the same
flags in all eight linked programs. One query returned 1 on Linux and
0 on Windows, as specified by each build.

The [enum comparison](#can-a-correct-getter-give-a-different-answer)
is the most direct reason to keep the build in the theorem. The very
same caller, public declarations and getter object gave different answers
when we changed only Clang’s Windows target. Both answers met the C rules
for the types those targets chose. The proof pinpoints the entire set of
inputs on which this happens.

[Two Windows DLLs](c-windows-identity.md) show why checking every
individual function can still miss something. Both byte searches are
correct on their entire input domain. With the C sources, `clang-cl`
flags and objects held fixed, `/opt:icf` folded the functions to a
single address. Comparing them directly returned false. Passing them
to a separately compiled comparison returned true. Heather checks the
source expressions, the object sections, the final export tables and
both instruction paths. With `/opt:noicf` or `/opt:safeicf` both
comparisons returned false.

Two later experiments take the comparison beyond a named function.
The [SQLite WAL writer](c-sqlite-frames.md) calls a four-byte helper
that has **no standalone symbol in any of eight builds**.
We followed two writes into the enclosing functions, checked the actual
bytes for every pair of words and proved that either call can be replaced
independently. In [libuv's allocator wrappers](c-libuv-resize.md) the
same result and `errno` can leave one caller with a live buffer and the
other without one. A replacement must respect that difference. The same
experiment checks [changing the allocator](c-libuv-resize.md#how-the-compiled-callback-is-selected)
in four linked executables. Clearing just the free argument leaves the
old malloc function installed. On success we follow a positive request
through the new callback to the address loaded for `calloc`.

A [controlled header edit](c-libuv-errno.md) left the bytes of the
expanded `uv__free` definition intact. It changed one call to
`__errno_location` into two on Linux, and two calls to `_errno` into
one on Windows. Both compilers did this. We proved both paths, including
the Linux PLT jump and glibc's read at `FS:0`. The difference matters
to the proof even when the runtime result stays the same.

For a [smaller example with all three sources](#did-the-compiler-preserve-the-edit),
both compilers optimized a mistaken edit down to two instructions. All
24 objects we compared implement their own definitions. Eight violate
the original requirement, on exactly the inputs that contain a match.

For the two correct searches we [generated a path proof from the
disassembly](#can-the-checker-handle-other-compiler-versions) for
**all 112** function builds. Changing GCC versions changed where
the loop keeps the index, the bound and the byte to find. Even
when the C results agree, [replacing the machine code](#can-the-caller-keep-its-stack-budget)
can require more space from the caller.

Three different questions warrant different tools.

| Question | First choice | Where the proof starts |
| --- | --- | --- |
| What does this C function mean in this build? | Clang for access to real projects. Compare with CompCert and Cerberus where they accept it. | An explicit typed program and its implementation choices. Heather also reads seven read-only benchmark bodies, a copy, a new caller and seven functions from zlib under explicit type assumptions. The libuv experiment handles the selected functions even when Clang cannot parse a header in the build. |
| What can we prove about the C without developing a new C semantics first? | `clightgen` and Rocq. Use Clight directly for short examples, investigate VST for heap and calls. | The generated Clight definition. The C preprocessor, elaboration and export still matter. |
| Can a caller substitute one **particular compiled object** for another? | Prove each object against the same machine-level call contract. See the linked Linux caller, the four versions each of search, copy and population count, and the `-O3` zlib experiment. | Checked code bytes plus hypotheses about loading, call state and memory. A source proof alone leaves this open. |

The most useful investment shared by all three is a vocabulary for relating
arguments, observable events, results and **which memory can change**. Build a
checked connection one function at a time. A port of every upstream proof,
a fresh C preprocessor and a kernel rule that trusts a compiler dump would all
delay that experiment.

**Try a proof** after building Heather. Here the search function in the
other benchmark has a different name. This checks its preprocessed
definition and applies the first-match proof to the result. It saves
the commands, bytes, declarations and replay result.

```sh
python3 examples/c/read.py bench/programs/find_in_lanes/find_in_lanes.c find_in_lanes \
  --load target/my-search --prove-as find_byte
```

Omitting `--prove-as` checks the import alone. With that option,
[the proof of first match](../../examples/c/contract/search.hthr)
must apply to the new definition. [Proofs for each machine
program](../../examples/c/object/link.hthr) require separate work.
The arena checker
completed all the reported Heather proofs with zero axioms. The smaller
reference kernel can replay the core graphs and the general statement
theorem. It runs out of steps on individual examples. See the replay
measurements at the end.

## Which C to target

A standard edition is one input. For example, a C11 file can use GNU
attributes, request C23 library declarations, rely on a project typedef
whose width comes from the target and make a call defined by POSIX.
Changing include paths alone can change the program.

| First profiles to keep distinct | Evidence from maintained code and toolchains | Pay attention to |
| --- | --- | --- |
| Hosted C99, C11, C17 on Linux x86-64, GCC and Clang | [Git's C99 policy](https://github.com/git/git/blob/master/Documentation/CodingGuidelines#L278-L321) lists features it still avoids. [CPython](https://github.com/python/cpython/blob/main/configure.ac#L1087-L1092) explicitly requests some C23 declarations despite using C11. [libuv](https://github.com/libuv/libuv/blob/v1.x/CMakeLists.txt) requests C11 and probes aliasing flags. | Headers, feature macros, integer promotions, library contracts, inline linkage and compiler builtins. |
| GNU11 and GNU17, then GNU23 | [Linux](https://github.com/torvalds/linux/blob/master/Documentation/process/programming-language.rst) uses GNU11. Its [build](https://github.com/torvalds/linux/blob/master/Makefile) also selects `-fno-strict-aliasing` and `-fno-strict-overflow`. [GCC's current documentation](https://gcc.gnu.org/onlinedocs/gcc/Standards.html) names GNU23 as the default. | Treat kernel code as a distinct later profile. It adds statement expressions, inline assembly, packed layouts, address spaces, barriers and a concurrency model. A language flag alone is insufficient. |
| Windows x64, MSVC C mode and clang-cl | Microsoft's [language switches](https://learn.microsoft.com/en-us/cpp/build/reference/std-specify-language-standard-version?view=msvc-170) distinguish C11 and C17 from the default. Clang documents [its own compatibility choices](https://clang.llvm.org/docs/MSVCCompatibility.html). | Record driver mode, toolset, SDK, UCRT, `/TC`, `/std:c11` or `/std:c17`, preprocessor mode, `/Zp`, `/J`, `/fp`, `__declspec`, intrinsics and SEH. Don't infer optional ISO features from a version macro. |
| Windows x64, MinGW-w64 GCC and Clang in GNU mode | A second Windows environment with GNU extensions and different headers. In [zlib's configuration](https://github.com/madler/zlib/blob/v1.3.2/zconf.h), the preprocessor tests the compiler and OS separately. | LLP64 together with GNU language features, CRT choice, long double and record layout. It is possible to share the x64 calling convention and disagree about the size of a type. |
| Older projects and newly enabled C23 | [GCC dialect controls](https://gcc.gnu.org/onlinedocs/gcc/C-Dialect-Options.html) include C90, GNU89 and GNU89 inline rules. C23 is already selectable in the compilers tested. | Carry exact modes. Test old-style definitions, `f()` versus `f(void)`, inline semantics, `typeof`, `constexpr`, `_BitInt`, enums and new literal rules. Never silently reparse older code in the newest mode. |

These choices reflect the needs of the sampled projects. Measuring market
share would take a different study. C17 makes a
convenient first baseline for these files. Make the GNU profiles equally
easy to select. On the test machine GCC 14, Clang 19 and 22, and MinGW GCC 14
all reported `__STDC_VERSION__ == 201710L` with no explicit mode. That
doesn't indicate whether extensions are on. GCC 15.3 and 16.2 both reported
`202311L` and enabled GNU extensions in the same test. [GCC 15 changed its default
to GNU23](https://gcc.gnu.org/gcc-15/porting_to.html). [Clang's driver
manual](https://clang.llvm.org/docs/CommandGuide/clang.html) documents
GNU17 for these targets. Reusing the default with a different compiler
can select a different program. For language rules compare the
public WG14 drafts [N1570](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf)
and [N3096](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3096.pdf).
The published C23 standard is ISO/IEC 9899:2024.

## What worked on unchanged sources

[profiles.py](../../examples/c/profiles.py) drives all 42 translation units named
by [programs.toml](../../bench/programs.toml) at Heather `8f47c229e310`, and
the 15 library translation units in [zlib 1.3.2](https://github.com/madler/zlib/blob/da607da739fa6047df13e66a2af6b8bec7c2a498/Makefile.in).
The first set has unusually many small loops and several repeated bodies.
The second includes macros, structs, tables, platform headers, allocation,
callbacks and file I/O. This is an engineering sample. Counting translation
units gives no estimate of how many functions a verifier can handle.

| Tool and profile | Bench, of 42 | zlib, of 15 | Success here means |
| --- | ---: | ---: | --- |
| GCC 14.2, 15.3 and 16.2, GNU11 / GNU23 | 42 each | 15 each | Produced an ELF object in each mode |
| Clang 22.1.8, GNU11 / GNU23 | 42 each | 15 each | Produced an ELF object in each mode |
| GCC 14.2, 15.3, 16.2 and Clang 22.1.8, C17 with `-pedantic-errors` | 41 each | 15 each | Produced an ELF object |
| MinGW-w64 GCC 14.2, GNU11 | 40 | 15 | Produced a COFF object |
| Clang 22.1.8, CL driver, Windows MSVC target, C17, freestanding | 38 | 0 | Produced a COFF object with the available headers |
| CompCert `clightgen`, C18, Csyntax and normalized Clight | 40 each | 15 each | Exported a program **and** `coqc` accepted the generated file |
| Cerberus C11 | 37 | 14 | Completed translation to Core |
| Cerberus GNU11 / GNU23 | 38 each | 14 each | Completed translation to Core |

Clang 19.1.7 gave the same benchmark counts as 22.1.8. C18 is CompCert's
spelling here for the revision usually called C17. Linux zlib commands
define `HAVE_UNISTD_H=1`. The Windows rows use zlib's Windows choices.
Objects were compiled separately with optimization, without linking this
matrix. The compiler probes are distinct from the call tests below.

- `grep_count` uses a [GNU range designator](../../bench/programs/grep_count/grep_count.c).
  All four strict builds diagnose it. CompCert and Cerberus also reject it and
  [`__builtin_popcountll`](../../bench/programs/count_bits/count_bits.c).
  For that builtin we checked the signature and proved the word operation
  in Heather. We also checked four objects containing `POPCNT`.
- MinGW and Cerberus don't find the GNU `memmem` declaration in `find_word`
  and `grep_word`. The particular CompCert setup accepts both. External
  declarations in an exported file confer no proof of the library routine.
  Cerberus C11 additionally rejected an attribute in `crc32`. For zlib
  `trees.c` all three Cerberus profiles reported an internal translation
  error about an invalid Ail node. That tells us where the tool stopped.
  It says nothing about whether the zlib code has undefined behavior.
- The CL-driver misses are header availability. Four benchmarks need
  `string.h` and zlib reaches system headers such as `sys/types.h`.
  This Linux environment has neither Microsoft's compiler nor a Windows SDK.
  MinGW had its own headers. Below, we also ran MinGW-linked executables
  under Wine on Linux. This leaves MSVC, the SDK and native Windows
  execution untested.

### Compiler acceptance is a weak test of the dialect

Each column below is a separate tiny translation unit, built by the same
script. A check means the tool succeeded, including success with warnings.
A dash records a rejection of this spelling. For example, the VLA probe
uses `sizeof` and needs no surviving stack allocation. No column certifies a
feature's runtime behavior or compliance with the standard.

| Profile | `({…})` | `[0 ... 2]` | Popcount | `__int128` | `__declspec(align)` | SEH | VLA | `_Atomic` | `_BitInt` | `constexpr` | `typeof` |
| --- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| GCC / Clang GNU11 | ✓ | ✓ | ✓ | ✓ | – | – | ✓ | ✓ | ✓ | – | ✓ |
| GCC C17 pedantic | – | – | ✓ | – | – | – | ✓ | ✓ | – | – | – |
| Clang C17 pedantic | – | – | ✓ | ✓ | – | – | ✓ | ✓ | – | – | – |
| GCC / Clang GNU23 | ✓ | ✓ | ✓ | ✓ | – | – | ✓ | ✓ | ✓ | ✓ | ✓ |
| MinGW GNU11 | ✓ | ✓ | ✓ | ✓ | ✓ | – | ✓ | ✓ | ✓ | – | ✓ |
| Clang CL driver | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | – | – |
| CompCert C18 | – | – | – | – | – | – | – | – | – | – | – |
| Cerberus C11 | ✓ | – | – | – | – | – | – | ✓ | – | – | – |
| Cerberus GNU11 / GNU23 | ✓ | – | – | ✓ | – | – | – | ✓ | – | – | ✓ |

In particular, GNU23 in one tool need not accept every C23 feature accepted
in another. Even `-pedantic-errors` permits some implementation names. Treat
extensions as individually named semantic obligations.

### Same CPU, different data and calls

[`uv_buf_init`](c-libuv-buffer.md) makes a good first test. Both
targets have the same C body and the same result size and alignment.
The Linux caller gets a pointer and a length in registers. The Windows
caller passes a hidden address for the result, with length first in
memory. GCC and Clang even write the members in opposite orders there.
Heather read the selected declarations and body, computed the two
layouts and checked all four objects for every valid pointer and
unsigned length. All 35,652,672 calls in eight linked tests agreed.

The script puts sizes and offsets into an initialized array in the object
and extracts its bytes. `record` is `{ unsigned char tag; unsigned long count;
void *next; }`. `fields` has three successive one-bit fields declared as
unsigned int, unsigned short and unsigned int. All sizes are bytes.

| x86-64 target | int | long | pointer / size_t | wchar_t | long double | next offset | record size / alignment | fields size |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Linux GCC and Clang | 4 | 8 | 8 | 4 | 16 | 16 | 24 / 8 | 4 |
| Windows MinGW GCC | 4 | 4 | 8 | 2 | 16 | 8 | 16 / 8 | 12 |
| Windows Clang, MSVC target | 4 | 4 | 8 | 2 | 8 | 8 | 16 / 8 | 12 |

Both Windows targets are LLP64. The Linux targets are LP64. All used signed
plain `char` by default here. Byte size alone doesn't identify a floating
format or tell us which padding bits are specified. An array of `long`
and an array of `size_t` can require different signatures in the same build.

Inspect [the same search](../../bench/programs/find_byte/find_byte.c) with
`objdump -d -M intel`. The loop compares a byte against the third argument.
GCC uses `[rdi+rcx]` and `dl` on Linux, MinGW uses `[rcx+r9]` and `r8b`.
Clang uses `[rdi+rax]` and `dl` on Linux, `[rcx+rax]` and `r8b` on Windows.
GCC starts with the bound as the prospective result. Clang counts up in the
return register. These four `-O2` loops already require different machine
proofs despite sharing a source specification.

For an object claim, model the [System V AMD64 ABI](https://gitlab.com/x86-psABIs/x86-64-ABI)
or the [Windows x64 ABI](https://learn.microsoft.com/en-us/cpp/build/x64-calling-convention?view=msvc-170)
explicitly. For the latter account for register slots, 32 bytes of home
space, nonvolatile registers including XMM6–15, stack alignment, aggregate
returns, varargs and unwind obligations. Include COFF symbols, relocations,
import thunks and the actual linker. A triple switch on an ELF emitter would
leave most of that work undone.

## What to reuse

### A proof about today's file in an existing semantics

**CompCert is the shortest route we tried.** Start from a real translation
unit. Save the typed [Csyntax](https://github.com/AbsInt/CompCert/blob/v3.18/cfrontend/Csyntax.v)
export with `-csyntax` if order of evaluation or side effects are the question.
Look at [Csem](https://github.com/AbsInt/CompCert/blob/v3.18/cfrontend/Csem.v)
and [Cstrategy](https://github.com/AbsInt/CompCert/blob/v3.18/cfrontend/Cstrategy.v)
to distinguish the possible reductions from a particular evaluation strategy.
For loops, a normalized [Clight](https://github.com/AbsInt/CompCert/blob/v3.18/cfrontend/Clight.v)
export makes a small proof much easier. The
[export driver](https://github.com/AbsInt/CompCert/blob/v3.18/export/ExportDriver.ml#L42-L100)
runs `SimplExpr`, `SimplLocals` and, with `-normalize`, `Clightnorm`.
Expressions become simpler and effects become statements. A theorem about one
resulting evaluation order does not establish safety of every order permitted
by ISO C. Keep the algorithms and their proof coverage separate, including the
optional normalization.

The [grammar](https://github.com/AbsInt/CompCert/blob/v3.18/cparser/Parser.vy)
gives a Menhir parser with correctness and completeness theorems about tokens
and that grammar. It has an external preprocessor, lexer and
[pre-parser](https://github.com/AbsInt/CompCert/blob/v3.18/cparser/pre_parser.mly)
in front, including identification of typedef names.
[Elaboration](https://github.com/AbsInt/CompCert/blob/v3.18/cparser/Elab.ml),
[conversion](https://github.com/AbsInt/CompCert/blob/v3.18/cfrontend/C2C.ml)
and emitting a Rocq file also matter. A compiled `.vo` checks the term
it contains. The [compiler correctness theorem](https://github.com/AbsInt/CompCert/blob/v3.18/driver/Compiler.v)
has specific source and target semantics and hypotheses. It doesn't certify
this path from bytes to a printed term, or any GCC, Clang or MSVC build.

The [first set of Rocq proofs](../../examples/c/rocq/check.py) exercises that boundary on **34
distinct function definitions**. Each execution proof concludes
[`ClightBigstep.Clight2.eval_funcall`](https://github.com/AbsInt/CompCert/blob/v3.18/cfrontend/ClightBigstep.v)
on the **exported function itself**, with an empty external event trace
(`E0`). Twenty-eight functions leave memory unchanged. Two write a buffer.
Four can update a record field. Twenty-nine come from eight full translation
units. Five more are from a separate experiment with isolated definitions.

* [`find_byte_first`](../../examples/c/rocq/Search.v) gives the first hit or
  `n`, for every 64-bit length and readable range. Either the length is zero
  and the pointer null, or a block and offset admit every byte load and
  the offset plus length is at most the pointer modulus. The proof extracts
  the loop and guard from the export. It uses the actual `Mem.loadv` with
  pointer arithmetic, including the branch that avoids a load at the end.
* [`copy_bytes_frame`](../../examples/c/rocq/Copy.v) proves that each
  destination byte receives the original source byte. Reads of the source
  still give the original contents, the destination is still writable and
  `Mem.unchanged_on` holds outside it. Two disjoint ranges of the same
  allocation work. Only the source has to be initialized. Every access is
  justified in the *current* memory, including the temporary load introduced
  during normalization and the unsigned conversion at the store. This is a
  useful test of what a single read-only view per argument leaves out.
  `copy_bytes_empty` proves that no memory access is required at count zero,
  even with two null pointers. These are Clight statements. The source
  uses `restrict`. The proof makes disjointness explicit and gives no
  semantics to violations of that qualifier in C.
* [`copy_then_search`](../../examples/c/rocq/ReadBack.v) goes through a
  [new C caller](../../examples/c/copy_find.c). Its two callees are the
  untouched benchmarks in separate translation units. [`assembled`](../../examples/c/rocq/Linked.v)
  proves that CompCert's Clight linker succeeds and all three symbols
  resolve to the actual exported functions. The caller invokes the copy,
  then searches **the destination**. The first call's postcondition
  supplies every byte load for the second call in its new memory. The
  returned index is the first match in the original source or `n`.
  The result retains the copy's guarantees about the source, destination
  and frame. The argument `c` is zero-extended from eight bits. A separate
  theorem covers two null pointers and zero length. The call rule works
  with either callee replaced if the new definition has the same type and
  gives the required execution from the corresponding intermediate state.
* [`compressBound_z_saturates`](../../examples/c/rocq/Bound.v) gives the
  exact zlib formula for every input word. The proof relates the shifts and
  wrapped additions to arithmetic on integers. It includes the overflow arm.
* [`compressBound_saturates`](../../examples/c/rocq/Wrapper.v) takes the next
  call up. The proof looks up the callee and checks its type in the exported
  program's global environment. A lemma about any callee returning the same
  value lets us use the previous result. This tests a real direct call in
  CompCert's LP64 model.
* [`gzeof_state` and `gzeof_null`](../../examples/c/rocq/EndOfFile.v)
  exercise zlib's real public handle, its cast to the enclosing state
  and two signed field accesses. The exported composite environment gives
  a 24-byte public member at offset zero in a 248-byte record aligned to
  eight bytes. A null handle returns zero. For a non-null pointer the
  proof needs weak validity for the comparison, a `Mint32` load of `mode`
  at offset 24, and a load of `past` at 92 **only** for read mode.
  No field in the nested stream needs to be initialized. This is the
  Linux layout. We checked the Windows layout separately in Heather.
* [`gztell64_active`](../../examples/c/rocq/Position.v) returns the position
  stored in the nested public header plus a conditional skip. Two other
  theorems give the `-1` result for null and invalid modes. We also
  [constructed the memory](../../examples/c/rocq/Boundary.v) for a
  signed overflow test. This is where relying on a Clight proof alone
  could lead to the wrong conclusion about ISO C. See
  [the comparison](#one-addition-in-three-semantics).
* [`gzbuffer_success` and `gzbuffer_observers`](../../examples/c/rocq/Buffer.v)
  derive a store at byte 44 from write access to just four bytes. The size
  parameter can change while the size field at byte 40 stays untouched.
  The new value can be read back. Starting from the returned CompCert
  memory, both `gzeof` and `gztell64` execute with the original mode,
  position, flag and conditional skip. Their preconditions follow from
  the memory frame, including pointer validity. Separate execution proofs
  handle null, invalid mode, existing buffer and an oversized request.
  The arithmetic lemmas for the shift and minimum are closed under the
  global context.

* [`uv_number` and `uv_string`](../../examples/c/rocq/UVVersion.v)
  give the integer 78849 and a pointer to the seven bytes of `1.52.1`
  including the terminator. [`zlib_string`](../../examples/c/rocq/ZVersion.v)
  gives a pointer to the six bytes of `1.3.2`. In both string proofs we
  establish that [initialization succeeds](../../examples/c/rocq/StringResult.v)
  for the **whole translation unit**, including the table of addresses in
  `zutil.c`. Every call returns the same block and offset, without an
  assumption about the block number. We prove that the bytes in the
  initial memory are readable, contain the intended characters, and have
  no write permission. To retain those contents after arbitrary other
  calls requires a frame argument.

* [Three accessor pairs](../../examples/c/rocq/Accessors.v) return
  a `void *` or set the initial `data` member of a libuv record. We
  calculate all three offsets, sizes and alignments in the exported
  composite environment. A writable pointer slot and a bound excluding
  address wrap suffice for a store. Every byte outside the slot is
  preserved. Executing the getter in the resulting memory returns the
  **same block and offset**, or null if that was stored. This Clight
  result alone places no liveness restriction on the pointee. The
  [Heather rule](#a-pointer-stored-in-an-object) requires the value
  to be valid.

* [Eleven more loads and an address calculation](../../examples/c/rocq/Members.v)
  bring coverage of `uv-data-getter-setters.c` to **18 of 20** definitions
  in one unchanged translation unit. The two remaining routines map enum
  values to names using switches. The proof computes the member positions
  from the exported types. For `uv_fs_get_statbuf` the result is a pointer
  112 bytes into the same block. This expression makes no load.
* [An isolated translation unit](../../examples/c/rocq/Isolated.v) uses
  the real `uv.h`, four unedited definitions, the two-call client
  `handle_time` and [two enum clients](../../examples/c/enums/compare.c).
  `uv_handle_get_loop` and `uv_handle_get_type` are repeated from the
  complete file. The five new functions are `uv_now`, the Unix
  `uv_fs_get_system_error` and the three clients. Both whole source files
  containing the new library functions failed at `_Atomic` in
  `stdatomic.h:40`. The [export script](../../examples/c/rocq/check.py)
  records the exact byte ranges and hashes. All four selections matched
  the GCC and Clang expansions in the Linux inventories. Each call to a
  getter in the combined unit resolves to the actual internal definition.
  The smaller environment leaves open whether other declarations, macros
  and options in the original units affect their meaning.

[A further pair of exports](c-libuv-clight.md) takes a single definition
from the expanded Unix `core.c` and edits one return expression. The
two proofs of execution in [Translate.v](../../examples/c/rocq/Translate.v)
quantify over every 32-bit argument and leave the input memory unchanged.
These two isolated definitions are additional to the 34 above.

We regenerated all these exports, checked the proofs with `coqc` and
rechecked with `coqchk`. The scripts add no axioms. The single-file
execution theorems, including the concrete boundary case, each report
**six inherited assumptions** under `Print Assumptions`. They are `Classical_Prop.classic`,
`FunctionalExtensionality.functional_extensionality_dep`,
`ClassicalDedekindReals.sig_not_dec`, `ClassicalDedekindReals.sig_forall_dec`,
`external_functions_sem` and `inline_assembly_sem`. The last two are abstract
semantics in the environment. None of these examples makes an external call.
The linking theorem reports `Axioms.proof_irr` (proof irrelevance). Both
multi-file executions report the six assumptions plus proof irrelevance.
The low-bits arithmetic lemma in `Isolated.v` and the computation of
`uv_fs_t`'s shape in `Members.v` are closed under the global context.
These are separate Rocq results. Heather has no rule importing them.

For larger heap and call proofs, try [VST](https://github.com/PrincetonUniversity/VST)
and its Floyd tactics on a matching version of Clight. Budget for
notations, representation predicates, function contracts and compatibility
between the export, the CompCert version and the proof libraries. The
[VST distribution](https://github.com/PrincetonUniversity/VST/blob/master/LICENSE)
is BSD-2-Clause with separately licensed components in the repository.

**Licensing affects the architecture.** [CompCert's license](https://github.com/AbsInt/CompCert/blob/v3.18/LICENSE)
restricts the complete compiler to noncommercial education, research or
evaluation under the INRIA terms, or a separate AbsInt agreement. It explicitly
offers LGPL-2.1-or-later for `lib/`, `common/`, `cparser/`, `export/` and
listed files including `C2C.ml`, `Ctypes.v`, `Cop.v`, `Csyntax.v`, `Csem.v`,
`Cstrategy.v`, `Clight.v` and `ClightBigstep.v`. The list does **not** include
the whole pipeline, in particular `SimplExpr.v` and `SimplLocals.v`.
Check the dependency closure, generated files and notices before distributing
anything. Keep the full executable an optional external research tool.
No part of that build is vendored here.

### An executable comparison for the difficult cases

[Cerberus](https://github.com/rems-project/cerberus/tree/c36d9da3c5a981605f7ae819ea4309ecac65604d)
is the best second opinion we tried for what a particular C example means.
Follow [the translation](https://github.com/rems-project/cerberus/blob/c36d9da3c5a981605f7ae819ea4309ecac65604d/frontend/model/translation.lem)
from typed Ail to Core, then the reductions and
[memory interfaces](https://github.com/rems-project/cerberus/tree/c36d9da3c5a981605f7ae819ea4309ecac65604d/memory).
The tree includes concrete, VIP and CHERI work. Its
[provenance cases](https://github.com/rems-project/cerberus/tree/c36d9da3c5a981605f7ae819ea4309ecac65604d/tests/pnvi_testsuite)
are particularly valuable before fixing rules for pointer casts.
Pin the implementation, memory model and dialect with each result. Never
enable a switch that ignores a construct in order to count another success.

We ran the unmodified byte search with a small `main`, then swapped the
operands of `&&` in a temporary copy. With `--std=c11 --batch --exec --mode=exhaustive`,
Cerberus returned 0 for a null pointer with length zero, 1 for a match
duplicated at indices 1 and 2, and `UB046_array_pointer_outside` for the
swapped guard on the empty input. The last case was only interpreted.
Exhaustion here is over choices in a particular execution. It gives no
universal result over lengths or memory contents.

The [pointer byte experiment](c-pointer-bytes.md) keeps both the
numeric address and the byte written to memory fixed. Changing how a
byte passes through a conversion can still change the result. We
compared five settings, inspected the memory actions and separately
ran the emitted Core procedure with controlled changes to isolate the
conversion and wrapping behavior.

[Cerberus's license](https://github.com/rems-project/cerberus/blob/master/LICENSE)
is BSD-2-Clause with [exceptions](https://github.com/rems-project/cerberus/blob/master/THIRD_PARTY_FILES.md).
Use the tests, intermediate forms and comparisons first. Porting the Lem and
OCaml stack and validating its connection to a Heather interpreter would be
a substantial project. [CN](https://github.com/rems-project/cn) on Cerberus
offers an especially useful workflow for *incremental* work. Specify
ownership and results once, test the specifications on concrete runs and then
attempt verification. See the [PLDI 2026 paper](https://doi.org/10.1145/3808278)
and [CN license](https://github.com/rems-project/cn/blob/main/LICENSE).

We [annotated the existing copy](../../examples/c/rocq/cn_copy.py) and ran
`cn verify`. Initially the destination is writable, the source initialized.
Each iteration splits the destination into the initialized prefix and the
remaining writable suffix. The invariant equates every copied byte to the
corresponding byte in the original source and preserves that source. CN
accepted the proof. Changing the store to `to[i] = 0` made CN reject the
prefix invariant. CN asks for full read-write ownership of the source here,
which can exclude clients that have only a read permission.

The original loop has a single unbraced assignment. We added braces so that
CN's proof commands could precede it, then exported both files independently.
[Rocq checked](../../examples/c/rocq/Unchanged.v) equality of their entire
normalized Clight function definitions by reflexivity. This result has no
axioms. It checks that particular edit at the Clight boundary. CN reasons in
its own model and uses an SMT solver. Its verification and the Clight memory
proof give separate evidence.

### Other targets worth borrowing from

| Work | Reusable part | Boundary for Heather |
| --- | --- | --- |
| [seL4 StrictC](https://github.com/seL4/l4v/blob/master/tools/c-parser/README.md), [AutoCorres2](https://www.isa-afp.org/entries/AutoCorres2.html) | C99 subset to Simpl in Isabelle, followed by proved abstraction steps. Start with a faithful model of loops and memory, derive a pleasant functional view, keep the connecting theorem. | Best architectural precedent for replacing code. Isabelle results, accepted dialect and parser assumptions stay explicit. |
| [CH₂O](https://robbertkrebbers.nl/research/ch2o/), [RefinedC](https://plv.mpi-sws.org/refinedc/) | Use the former for C11 object representations, unions and effective types. Study the latter's Caesium semantics, Iris ownership, refinements and automation on heap-manipulating code. | Formal models deliberately choose subsets and memory rules. Adopting the proof technology would require substantial libraries in Heather. |
| [K C semantics](https://github.com/kframework/c-semantics) | Executable definitions and undefinedness examples. | A stuck computation can also mean missing semantics. Reproduce a case and identify the rule before classifying it. |
| [Frama-C](https://www.frama-c.com/), especially [Eva](https://www.frama-c.com/fc-plugins/eva.html) and [WP](https://www.frama-c.com/fc-plugins/wp.html), [VeriFast](https://github.com/verifast/verifast) | Mine range invariants, write ACSL postconditions and frame conditions, try modular ownership proofs. | A successful analysis depends on the chosen memory model, annotations, assumptions and solver. Import candidate lemmas and prove them again. |
| [CBMC](https://github.com/diffblue/cbmc), [Csmith](https://github.com/csmith-project/csmith) | Small counterexamples, differential compiler tests and minimized regression cases. | Report unwind bounds and enabled checks. Run compiler comparisons only when the observations are defined. |
| [SAW](https://github.com/GaloisInc/saw-script) and Crucible, [Vellvm](https://github.com/vellvm/vellvm), [Alive2](https://github.com/AliveToolkit/alive2) | Prove or compare LLVM functions, study a mechanized IR semantics and check individual optimizations. LLVM IR is attractive for Clang-built code with complex headers. | LLVM [poison, undef and freeze](https://llvm.org/docs/UndefinedBehavior.html), poison-producing flags, pointer attributes, alias metadata and the data layout matter. A bounded IR refinement leaves both C-to-IR and IR-to-machine-code obligations. GCC and MSVC need their own paths. |
| [C2Rust](https://github.com/immunant/c2rust) | Working example of compilation database ingestion, Clang-based translation and staged migration. | Generated unsafe Rust can be a useful intermediate artifact. Equivalence still needs a proof. |

The third column is the reason to keep more than one tool. A realistic
parser, an executable definition with a useful counterexample, a proof
calculus and a theorem about a linked object solve different parts of the
problem. None of the above supplies a checked morphism between their various
notions of memory.

### Replacing one component and inferring its contract

Three ideas from systems we did not run here suggest concrete experiments.

* **Keep the other side of a call visible.**
  [CompCertO](https://flint.cs.yale.edu/publications/compcerto.html)
  states compiler correctness for components in terms of how they
  interact. [CompCertM](https://github.com/snu-sf/CompCertM) gives a
  worked example with mutually recursive C and assembly modules. It
  requires a manual step for the assembly. Neither result follows from
  running stock `clightgen`. For [libuv](c-libuv-errno.md), give the
  wrapper and the allocator separate specifications. Allow the allocator
  to change the error value during a call. Show that a client can rely on
  its restoration only when the getter refers to the same live slot and
  the callback leaves that slot writable. Then replace either side while
  leaving the proof of the other intact.
* **Propose the memory a function needs.**
  [Quiver](https://plv.mpi-sws.org/quiver/paper-quiver.pdf)
  ([Coq artifact](https://zenodo.org/records/12513280)) infers separation
  logic specifications with guidance. Try inferring the accessible fields
  along each path of `gzeof`. The ability to read a field and the fact
  that a handle denotes a live stream are different obligations. A useful
  suggestion tool would identify where the former is needed and ask for
  the latter at the API boundary. Check the resulting contract at real
  call sites to rule out inconvenient or vacuous preconditions.
* **Generate local proof obligations.**
  [QCP](https://www.qua.codes/en/doc/index.html) symbolically executes
  annotated C and offers Rocq, Lean and Isabelle backends. Its
  [2.2.2 release](https://qua.codes/releases/qcp-v2-2-2.html) separates
  layout information from function specifications and tracks the active
  member of unions. The [binary tools](https://www.qua.codes/en/doc/v2.2.2/getting-started/distribution.html)
  require separate access. In Heather, start with the field accessors.
  Generate the layout obligations once per build. At each use, show that
  a particular object permits the requested access. Prove that discharging
  these obligations implies the original interpreter judgment. Without
  that last theorem the generator itself remains trusted.

## A native Heather experiment

Try [the example](../../examples/c/README.md) before reading the machinery.
The following path works without installing a second proof assistant.

1. [`read.py`](../../examples/c/read.py) takes a source file and function name.
   It saves the precise expanded input on request, asks Clang for typed JSON
   and follows declaration identities, including shadowed locals. Widths
   come from resolved types within three explicit x86-64 profiles. Implicit
   casts, load positions and the order of short-circuit tests survive the
   translation. Unsupported nodes fail with locations. A direct call in an
   assignment or initializer pulls in its definition. The rest of the
   translation unit only needs to parse and type-check.
2. The output is ordinary Heather [data](../../examples/c/loaded.hthr).
   An expression of width `w` belongs to a particular signature.
   [`HList::In::of_get`](../../lib/std/data/list/hlist.hthr) builds an actual
   typed position from a checked index. A proof recovers that same index even
   among repeated types. Local slots start empty. Heather computes branch
   targets from [structured statements](../../examples/c/statements.hthr)
   and proves for every closed tree that the code is nonempty and every
   target is inside it.
3. The [machine](../../examples/c/machine.hthr) defines one transition at a
   time. Successful return, a fault and a still-running prefix are distinct.
   `Ends` requires a finite path **from entry**. Determinism and terminal
   states having no successors give uniqueness. A theorem proving
   `Ends(args, Ok(answer))` establishes termination and excludes every fault
   in this model for those arguments. A loop proof uses an invariant and
   induction, with no fixed testing bound.
4. Prove the same abstract result as an existing replacement. For example,
   [the search proof](../../examples/c/search.hthr) relates each iteration
   to an actual reachable machine state. `i < n` licenses the load. In the
   other arm, even a pointer to no bytes suffices. The equality test promotes
   both bytes to `int`, and a lemma about widening shows that equality
   is unchanged. The proof then reuses the existing result about a 64-byte
   search. It also characterizes the first hit independently of the
   replacement.

The read-only reader handled **11 of the 42** benchmark entry points on
both targets, seven distinct bodies. The generated data was identical after Clang
preprocessing for Linux and the MSVC target and after actual GCC and MinGW
preprocessing followed by Clang parsing. Four names have identical bodies
to another benchmark after renaming. The seven unique bodies are stored
and proved. A second mode checks the byte-copy procedure. In total that
covers 12 names and eight distinct bodies, with 30 names left outside
these readers. The compiler and export counts measure other things.

On Linux with Clang 22, C17 and `-DHAVE_UNISTD_H=1`, count only definitions
in the main files of zlib's library. **3 of 159** passed the generic read-only
reader. Neither the procedure nor forwarding mode added a candidate. `compressBound_z` and
`compressBound` are the pair studied here. In the third, `gz_intmax`, a
header selects a branch returning `INT_MAX`. Heather checked that this
definition returns 2147483647. It says nothing about zlib's fallback loop
on a different platform. We proved a fourth definition, `gzeof`, through
a record reader with a different type environment and memory contract.
The same record reader admitted a fifth definition, `gztell64`, after
adding nested fields, conditionals and checked signed addition. The
sixth, `gzbuffer`, needs a write through the handle and a rule for
updating the size parameter. Each of these record results uses a
specialized reader with its own controls. For a seventh definition,
`zlibVersion`, see [the string experiment](#how-a-string-return-gets-its-address).

For the read-only reader the first obstacle was the `int` result for 76 definitions, `void` for
another 28 and a `long` parameter for eight. Of the 31 benchmark misses,
17 return `void`. These are reasons to prioritize signed results and
effects. Counts of first refusals give little information about the gain
from supporting one more type.
Handling the return type of an allocator still leaves the allocator.

| Other proof | Property for all inputs satisfying the call contract |
| --- | --- |
| [Three reductions](../../examples/c/reductions.hthr) | A single invariant rule connects indexed loads to folding the list. It gives agreement with a 16-lane checksum even on 32-bit wrap, a widening sum, and the sequential byte mixer. |
| [Population count](../../examples/c/count/source.hthr) | The builtin returns a signed `int` in 0–64. Widening is exact. The sum of set bits agrees modulo 2⁶⁴ with the existing Heather function, with no assumption that the mathematical count fits. |
| [Dot product](../../examples/c/dot.hthr) | Widens both loaded words **before** the product and gives the same answer as an eight-lane implementation, including on a shared input. |
| [Binary search](../../examples/c/binary.hthr) | Agrees for any valid prefix. For a sorted prefix, the returned `k` is at most `n` and, for every `i < n`, `xs[i] < key` exactly when `i < k`. |
| [zlib `compressBound_z`](../../examples/c/bound.hthr) | For every 64-bit unsigned `n`, returns `min(2^64 − 1, n + ⌊n/4096⌋ + ⌊n/16384⌋ + ⌊n/33554432⌋ + 13)`, even when intermediate additions wrap. This says how the function behaves. Showing that deflate always fits would need a proof about deflate. |

The zlib case uses the unchanged [`compress.c`](https://github.com/madler/zlib/blob/da607da739fa6047df13e66a2af6b8bec7c2a498/compress.c#L91-L99)
with its own headers. The two proofs share the mathematical specification.
They apply to two independently produced terms. No cross-logic equality or
claim of complete translation validation follows.

### What callers can rely on

* Supply live, aligned, initialized and stable views of the indicated
  element type starting at each pointer, with extents that fit the object
  and address space. Overlapping read views must agree. `const` alone
  cannot establish stability. The folds use exactly the supplied length.
  The searches and dot product allow longer views. A null pointer can stand
  for an unused empty view.
* A subscript past a view, uninitialized read, invalid shift or division
  by zero is a fault. An undersized view can fail even when the C object
  is larger. A bad label diagnoses the model. This set of errors is no
  definition of all C undefined behavior. The fixed order for pure operands
  suffices for the successful examples. It confers no priority on the first
  of two possible faults in C.
* The [controls](../../examples/c/check.py) check refusals and prove concrete
  executions, including short circuiting of `||`, an unchosen conditional arm,
  narrowing, scope, a wrong answer after inverting the search comparison
  and a fault after swapping the guard. Adding 1 to `4294967295UL` through an
  `unsigned long` argument gives 4294967296 on LP64 and 0 on LLP64.
  There is no target-independent graph for every function.
* [One caller](../../examples/c/caller.c) links the original search and
  checksum, each replacement separately and both together. On Linux x86-64
  GCC and Clang each ran the four combinations, 33,669 calls per executable.
  The [new entry point](../../examples/c/direct/search.hthr) uses the
  list's length as the search bound. Its generated C interface takes a
  pointer, count and byte, as in the original. The script checks both
  headers against the caller's prototypes and rechecks the generated
  Heather proofs. The tests exercise the caller, headers, linker and ABI.
  The caller and C checksum object have no machine proof in this experiment.

### A copy that changes its caller's memory

The [original loop](../../bench/programs/copy_bytes/copy_bytes.c) returns
`void`. Representing each argument by an input list would lose the effect
that the next call sees. In [the byte model](../../examples/c/store/space.hthr),
a pointer is null or an allocation identity and byte offset. Allocations
can be absent, live and read-only, or live and writable. A live byte
can be uninitialized. Liveness and permissions stay fixed during a call.
[Procedures](../../examples/c/store/procedure.hthr) share the scalar
expression rules with the read-only machine. Each statement reads the
current memory. Both the Clang import and Heather's independent parse
include the index, stored expression, pointer identities, `const` and
`restrict`. The procedure reading requires a disjointness contract for
this copy. There is no general semantics of `restrict` in the experiment.

[`Valid::copies`](../../examples/c/store/copy.hthr) covers any fitting
length. The source has to be readable and initialized. The destination
has to be writable, even if none of its bytes have a value yet. Two
disjoint ranges of **one** allocation work. For each copied position the
proof establishes the original source byte at the destination. It also
establishes the source still contains its input and a
[frame](../../examples/c/store/frame.hthr) for **every** address outside
the destination. Zero length needs no access, including at null or one
past the end. For an unrestricted forward loop the
[overlap example](../../examples/c/store/controls.hthr) copies three bytes
from position 0 to position 1 in `[1,2,3,4]`. The result is `[1,1,1,1]`.
The second and third loads see prior stores. The controls also exercise
expired storage, missing initialization and an attempted read one past
the end.

[A real overlapping loop](c-libuv-shift.md) in libuv expands `::`
in an IPv6 address. Heather reads the loop and three alternatives
from the expanded translation unit. It proves when each edit preserves
the whole buffer. A [second check](../../examples/c/move/capture.hthr)
starts at the guard in each original file. GCC moves one byte per
turn. Clang can bypass the loop, move two bytes per turn or move all
eight bytes in a word. The proof shows when each path runs. Clang's
jumps skip three relocations, all of which changed bytes in the
[linked executables](../../examples/c/object/linked.hthr). The same
memory relation works on all paths. These results leave the surrounding
parser open. Across 32 links through the
public API, 138,816 of 2,744,064 calls changed the address, all from
the edit that cleared too many bytes.

[The bounded string copy](c-libuv-strscpy.md) shows a different issue.
The loop may have supplied its own next input byte. Scanning first
changes what is read. Heather checks the complete original routine
through return in the ELF and COFF builds. For the edit, it proves an
exact test in terms of the input bytes. The test admits 5,937 of 8,943
rightward overlaps in the corpus. If the caller discards the return
it admits 544 more. Both versions have been exercised on every one of
those inputs, including the rejected cases where the results differ.

In [libuv's `uv_err_name_r`](c-libuv-errname.md) all 85 copies
read static literals. The caller itself discharges the replacement
condition. Starting at the public entry, Heather checks which case
the original linked machine code selects, the call to the selected
copy and both returns. The same proof works when the two functions
come from different compilers. For the remaining input words we
prove arrival at the formatter with the specified arguments.
The return theorem on those inputs retains a formatter premise.

The [caller](../../examples/c/copy_find.c) is a separate translation unit.
Its [import](../../examples/c/store/caller.hthr) includes both prototypes
and the exact forwarded arguments. The first call writes the destination.
The second searches **that destination**, using the new contents. The
[execution proof](../../examples/c/store/readback.hthr) constructs a run
and characterizes all completed successful runs under the contract. Its
result is the first occurrence in the original source or the length.
Changing the call to search the source would give the same test answers.
Keeping the old import while making that change to the bytes fails the
parse equality.

[Swap the search](../../examples/c/store/source.hthr) for the existing
64-byte search without changing the heap or returned index. Then
[swap the copy](../../examples/c/store/replace.hthr) for the existing
Heather buffer routine. That second step **adds a precondition**. Its
input type requires initialized destination bytes. With that premise
the proof recovers an original run for every run of the double
replacement, with the same result and pointwise equal final memory.
A caller using fresh, uninitialized storage can use the first substitution.
Giving it the second one would require a stronger implementation contract.
This is a concrete reason to keep uninitialized storage distinct from zeros.

### Keep the call, then replace the callee

The second zlib function illustrates a difference between preserving behavior
and actually replacing an implementation. Its public `compressBound` takes
and returns `uLong`. It calls `compressBound_z`, casts the result back to
`uLong` and returns all ones if that narrowed the value. The same C text
gives two different programs.

| Profile | Argument to the callee | Test after the call | Result for input 4294967295 |
| --- | --- | --- | ---: |
| [LP64](../../examples/c/zlib_graph.hthr) | The same 64 bits | Compares the result to itself | 4296278153 |
| [LLP64](../../examples/c/zlib_llp64.hthr) | Zero-extend 32 to 64 | Truncate to 32, widen to 64, compare with the original | 4294967295 |

The reader follows the declaration chain to each definition in this
translation unit, with an explicit slot for each imported prototype.
It accepts direct calls in initializers and assignments to locals. Arguments
are pure expressions or unchanged views. Recursion, an unavailable body, an
unsupported callee and nested side effects stop the import.

The [linking rule](../../examples/c/calls.hthr) keeps caller and callee
separate. The caller evaluates the arguments and waits. Resuming requires
evidence that this implementation, given *these* values, reached a result
or fault. A return initializes the destination and a fault propagates.
The test that passes an empty array through a call demonstrates this. The
proof of determinism extends through a call. One linked function can supply
the behavior used by the next caller.

[Both wrapper proofs](../../examples/c/wrapper.hthr) discharge this premise
using `Bound::saturates`. The result for each width is the unbounded formula
capped at the largest `uLong`. [A Heather replacement](../../examples/c/size.hthr)
compares the overhead with the remaining room **before** adding it.
[The substitution proof](../../examples/c/replacement.hthr) shows the new
implementation supplies every result the old one produced. By
`Function::relink` every completed calling execution has the same outcome
with the replacement. The original proofs give a successful return on
every input. Determinism rules out an extra outcome. None of this presumes
that a shared object resolves the symbol as intended.

We built zlib with CMake, including the generated headers, and imported
`compress.c` from both the static and shared compile commands. GCC 14,
Clang 22 and MinGW GCC 14 used GNU17. GCC 15 and 16 used GNU23. The MinGW DLL command supplied include
paths in a response file and inherited `dllexport` from a header. The reader
records the declaration of that attribute separately. The twelve imports gave
one callee and the two expected wrappers.

In the Linux Release builds, disassembly of `compressBound` showed a
jump through the procedure linkage table with GCC. Clang inlined the size
calculation. Rebuilding Clang with `-fsemantic-interposition` restored the
jump. A linker test which only compares return values could pass without
ever calling the replacement. The [experiment](../../examples/c/zlib_build.py)
therefore also checks which symbol glibc bound.

The same [C caller](../../examples/c/zlib_caller.c) linked with and without
the replacement for each of the five Linux builds. All ten runs returned
the expected pair of answers on 34,780 inputs, including neighbors of
18,441,115,742,217,722,098, the first 64-bit input at which the unbounded
formula reaches `UINT64_MAX`. This is 695,600 calls checked against Python
integer arithmetic. The dynamic binding check distinguishes the four builds
that actually use the new callee inside the wrapper from the one that
does not.

Under Wine 10 the same caller linked against MinGW's static zlib archive
and against the DLL passed 34,813 pairs each, including the 32-bit
saturation boundary at 4,293,656,835. We checked that only the second
executable imports the two functions from that DLL.
At `n = 4294967295`, the direct 64-bit answer is 4,296,278,153. On Linux
the wrapper returns the same value. On Windows x64 the result of the
wrapper is capped at 4,294,967,295. The caller checks the widths from
the actual zlib header at compile time.

### A per-function check on an optimized library

An engineer should be able to ask what was proved about a particular
function, including the cases where no proof was attempted. Start with
[the table of results](c-zlib-functions.md). The
[inventory tool](../../examples/c/audit.py) can run on other POSIX
compilation databases. The [machine checks](../../examples/c/zlib_audit.py)
are specific to the builds below.

For each translation unit, enumerate definitions in the main file,
including local functions. Match each to its object by the compilation
entry and look for a text symbol with the same name. Retain the expansion
and type assumptions of each selected definition. The other definitions
get a first reason the importer stopped, even for functions the optimizer
removed or renamed. A missing object, a command we cannot repeat and a
missing symbol are three different results.

| x86-64 CMake Release build | Definitions | Same name in object | Checked bodies | Checked jumps |
| --- | ---: | ---: | ---: | ---: |
| GCC 14, shared | 159 | 130 | 6 | 1 |
| GCC 14, static | 159 | 130 | 7 | 0 |
| GCC 15, shared | 159 | 130 | 6 | 1 |
| GCC 15, static | 159 | 130 | 7 | 0 |
| GCC 16, shared | 159 | 129 | 6 | 1 |
| GCC 16, static | 159 | 129 | 7 | 0 |
| Clang, shared | 159 | 131 | 7 | 0 |
| Clang, static | 159 | 131 | 7 | 0 |
| Clang with `-fsemantic-interposition`, shared | 159 | 131 | 6 | 1 |
| Clang with `-fsemantic-interposition`, static | 159 | 131 | 7 | 0 |
| MinGW-w64 GCC, DLL | 160 | 131 | 7 | 0 |
| MinGW-w64 GCC, static | 160 | 131 | 7 | 0 |

All 180 compilation entries had source and objects. Each compiler used
`-O3 -DNDEBUG`, with `-fPIC` also used for the shared Linux builds.
MinGW added `gzopen_w`. Comparing shared objects from GCC 14 and Clang 22,
126 of 159 definitions have a matching name under both compilers. Four
have one only under GCC, five only under Clang and 24 under neither. GCC also
emitted `gz_comp.constprop.0` and `pqdownheap.constprop.0`. Matching on
names alone loses real code. Conversely a wrapper can keep its name
and lose its call.

We extracted the raw symbol ranges and compared them **before relocation**.
Of those 126, just 11 had identical bytes. Five had different bytes at the
same size. The other 110 changed size. Even GCC 15 and 16 had just 43
identical bodies among 129 matching names. `gz_avail` lost its same-named
symbol in GCC 16. The table shows the other pairs too. Two identical
displacements can refer to different symbols, and two different instruction
sequences can implement the same source behavior. None of the proofs
uses a digest as evidence of correctness.

**What a proof label requires**

1. Re-import the definition using that entry's preprocessor and have
   Heather parse the quoted bytes. For the three unsigned functions
   compare the graph to the one used by the proof. The [interface](../../examples/c/zobject/interface.hthr)
   specifies the parameter bits, the observable result bits and the
   callee environment. Require both a run of the graph and an execution
   of the structured statements with the value in the result register.
   For `gzeof`, `gztell64` and `gzbuffer` check the decision trees, signed
   and unsigned expressions, field accesses and layouts described below.
   For `zlibVersion` read a string expression, concatenate its parts and
   supply the single terminating zero.
2. Embed the complete relocatable object in a Heather definition.
   [Check a unique ELF symbol](../../examples/c/object/symbol.hthr),
   section, offset, size and relocation records. For
   [COFF](../../examples/c/object/files.hthr) skip auxiliary records and
   use the instruction length from the proof, since there is no function
   size in the ordinary symbol row. For a body with no relocation, refuse patches overlapping any byte of
   the instructions, including a patch that starts before them. For a jump
   or an address calculation, require the particular relocation instead.
   The examples only need ELF PC32 and PLT32 and COFF REL32 patches
   on these functions.
3. Check x86 decoding for the identified instruction sequence. Prove
   [eventual return](../../examples/c/zobject/contract.hthr) under the
   execution rights, CPU features, placement and call hypotheses. For the
   original bodies, the return address must be readable and valid and
   the direction flag clear. The proof gives the result, return to
   the caller, stack adjustment, effect on memory and preservation of
   vector registers. RAX, RCX, RDX and RSP may change. For the System V
   setter allow RSI too. The three unsigned bodies access data memory
   only to return. The jump cases additionally read a linkage slot.
   The two observers read the live state conditionally. `gzeof` also
   preserves RCX and RDX. Only `gzbuffer` can write to memory.
   `zlibVersion` computes an address. Check the data at the linked
   destination separately.

GCC's 47-byte `compressBound_z` adds 13 early and selects all ones on
unsigned wrap. Clang's 50-byte version adds 13 last and selects the sum
when it didn't wrap. [Modular reassociation and the comparison
proof](../../examples/c/zobject/value.hthr) connect both instruction
orders to the source computation. The 47 bytes from GCC 15 and 16 differ
from GCC 14 at offset 17. In the `lea` instruction the base and index swap.
A [separate execution proof](../../examples/c/zobject/run.hthr) uses
commutativity of addition. The checker identifies this case from the
actual bytes. Compiler versions only label the results. For MinGW,
[the 32-bit wrapper](../../examples/c/zobject/win64.hthr) starts by
writing ECX to itself. The proof allows arbitrary high bits in RCX at
entry. [The bound on a 32-bit input](../../examples/c/zobject/narrow.hthr)
explains why the inlined calculation can drop the 64-bit wrap test and
just cap the result at `UINT32_MAX`. The 6-byte `gz_intmax` returns a
constant in all twelve builds.

For the four five-byte wrappers Heather checks `e9 00 00 00 00` with
`R_X86_64_PLT32` against `compressBound_z` at offset one and addend −4.
Treating the placeholder displacement as executable would jump to the
wrong place. The host tools `objdump` and `readelf` locate the linked
jump, its target in the procedure linkage table and the corresponding
dynamic relocation. The proof [follows both jumps](../../examples/c/zobject/dispatch.hthr)
using the observed linked bytes, at any admissible load address. It reads
the slot from the calling state. The original proof requires the callee
bytes to be present where the slot leads.

The [replacement proof](../../examples/c/direct/redirect.hthr) instead
uses the generated object theorem. It starts at the **same wrapper**,
requires the slot to lead to the linked Heather entry and proves a normal
return with the value specified by the expanded wrapper using either
callee. It preserves caller memory outside the private stack frame.
We check the exact emitted object and header against the generated proof.
This is conditional on installation. The extraction of bytes from the
linked library, the linker's calculations, lazy resolution and the dynamic
loader have no proof here. A separate glibc binding observation tests the
installation. The inlined Clang wrapper gets no replacement label.

### Why the missing write-mode test is correct

[`gzeof` in `gzlib.c`](https://github.com/madler/zlib/blob/da607da739fa6047df13e66a2af6b8bec7c2a498/gzlib.c#L499-L510)
is a better test of this idea than a constant return. C checks for a null
handle, casts the public pointer to the enclosing private state, rejects
modes other than read and write, then returns `past` in read mode and
zero otherwise. **Both compilers eliminated the write-mode comparison.**
A caller in write mode gets zero from the last conditional anyway.

| Ordinary x86-64 layout | Linux | MinGW-w64 |
| --- | ---: | ---: |
| Public `struct gzFile_s` | 24 | 24 |
| `z_stream` | 112 | 88 |
| `gz_state` | 248 | 224 |
| Offset of first public member `x` | 0 | 0 |
| Offset of signed `x.pos` | 16 | 16 |
| Offset of signed `mode` | 24 | 24 |
| Offset of signed `past` | 92 | 92 |
| Offset of signed `skip` | 112 | 112 |
| Offset of `strm` | 136 | 136 |

Sizes and offsets are in bytes. All three structs are eight-byte aligned.
The private state embeds the stream at the end. The variation in `uLong`
affects that stream without moving either load. For **each build entry**
[the adapter](../../examples/c/gz_records.py) selects the three declarations,
checks typedefs and records the intervals in the preprocessed input.
The [declaration reader](../../examples/c/record/declaration.hthr) parses
the complete field lists. Heather computes the ordinary layouts in dependency
order, using [existing ABI rounding](../../lib/native/c_abi/layout.hthr).
It [proves](../../examples/c/record/ordered.hthr) fields are ordered,
contained and aligned for positive alignments. The
[compiled probe](../../examples/c/record/probe.c) uses the same driver
and flags. All 45 sizes, alignments and offsets are compared by reduction.
The probe also checks the integer types and both pointer aliases.
A different packing mode that changes even an unused field's offset
would fail the comparison.

The [observer reader](../../examples/c/record/observer.hthr) handles a
narrow family of functions with a nullable public handle, one local
pointer to the private state, guarded returns, short-circuit `&&`,
comparisons and a conditional result. It resolves typed member names
against the layout, checks the cast of the actual parameter and refuses
uninitialized pointer uses. Both comparisons survive in the
[parsed tree](../../examples/c/record/source.hthr). The proof simplifies
the result for **every** immutable field view, including absent values.
It requires no binary arithmetic on signed integers. Returning a negative
`int` preserves its exact low 32 bits.

GCC and MinGW use a 28-byte sequence with a jump to the load. GCC 16
moved the zeroing instruction to the path that returns zero. Clang uses
20 bytes and branches around the load. [Following each branch](../../examples/c/record/execute.hthr)
proves the same answer, preserved memory, preserved vectors and all
general registers except RAX and RSP unchanged after a normal return.
No object rights are needed for null. Otherwise only four readable bytes
of `mode` are needed until it equals 7247. Only that case needs four
readable bytes of `past`. The [heap version](../../examples/c/record/heap.hthr)
takes a live record, aligned and in bounds. It gets the words from the
[byte relation](../../examples/c/transfer/word.hthr). The caller owes the
actual enclosing type, lifetime and initial-member relationship. The
layout check alone cannot turn an unrelated public header into a valid
private state. The model excludes concurrent mutation, volatile fields,
packed objects and bit-fields.

A [separate C caller](../../examples/c/record/caller.c) passed 65,548
queries in each of the twelve libraries, 786,576 total. It checks null,
every mode from −32768 to 32767, integer limits and negative return
values. It also writes a real gzip stream, reads exactly the last byte
and then reads past it. Only the latter read sets EOF. These calls test
linking and interaction with the rest of zlib. The proof covers the
observer itself, leaving stream creation and file I/O outside its scope.

### One addition in three semantics

[`gztell64`](https://github.com/madler/zlib/blob/da607da739fa6047df13e66a2af6b8bec7c2a498/gzlib.c#L446-L457)
returns −1 for a null handle or an invalid mode. In read or write mode it
returns `state->x.pos + (state->past ? 0 : state->skip)`. The two
offsets are signed 64-bit integers in both builds. What does a proof of
that addition have to establish?

We set up a read handle with position `INT64_MAX` and varied two fields.
All three systems used the actual definition. The columns correspond to
different ways of giving it meaning.

| `past` | `skip` | Cerberus, C11 | Heather, signed range required | CompCert Clight |
| ---: | ---: | --- | --- | --- |
| 0 | 0 | Maximum | Maximum | Maximum |
| 0 | 1 | Undefined at line 457 | No defined result | Minimum |
| 1 | 1 | Maximum | Maximum | Maximum |

The [Cerberus experiment](../../examples/c/check.py) includes `gzlib.c`
in a small driver. It checks the exact diagnosis
`UB036_exceptional_condition` at columns 12 to 58 in the second case.
For ISO C, see [N1570 section 6.5 paragraph 5](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf).
The [Heather reader](../../examples/c/position/expression.hthr) resolves
the nested field, checks the type and keeps the right arm conditional.
[`Definition::overflow`](../../examples/c/position/result.hthr) shows
why the second call has no defined result. When `past` is nonzero the
proof does not even require `skip` to be initialized.

CompCert deliberately gives more programs a meaning. Its
[addition](https://github.com/AbsInt/CompCert/blob/v3.18/cfrontend/Cop.v#L679-L694)
wraps here. See the [manual](https://compcert.org/man/manual.pdf#page=46).
[`at_maximum`](../../examples/c/rocq/Boundary.v) starts from arbitrary
memory, allocates 248 bytes, stores four fields and proves a Clight
execution of the exported function for the last two rows. It returns the
indicated value with no events and leaves that memory unchanged. The
[general theorem](../../examples/c/rocq/Position.v) covers the first row
too. Its `exact_sum` lemma uses the extra range hypothesis needed for
mathematical addition.

For the machine proof we require this range **only on the path that
adds the skip**. [`At::mapped`](../../examples/c/position/heap.hthr)
gets each field from bytes of one live allocation on that path. GCC
checks read mode first. Clang checks write mode first and adds the
position to the selected value. GCC 16 changed which return instruction
the branch takes. [All four encodings](../../examples/c/position/code.hthr)
meet the same contract. [`pending_result`](../../examples/c/position/machine.hthr)
equates the signed value in RAX to the mathematical sum.

The [compiled caller](../../examples/c/position/caller.c) uses only
defined sums. It checks the signed limits, invalid modes, an unwritten
`skip` on the bypass path and a real stream before and after a pending
seek, a write, EOF and rewind. It passed 65,552 calls per build,
786,624 across twelve builds. The overflow row is a constructed state in
the semantics experiments. We have no evidence that public zlib calls
can produce it. The difference concerns the source contract and gives
no evidence of a compiler error.

### What if the compiler skips a read before a store?

[zlib's `gzbuffer`](https://github.com/madler/zlib/blob/da607da739fa6047df13e66a2af6b8bec7c2a498/gzlib.c#L322-L343)
takes a handle and an unsigned request. A null handle, invalid mode,
buffer already allocated or request too large to double gives `-1`
and no write. On success it returns zero and sets `want` to the larger
of eight and the request. The name `size` denotes both the parameter
and a different member of the state. Changing the parameter in C must
leave the member alone.

[The reader](../../examples/c/record/setter.hthr) resolves fields in the
actual declarations, distinguishes the parameter from a member and
checks a guarded series of returns, assignments and a final store.
It refuses a signed destination and a signed left operand for this shift.
A [second example](../../examples/c/buffer/controls.hthr) uses different
fields, offsets and return values. An invalid shift gives no result.

The interesting path starts with a valid mode and a request of 2³¹ or
more. C first reads `state->size` at byte 40. GCC does too, then tests
if doubling the unsigned input made it smaller. Clang sees that the
high bit suffices. It can reject the request **without reading the
field**. This works for ordinary memory. A volatile read or an event
observed by another thread would require a different proof. The
[precondition](../../examples/c/buffer/view.hthr) still requires
initialized `size` for a valid mode because the C executes the load.

At the other end of the range GCC keeps the request from eight up.
Clang keeps it from **nine** up and supplies eight otherwise. These
[arithmetic proofs](../../examples/c/buffer/select.hthr) allow arbitrary
upper halves in the incoming register. The
[three instruction sequences](../../examples/c/buffer/code.hthr)
include Windows, where the arguments are in RCX and RDX and RSI is
nonvolatile.

On the successful path [the caller](../../examples/c/buffer/input.hthr)
must permit a four-byte store at byte 44, disjoint from the return
address. It need never initialize `want`. The [machine
proof](../../examples/c/buffer/machine.hthr) gives an updated view of
the **same live allocations**. An alias of `want` can
[read back](../../examples/c/buffer/heap.hthr) the new value. Every
other byte is preserved. This last machine guarantee includes padding.
Portable C code cannot generally count on padding keeping its value
after assignment to a member (C11 clause 6.2.6.1 paragraph 6).

The [observer theorem](../../examples/c/buffer/observers.hthr)
uses the actual readings of `gzeof` and `gztell64` under the same
declarations and layout probe. Both give exactly the same result on
the new heap as on the old one. If a required field was uninitialized,
the write cannot turn a missing result into a successful read. This is
a theorem about evaluating the other two **source** definitions on the
returned heap. It does not simulate a second machine call.

A [compiled caller](../../examples/c/buffer/caller.c) kept a pointer
to the field, compared the entire state against its expected bytes and
also used real streams before and after allocation. Extreme requests
only went to the synthetic states. It passed 327,686 calls per build
and 3,932,232 in all.

### What translation validation can catch

**Could this comparison detect a wrong answer?** In a private copy, change
only the source constant 13 to 12, then compile it with the GCC command.
The name, signature and instruction count survive. Heather
[proves a disagreement](../../examples/c/zobject/control.hthr) at input
zero. The changed machine code returns 12, while the original function
returns 13 and cannot return 12. This is a deliberate change by the test.
We found no compiler discrepancy in the covered cases.

This approach is a small instance of **translation validation**. The
closest production precedent is [Sewell, Myreen and Klein's work on
seL4](https://trustworthy.systems/publications/nictaabstracts/Sewell_MK_13.abstract).
The [Isabelle export](https://github.com/seL4/l4v/tree/master/proof/asmrefine)
relates the C semantics to a graph. A proof-producing HOL4 tool supplies
a graph for the binary. [SydTV](https://github.com/seL4/graph-refine)
uses SMT to discover and check refinement arguments between graphs,
including differing loops. The reusable insight is to separate the two
exports from the search for correspondences. The
[deployed result](https://sel4.systems/Verification/proofs.html) depends
on the verified configuration. For an intermediate comparison,
[smtgcc](https://github.com/kristerw/smtgcc) checks GCC IR before and after
optimization passes. [Alive2](https://github.com/AliveToolkit/alive2) checks
bounded refinement in LLVM IR. A failure there can help localize an issue.
Success still leaves the front end, instruction selection, ABI and linking
to check. A useful next automation
in Heather would propose a relation at loop heads, then emit obligations
for entry, every path back to a head, progress and exits. The checker
could reject bad proposals without trusting the search.

Three other experiments in the literature help separate the stages.
We reviewed the following work without running those tools.

| Comparison | What to borrow | What would still be missing here |
| --- | --- | --- |
| [Counter](https://sorav.compiler.ai/pubs/counter.pdf) and [Rose and Bansal on local allocations](https://sorav.compiler.ai/pubs/oopsla24.pdf#page=26) | Search for relations between different program points. Relate the lifetime of a local variable to intervals of stack addresses. The latter paper reports refinement for 45 of 54 procedure pairs with the full-interval encoding. It tested 32-bit x86 at `-O3` with Clang 12, GCC 8.4 and ICC 2021.8 and disabled interprocedural analysis. | The starting point is unoptimized IR. The translation of C expressions, a 64-bit ABI and linking still need justification. The procedure pairs were a selected suite. The fraction says little about zlib coverage. |
| [ARM-TV](https://web.ist.utl.pt/nuno.lopes/pubs/armtv-oopsla25.pdf#page=9) | Compare LLVM IR with AArch64 code lifted back into IR. The authors adapt Alive2 to assembly memory and check stack alignment, callee saves and unspecified register contents. Include the equivalent obligations in each Heather call proof. Our [alignment experiment](c-zlib-migration.md#what-if-the-callee-needs-stack-alignment) shows why checking return values alone falls short. | The AArch64 rules cannot determine the required x86 stack residue. An IR input also leaves the translation from expanded C outside the check. |
| [Trivet](https://arxiv.org/abs/2609.19583), a 2026 preprint | Divide each LLVM transformation into routine obligations and proof search. Check both refinement and counterexample claims in Lean. This suggests a way to propose invariants without trusting the proposer. | Its [stated scope](https://arxiv.org/pdf/2609.19583#page=8) is integer instructions, single-block changes and restricted loops. The SQLite writes would require memory. Lean proofs do not transfer directly into K1. |

### From an actual object to the search result

The [object experiment](../../examples/c/object) runs on four fresh builds
of the unchanged `find_byte.c` at `-Os`. The older
[object design](../native/verified-drop-in-equivalence-design.md) describes
another toolchain. The present K1 experiment has no dependency on that lifter.

| Driver | File | Code preceding any padding | Pointer, count, byte |
| --- | --- | ---: | --- |
| GCC 14.2 | ELF64 | 18 bytes | RDI, RSI, DL |
| Clang 19.1.7 or 22.1.8 | ELF64 | 24 bytes | RDI, RSI, DL |
| MinGW-w64 GCC 14.2 | COFF | 19 bytes | RCX, RDX, R8B |
| Clang 19.1.7 or 22.1.8, MSVC target | COFF | 25 bytes | RCX, RDX, R8B |

1. Pass the **whole file** to Heather. [Find the symbol](../../examples/c/object/files.hthr)
   with the existing [ELF reader](../../lib/native/elf/parse.hthr) or a
   narrow query on [COFF](https://learn.microsoft.com/en-us/windows/win32/debug/pe-format).
   Require an external function at offset zero in an executable `.text`
   and no relocation targeting it. These queries are sufficient for these
   files. The single-function ELF query accepts the first matching name.
   These queries do not validate arbitrary input or determine how a linker
   will resolve it.
2. Check `Recognized` by reduction. The extracted bytes have to equal the
   [instruction bytes](../../examples/c/object/program.hthr) plus the given
   suffix. MinGW supplied 13 trailing NOPs. Check the instructions against
   the x86 decoder. The four control objects with unresolved calls all
   failed the section query. Different compiler builds may require another
   proof even if they implement the same source.
3. [GCC](../../examples/c/object/gcc.hthr) tests the bound at the loop head.
   [Clang](../../examples/c/object/clang.hthr) first handles zero and then
   tests the bound at the tail. Each proof keeps a reachable state of
   [the imported loop](../../examples/c/object/scan.hthr) and the remaining
   count. Each read is licensed and each back edge decreases that count.
4. [`implements`](../../examples/c/object/link.hthr) proves eventual return,
   the graph's answer in RAX, the first-match property and agreement with
   the existing 64-byte search. It preserves memory, vector registers and
   the other general registers except RSP. [`on_machine`](../../examples/c/object/machine.hthr)
   lifts this to Heather's x86 machine under its `Stands`, `Undisturbed` and
   memory rights hypotheses.

That chain assumes the extracted section is present verbatim at entry.
It also needs the [call conditions](../../examples/c/object/call.hthr),
including readable data agreeing with the byte view, the return address
on the stack and a clear direction flag. The small leaf functions never
use home space or unwind. General Windows ABI support, a COFF linker, OS
loading, compiler correctness, correspondence to ISO C and execution on
a Windows host are all outside this theorem. A useful consequence is that
even an error in the source importer could not change the *first-match
specification* proved about these code bytes.

For an execution check, `check.py --wine` links **the same two COFF
files** with a MinGW caller and the C checksum. Both executables passed
33,669 calls apiece under Wine. The run tests the linked program. It
doesn't establish that a Microsoft toolchain would make the same choices.

### Same caller contract for different files

On Linux, `check.py --objects --native` brings the object proofs together.
The [paired theorem](../../examples/c/direct/paired.hthr) quantifies over
the original machine call and a separate call of the replacement. In the
first the input is the specified readable range at RDI, the count in RSI
and the low byte of RDX. The second has the same **contents**, length
and key according to Heather's existing System V argument relation. The
memory and load addresses can differ. Use the full view of exactly `n`
bytes for this comparison.

* For the original file, use the recognition result and `implements`.
* For the replacement, check the generated [`Elf::Exported`](../../lib/native/object/exported.hthr)
  theorem, the actual file and header bytes, and
  [specialize](../../examples/c/direct/call.hthr) to the three-argument call.
  The export needs six words below its return address. One belongs to
  the entry frame and five to the computation it calls.
  Both the stack and the buffer obligations are part of the hypotheses.
* [Project](../../examples/c/direct/returns.hthr) the native compiler's
  result into the same thread model. No buffer may change. The separation
  condition is automatic. The native postcondition gives the result word,
  the saved registers, the return address and memory outside the frame.

The conclusion includes the result of the checked source text and an
`Eventually` theorem for **each** object. Both return normally, with that
same word in RAX, RSP advanced past the return address, the direction flag
clear and RBX, RBP and R12–R15 preserved. The original keeps all memory.
The replacement guarantees the same bytes outside its stack frame.
Equality of all scratch registers or of the storage used for return
addresses is unnecessary. The theorem assumes valid calls and loading for
each file. The next experiment checks a particular compiled caller and
the linked images too. OS loading remains a hypothesis.

### A builtin outside the common export dialect

[`count_bits.c`](../../bench/programs/count_bits/count_bits.c) uses
`__builtin_popcountll`. Both CompCert and Cerberus stopped on that input.
Clang's AST identifies an implicit builtin declaration and a function
type. The [importer](../../examples/c/read.py) checks the reference,
builtin attribute and signature. Merely declaring another function with
a similar name cannot supply the rule. Heather's reader has an explicit
reserved builtin and checks the call on the expanded text. The result is
an `int`. The bound of 64 justifies its conversion before adding to the
unsigned accumulator.

With `-Os -mpopcnt` the two ELF symbols are each 27 bytes and the two
Windows bodies each 28 bytes before padding. [The loop proofs](../../examples/c/count/file.hthr)
require the POPCNT CPU feature. They use little-endian eight-byte loads
and a [lemma for any word width](../../examples/c/count/positions.hthr)
relating the x86 specification's list of set positions to Heather's
population count. They reach a normal ABI return with unchanged memory.
The loop invariant links each iteration to a reachable state of the C
graph. The final result also holds of the independently read structured
program. A change of stride from eight to four in a readable object
fails recognition. This particular check only says the old proof no
longer applies. The four objects passed 24,770 calls apiece, 99,080
total, including the two Windows objects under Wine.

### A store, a library optimization and a linked caller

There are three distinct layers of machine evidence for the copy.

1. **The loop.** GCC `-Os` and freestanding Clang `-Os` emit different
   read, write, increment and test sequences. The Linux bodies are
   19 and 22 bytes, the Windows bodies 21 and 24 bytes before padding.
   [The object proof](../../examples/c/transfer/file.hthr) takes the
   full ELF or COFF file. Its [address map](../../examples/c/transfer/layout.hthr)
   is injective on live allocation bytes. Disjoint logical ranges give
   disjoint machine ranges, including for two slices of one allocation.
   A [refinement proof](../../examples/c/transfer/refinement.hthr)
   reestablishes the relation for every initialized live byte after the
   stores. The machine theorem also describes memory outside the live
   heap, preserves the return slot and accounts for additional Windows
   nonvolatile registers. At count zero no buffer permission is needed.
2. **The hosted build.** Optimizing a loop can replace it by a call to
   another function. The `-O3` checks refuse three objects with unresolved
   `memcpy` references. For the two Linux ones, link a specific hidden
   [assembly implementation](../../examples/c/transfer/memcpy.S)
   matching [an existing proof](../../lib/x86/Thread/Programs/Memcpy.hthr).
   The GCC wrapper tests for zero then jumps to the callee. The Clang
   wrapper branches directly to it on nonzero. The check
   [reapplies each PC-relative relocation](../../examples/c/transfer/relocate.hthr)
   to the original bytes, checks the names and addresses and compares
   with the [executable load segment](../../examples/c/transfer/linked.hthr)
   in the new shared object. The path proof handles both the early return
   and the jump. It consumes no instructions from the intervening padding.
   There is no proof here of an arbitrary system `memcpy`, dynamic dispatch
   to another implementation, or the unresolved MinGW call.
3. **The original caller.** Compile `copy_find.c` at `-O2` in a third
   translation unit. Link its unchanged object, the byte loop and the
   scalar search in one shared library using `-Bsymbolic`. GCC uses
   35 bytes for the caller. Clang uses 36. Both save three registers,
   call the copy, forward the destination, length and sought byte,
   restore registers and tail-jump to the search. Heather
   [checks the inputs, relocations and linked bytes](../../examples/c/caller/files.hthr)
   and [follows both transfers](../../examples/c/caller/run.hthr).
   The proof establishes the search's input from the *machine effect*
   of the copy. It gives both the first-match index and the C heap
   after the call. Machine memory outside the destination and private
   stack is preserved.

Now keep each compiler's caller and copy objects fixed. Replace only
`find_byte.o` by the native Heather search and link again. Its entry
is 366 bytes into a 386-byte code section starting at offset 64 in
the combined text. The tail displacement changes. The
[entry proof](../../examples/c/caller/entry.hthr) supplies the native
compiler's precondition at that address. The
[replacement theorem](../../examples/c/caller/replace.hthr) uses the
actual relocated image and generated proof. No premise asserts that the
new call already satisfies the search specification.

[Compare the runs](../../examples/c/caller/compare.hthr) with the same
logical allocations, source and destination offsets, initial contents,
count and byte. Even with different concrete addresses, entry registers
and private stack contents the return values agree, the final logical
heaps agree, and the bytes agree at corresponding initialized live
addresses. The compiled caller proof requires valid non-null ranges
even for zero length. The original needs 32 writable bytes below the
stack pointer. The replacement needs a writable 56-byte interval
including the return slot, appropriate CPU features and an aligned
code address in the modeled range. Both need a readable return
address, clear direction flag, the stated memory permissions and
separation of the stack from live data. See [the machine theorem](../../examples/c/caller/machine.hthr)
for the undisturbed execution assumption.

[Concrete readback tests](../../examples/c/readback.c) ran 33,666
calls in each of 23 builds, **774,318** total. Eighteen ran on Linux and
five under Wine. Four are the exact linked caller images just described.
Other tests include null with length zero and calls through the host
runtime. A passing test outside the formal preconditions does not
enlarge a theorem.

### Where a complete translation unit gets in the way

For a second real project we built [libuv 1.52.1](https://github.com/libuv/libuv/tree/1cfa32ff59c076ffb6ed735bbc8c18361558661f)
as a static library. The Linux builds use `-O3 -std=gnu11` and
`-fno-strict-aliasing`. These are CMake builds of the same checkout.
Both Windows builds select a different set of source files.

| Build | Main files | Definitions | Same name in object | Whole expansions accepted by our Clang invocation | Checked bodies |
| --- | ---: | ---: | ---: | ---: | ---: |
| GCC 14.2, Linux | 35 | 689 | 526 | 0 | 24 |
| Clang 22.1.8, Linux | 35 | 689 | 524 | 35 | 24 |
| MinGW-w64 GCC 14.2, Windows x64 | 37 | 708 | 565 | 2 | 23 |
| Clang 22.1.8 with MinGW-w64, Windows x64 | 37 | 708 | 574 | 37 | 23 |

The first MinGW build **did not compile**. At
[`src/win/util.c:630`](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/win/util.c#L630)
the driver objected to passing `const char **` where `char **` was
expected. [GCC 14 treats incompatible pointer types as an error](https://gcc.gnu.org/gcc-14/porting_to.html).
We left the source unchanged and added
`-Wno-error=incompatible-pointer-types` for both Windows builds. The
warning is still present. These proofs cover other functions.
They give no justification for that conversion or the rest of the build.

For the Windows Clang inventory we used the recorded warning flags,
retaining seven warnings across four translation units. A separate
pass using the importer's usual `-Werror -Wuninitialized -Wvla`
accepted 35 of 37 files. That stricter pass also objected to the
pointer types at [`src/uv-common.c:960`](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/uv-common.c#L960).
Compiling a definition and admitting it to a proof are separate decisions.

An important limit showed up **before reading any body**. The Linux
GCC expansions include system declarations involving `_Float32`. Clang
22 refused them. With MinGW there were disagreements about intrinsics
such as `__rdtsc`. Here "accepted" requires the exact saved expansion,
our selected target and language flags, and no diagnostics promoted
to errors. Re-preprocessing with Clang made the Linux files readable
but changed which declarations we were examining.

There is another way in. Use [`gcc -aux-info`](https://gcc.gnu.org/onlinedocs/gcc/C-Dialect-Options.html#index-aux-info)
on the driver's own expansion. [The catalogue reader](../../examples/c/gcc_info.py)
recovers names, declarations and source lines even in these files.
For selected definitions, [match a unique interval](../../examples/c/leaves.py)
using file, line and name. With Clang's own expansion take the source
interval from its tree. In both cases feed the actual bytes of the
interval to Heather. This works when the dependencies are small enough
to account for explicitly. Header selection, matching intervals and
the surrounding type and pragma environment are still external.
Line directives can change presumed locations. Never use a declaration
alone to infer the body or to establish what it computes.

On Linux 514 functions had same-named code under both compilers. Only
**50** had identical unrelocated bytes, 30 had equal lengths with
different bytes, and 434 had different lengths. Twelve appeared only
under GCC, ten only under Clang, and 153 under neither. The
[comparison command](../../examples/c/matrix.py) checks the source
hash for each paired file, re-reads the original objects and reports
each side's proof status separately.

On Windows **557** definitions had matching symbol names in both
objects. Eight appeared only under GCC, 17 only under Clang and 126 in
neither. We could measure both ranges for **417**. The [COFF
reader](../../examples/c/coff_ranges.py) uses the [x64 unwind
table](https://learn.microsoft.com/en-us/cpp/build/exception-handling-x64?view=msvc-170)
where present. It follows the three `ADDR32NB` relocations in a
`.pdata` row to code and unwind data in the [object
file](https://learn.microsoft.com/en-us/windows/win32/debug/pe-format).
An unwind range can cover only part of a function. Leaf functions can
lack entries entirely. We also use a known length for a proved leaf,
requiring agreement where both lengths are available.

Of those 417 pairs, 394 had unwind ranges on both sides. For the
other 23, Clang lacked an unwind entry and the proof supplied the
extent. In total 28 pairs had equal raw bytes, 22 had differing bytes of
the same length and 367 differed in length. In 140 more pairs one side
remained unmeasured. Guessing from the next symbol would include
padding and sometimes unrelated code.

The [per-function CSV](c-libuv-functions.csv) has one row per target,
file and name. The 47 rows checked on both sides cover 24 distinct
function names and 25 file and function pairs. `uv_fs_get_system_error`
has two definitions. Forty-six of the 47 checked rows have identical
unrelocated bytes. That tells us how narrow the current selection is.
Most of the measured code is different. One row has a substantial
difference even in this sample.

### What is inside the functions the reader refuses?

A refusal at the result type can hide hundreds of subsequent obligations.
In libuv the first obstacle was `int` for 372 Linux definitions, `void`
for 183 and `ssize_t` for 32. We therefore counted [syntax in the
body](../../examples/c/shapes.py) before attempting any translation.
These are Clang 22 Release builds. Each definition counts at most once
per row. The zlib column uses just one Linux build.

| Construct in the expanded body | libuv Linux, of 689 | libuv Windows, of 708 | zlib, of 159 |
| --- | ---: | ---: | ---: |
| Call | 596 | 602 | 122 |
| At least one call without a direct function name | 39 | 91 | 12 |
| Access to a record member | 436 | 496 | 112 |
| Both a call and a member access | 369 | 424 | 90 |
| Either a call or a member access, including both | 663 | 674 | 144 |
| Member as the target of an assignment or increment | 267 | 329 | 84 |
| Loop, including `do … while (0)` | 239 | 253 | 52 |
| One return expression as the whole body | 97 | 73 | 19 |
| Just return a member | 17 | 17 | 0 |
| Just assign a member | 5 | 5 | 0 |
| `AtomicExpr` in Clang's tree | 17 | 1 | 0 |

The counts include macro expansions and unevaluated operands. A call can
be a builtin, an assertion or an operation that the optimizer removes.
An assignment in the tree need not write a byte on any particular path.
These counts suggest **calling other code and accessing its data** should
come early. The 22 simple libuv member operations also suggest a way to
start small without designing around one function name.

### A calculation behind a version macro

[`uv_version`](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/version.c#L38-L40)
returns `UV_VERSION_HEX`. All four expansions compute
`((1 << 16) | (52 << 8) | (1))`. The result type of the function is
`unsigned int`. The shifts themselves are on signed `int`. Heather
[checks the count and range before the conversion](../../examples/c/shift.hthr).
For instance, returning `1 << 31` from an unsigned function would still
fail this ISO C17 check. `1u << 31` fits the unsigned rule. Distinguish
this profile from [GCC's documented treatment of signed left shift](https://gcc.gnu.org/onlinedocs/gcc/Integers-implementation.html)
and the [WG14 discussion of the sign bit](https://www.open-std.org/jtc1/sc22/wg14/www/docs/dr_463.htm).

All four objects contain `b8 01 34 01 00 c3`, a move into EAX followed
by a return. The [constant rule](../../examples/c/object/constant.hthr)
takes the immediate from the instructions. It requires **both** the
structured source semantics and the checked graph to return its low 32
bits. It applies to other closed functions too. Reusing the object with
a changed shift or changing the immediate while keeping the source failed
the check. A different encoding would require another machine proof.

### How a string return gets its address

`uv_version_string` returns five adjacent literals, `"1" "." "52" "." "1"`.
The [reader](../../examples/c/literal/source.hthr) checks ordinary narrow
printable literals, joins them and appends **one** zero. It rejects
escapes, wide strings, `?` and non-ASCII text. [Initialization](../../examples/c/literal/heap.hthr)
places the resulting bytes at a fresh, read-only allocation, preserving
other allocations. A call returns a stable pointer into this object.
The same rule works on [zlib's `zlibVersion`](https://github.com/madler/zlib/blob/da607da739fa6047df13e66a2af6b8bec7c2a498/zutil.c).

All these unlinked instructions can look identical, even for different
strings. The RIP-relative `lea` contains a four-byte zero placeholder.
Three checks are needed.

1. In the [relocatable file](../../examples/c/literal/object.hthr), resolve
   the overlapping patch to the actual data symbol. For ELF check
   `R_X86_64_PC32` with addend −4. In Linux zlib the string starts at
   offset 0 in GCC's string section and 117 in Clang's. For the observed
   COFF files check `IMAGE_REL_AMD64_REL32`, the section symbol, zero
   addend and data in `.rdata`. A symbol-table index pointing to an
   auxiliary record is refused.
2. In [the linked file](../../examples/c/literals.py), take the observed
   entry and exact bytes there. Follow the signed displacement from the
   **end** of the `lea`. Read the bytes at that address, including the
   terminator. In both Linux libuv callers `0x11d0 + 7 + 0xe2d = 0x2004`.
   In the GCC PE caller `0x1400014b0 + 7 + 0x7b59 = 0x140009010`.
   Clang reaches the same address from `0x140001500 + 7 + 0x7b09`. The script
   uses GNU objdump to locate symbols and sections and slices the actual
   file. We trust that map and selection. The proof covers those slices
   and accepts forward references only. It does not certify the linker.
3. [Check the instruction and data](../../examples/c/literal/file.hthr)
   against the relocation result and parsed array. Given a common load
   bias, readable mapped bytes and a valid return, execution leaves
   memory unchanged. RAX denotes the start of the live array and every
   byte agrees with the source, including the final zero. This proof
   models one literal object. General sharing of overlapping suffixes
   by a linker needs a richer representation relation.

As a control we compiled two functions returning `"ca" "t"` and `"dog"`.
Changing **only the ELF relocation's symbol index** redirected the first
function to the second string. Its instruction bytes stayed the same.
Heather rejected `cat` for that relocation and selected `dog`. GCC and
Clang callers printed the corresponding answers. The unchanged libuv
[caller](../../examples/c/literal/caller.c) checked the header, number,
terminator and repeated pointer in all four builds.

### A pointer stored in an object

The [data accessors](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/uv-data-getter-setters.c)
expose a `void *` field. A setter stores the argument without reading
the old field. A getter returns the stored value without dereferencing
it. The [pair reader](../../examples/c/pointer/source.hthr) consumes the
typedef, the struct prefix through that member and both entire definitions.
It checks the names of both arguments and the field, rejects an intervening
member, and needs no list of libuv function names. The [probe](../../examples/c/accessors.py)
compiles a query appended to the same expansion and checks the member's
type, offset and width and the complete record's size and alignment.
The suffix of the declaration, the validity of the typedef in context
and the measurements remain outside Heather.

| Record | GCC and Clang on Linux | GCC and Clang with MinGW | Offset of `data` |
| --- | ---: | ---: | ---: |
| `uv_handle_t` | 96 | 96 | 0 |
| `uv_req_t` | 64 | 112 | 0 |
| `uv_loop_t` | 848 | 472 | 0 |

Every record was eight-byte aligned. The getter reads eight bytes from
the address in RDI on Linux or RCX on Windows. The setter writes RSI or
RDX respectively. All six bodies are four bytes each, including the
return. [The machine proofs](../../examples/c/pointer/file.hthr)
relate them to [the source judgments](../../examples/c/pointer/calls.hthr)
for a live, correctly typed and aligned record in the specified layout.
The setter gives a heap on which the getter returns the original source
pointer. Every cell outside the eight bytes is preserved. The target
pointer need not be readable and can be null or one past a live allocation.

The [heap](../../examples/c/pointer/heap.hthr) records eight indexed
fragments of the same pointer. A separate [projection](../../examples/c/pointer/bytes.hthr)
supplies ordinary little-endian bytes to the machine. This keeps
allocation identity out of the numerical address calculation. In a
[control](../../examples/c/pointer/controls.hthr) the bits of both
pointers are 4096. One allocation is gone. The rule permits a typed read
of the live value and excludes the stale one, even when its bytes match.
Overwriting one fragment with an ordinary byte also removes the evidence
for a typed load. This is a conservative rule. We have no general theorem
about reconstructing pointers from byte sequences. Callers supply the
live allocation map and are responsible for fresh identities.

A separate [C caller](../../examples/c/pointer/caller.c) exercised all
three pairs, checking surrounding bytes and 4,100 pointer values per
type, including an interior address, one past, null, the record itself
and the address of the field. That makes 49,200 set/get pairs across the
four builds, including both Windows executables under Wine. No stale
pointer was evaluated by this caller.

### An address, a pointer and a number

[The next reader](../../examples/c/field/source.hthr) accepts the entire
definition of a function returning `p->field` or `&p->field`. It
checks the record typedef and matches the field name. The
[measurement](../../examples/c/fields.py) compiles a separate query on
the same expansion. It checks the function type and the type of the
address of the member. This matters for `volatile`. A value expression
can lose its qualifier. The pointer to the member retains it. We refuse
a volatile load. Heather checks the proposed size, alignment, extent
and offset for consistency with the selected operation. It relies on
the compiler for the answers about the complete types and the layout.

This rule accounted for **15 more functions per Linux build and 14
per Windows build**. The difference is `uv_backend_fd`, which reads
a field on Unix and returns a constant −1 on Windows. Here are some
[operations on an `uv_fs_t`](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/uv-data-getter-setters.c)
in the two layouts.

| Function | Linux offset in 440 bytes | Windows offset in 456 bytes | Required at the source level |
| --- | ---: | ---: | --- |
| `uv_fs_get_type` | 64 | 112 | Four initialized bytes and the measured signed enum representation |
| `uv_fs_get_result` | 88 | 136 | Eight initialized bytes, read as signed |
| `uv_fs_get_ptr` | 96 | 144 | A stored pointer, possibly null |
| `uv_fs_get_path` | 104 | 152 | A stored pointer. No string read |
| `uv_fs_get_statbuf` | 112 | 160 | A subobject of 160 or 128 bytes respectively. No initialized byte needed |

The [value relation](../../examples/c/field/heap.hthr) distinguishes
`−1` from `4,294,967,295` even when the four bytes and return register
are identical. A stored pointer carries the identity of the allocation
it points into. The address expression instead gives an offset **in the
original allocation**. Reading the field and taking its address impose
different conditions on the same heap.

An eight-byte result can sit in a very large object file. Consider
[`uv_now`](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/uv-common.c#L643).
The original single proof by computation hit the checker's step limit
on `uv-common.c.o`. The [staged check](../../examples/c/object/leaf.hthr)
reads the section directory, identifies the text section, selects the
symbol, checks that no relocation can change its code and compares the
bytes. Each step uses the **same full object**. For ELF the [string
lookup theorem](../../examples/c/object/names.hthr) also covers a symbol
name pointing to a suffix of a longer name.

| File with `uv_now` | Object bytes | Offset in `.text` | Code bytes |
| --- | ---: | --- | --- |
| GCC ELF | 67,568 | `0x2b00` | `48 8b 87 20 02 00 00 c3` |
| Clang ELF | 58,456 | `0x1c70` | `48 8b 87 20 02 00 00 c3` |
| GCC COFF | 37,923 | `0x3030` | `48 8b 41 40 c3` |
| Clang COFF | 32,514 | `0x1c90` | `48 8b 41 40 c3` |

The GCC ELF check had to consider 313 symbols and 763 text relocations.
A [negative test](../../examples/c/field_checks.py) changes the
displacement in a load while preserving the layout. Another moves a
relocation into the final byte of an otherwise matching function.
The first fails the byte comparison. The second fails the relocation
check. On a large COFF file we also had to [check the symbol rows
and string pool separately](../../examples/c/object/directory.hthr).
The proof there concludes the original lookup judgment.

### One caller, two compilers

We added a [three-line client](../../examples/c/relay/handle.c)
of two unmodified libuv functions, in a separate translation unit.

```c
uint64_t handle_time(const uv_handle_t *handle) {
    return uv_now(uv_handle_get_loop(handle));
}
```

`uv_handle_get_loop` reads a pointer at offset 8 in the handle.
`uv_now` reads eight bytes at offset 544 on Linux or 64 on Windows
in the **pointed-to** loop. A first call could return a null or
one-past pointer. Neither suffices for this [second
call](../../examples/c/field/follow.hthr). The [controls](../../examples/c/field/controls.hthr)
show why a valid pointer result alone does not establish the next
function's precondition.

[The driver](../../examples/c/libuv.py) preprocesses the client once
per build and feeds that same input to the compiler and the reader.
For each target it links four executables. The caller and `uv_now`
come from the same build. The object defining the first getter can
come from either. The proof checks the executable slices for the
caller and both destinations. Each destination must match the
instructions checked at its symbol in its original object.

| Caller | Length | Stack space below entry including nested return | What the caller does |
| --- | ---: | ---: | --- |
| GCC, Linux | 21 | 16 | Subtract 8 from RSP, call, add 8, pass RAX in RDI, tail jump |
| Clang, Linux | 15 | 16 | Push RAX, call, pass RAX in RDI, pop RAX, tail jump |
| GCC or Clang, Windows | 21 | 48 | Subtract 40 from RSP, call, pass RAX in RCX, add 40, tail jump |

For example, in Clang's Linux client with GCC's first getter the call
lands at `0x50e0 + 6 + 346 = 0x5240`. The jump lands at
`0x50e0 + 15 + 10177 = 0x78b0`. In the corresponding Windows client
those calculations are `0x140001770 + 9 + 359 = 0x1400018e0` and
`0x140001770 + 21 + 10171 = 0x140003f40`. A one-bit change to the
last displacement in a test executable was rejected even though both
getters and the C source were unchanged.

[The theorem](../../examples/c/relay/run.hthr) starts at the caller.
The [hypotheses](../../examples/c/relay/input.hthr) give live aligned
records, the initialized fields, access rights, loaded instructions,
and a writable stack area disjoint from the source objects. The proof
derives the state at both entries, including the argument passed by
register. [On return](../../examples/c/relay/result.hthr) the C heap
is unchanged. The machine memory is unchanged outside that stack area.
The proof accounts for stack restoration, preserved registers and the
64-bit return value. As with the string example, the [image
map](../../examples/c/linked_image.py) supplied by GNU objdump is trusted.

A [joint proof](../../examples/c/relay/compare.hthr) requires the same
parsed caller and getters, logical allocation map, heap and starting
handle. The register contents, code addresses and placement of data
need not be the same. It derives equality of the source results.
For this unsigned 64-bit return it also derives equality of **all of
RAX**. Requiring equal RAX for an arbitrary pointer result would
exclude legitimate differences in allocation addresses.

The [runtime test](../../examples/c/field/caller.c) ran 65,540
iterations on each of eight executables, including four under Wine.
It checks both the direct sequence and the separately compiled caller,
using two loops with differing time fields. These 524,320 iterations
are additional tests of the builds and the mapping assumptions.

The [independent Clight proof](../../examples/c/rocq/Isolated.v) of
`follow` uses two `Mem.loadv` hypotheses with those Linux offsets.
It finds the two callees in the global environment and executes them.
The second load is relative to the actual pointer from the first load.
The result is the requested 64-bit value with no memory change.

### When the machine reads half the member

[On Unix](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/unix/fs.c#L2303)
`uv_fs_get_system_error` has a deceptively simple definition.

```c
int uv_fs_get_system_error(const uv_fs_t* req) {
  return -req->result;
}
```

`result` is a signed 64-bit member on the measured Linux target.
There are **two** operations in C. Negation takes place in that type.
The return converts the result to signed 32-bit `int`. For the language
rules see [N1570](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf)
sections 6.5, 6.5.3.3, 6.8.6.4 and 6.3.1.3.

| Build | Unlinked bytes | What the instructions do |
| --- | --- | --- |
| GCC Linux | `48 8b 47 58 f7 d8 c3` | Load eight bytes at RDI + 88. Negate EAX. Return |
| Clang Linux | `31 c0 2b 47 58 c3` | Zero EAX. Subtract four bytes at RDI + 88. Return |
| Both Windows builds | `8b 81 4c 01 00 00 c3` | Load four bytes at RCX + 332 into EAX. Return |

The [Windows definition](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/win/fs.c#L3809)
returns `req->sys_errno_`. It reads a different [member](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/include/uv/win.h#L618),
an unsigned 32-bit [`DWORD`](https://learn.microsoft.com/en-us/windows/win32/winprog/windows-data-types).
There is a conversion to `int` but no negation. We compare the two
compilers **within** each target.

The [source model](../../examples/c/convert/source.hthr) offers a
portable claim for representable conversions and an [explicit
implementation choice](../../examples/c/convert/arithmetic.hthr) for
the others. C11/C17 allow an implementation-defined result or signal for
an out-of-range conversion to a signed type. GCC
[documents](https://gcc.gnu.org/onlinedocs/gcc/Integers-implementation.html)
reduction modulo the destination width, with no signal. For these Clang
objects we check the same low-bit behavior. This is a profile choice
and an observation of these files, with no claim about every Clang target.

| Input | Mathematical value before conversion | Obligation |
| --- | ---: | --- |
| Unix `result = 2147483648` | −2147483648 | Representable. The x86 32-bit overflow flag can be set even though C's 64-bit negation is defined |
| Unix `result = −2147483648` | 2147483648 | Requires the implementation choice to justify −2147483648 |
| Unix `result = INT64_MIN` | 9223372036854775808 | The **negation** already overflows. Neither conversion profile applies |
| Windows `sys_errno_ = 4294967295` | 4294967295 | The low-bit profile gives −1 |

[The controls](../../examples/c/convert/controls.hthr) cover these
boundaries. The first two Unix examples even have the same low 32 bits.
The [little-endian proof](../../examples/c/convert/low.hthr) relates a
four-byte read to the low half of an eight-byte read. In either Unix
build the C expression still needs eight initialized bytes. The
[object theorem](../../examples/c/convert/file.hthr) keeps this source
condition separate from the processor's access permissions.

[One combined proof](../../examples/c/convert/compare.hthr) takes the
same source bytes, definition, measured selection, logical heap and
argument. It allows different load addresses, placements and machine
states. Both calls return, preserve memory, satisfy the source return
relation and agree on RAX. The two Linux objects required 28,646 arena
entries together, the Windows pair 28,657. There were no axioms,
unfinished or dependent entries. A separate [test
program](../../examples/c/convert/caller.c) made 65,548 calls per Linux
build and 65,549 per Windows build. It deliberately skipped the
undefined Unix input. It computed expected signed answers without using
an out-of-range signed conversion. All 262,194 calls agreed.

In the [separate Clight proof](../../examples/c/rocq/Isolated.v)
the actual Unix function returns `Int64.loword (Int64.neg v)` for the
loaded word `v`. The proof relates the bits to the negated mathematical
integer and separately proves the result when representable. Clight
also returns zero on the most negative input. A reduction to that
value in Clight leaves C’s overflow obligation open.

This example was added **after** the initial inventory. The ordinary
member rule declined the Windows body because the result and member
types differ. [The extension](../../examples/c/conversions.py)
reproduces just that build command's expansion and checks the driver,
source, object and symbol against the inventory. It retains the previous
attempt. The new proof reads the operator and uses the measured member
type. A change to the negation, a volatile member or a stale source or
object fails the [controls](../../examples/c/field_checks.py).

### Can a correct getter give a different answer?

Yes. **The answer changes in the caller.** We kept libuv 1.52.1's
[getter](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/uv-data-getter-setters.c#L36-L38)
unchanged. Its one statement returns `handle->type`. We added
[two clients](../../examples/c/enums/compare.c) that differ by a cast.

```c
int above(const uv_handle_t* handle, int limit) {
  return uv_handle_get_type(handle) > limit;
}

int above_as_int(const uv_handle_t* handle, int limit) {
  return (int)uv_handle_get_type(handle) > limit;
}
```

Set the field to `UV_TIMER` (13) and pass −1. Both Clang 22.1.8 targets
use the **same four bytes** of getter code, `8b 41 10 c3`. The load from
RCX + 16 puts 13 in EAX. Both callers compare EAX with ESI. In the
27 bytes of `above` in the final PE files, **one byte differs**.

| Clang target | Compatible type of `uv_handle_type` | Two instructions in `above` | Comparison | Return | With cast |
| --- | --- | --- | --- | ---: | ---: |
| `x86_64-w64-windows-gnu` | `unsigned int` | `39 f0 0f 97 c1` · `cmp eax, esi` and `seta cl` | 13 > 4,294,967,295 | 0 | 1 |
| `x86_64-pc-windows-msvc` | `int` | `39 f0 0f 9f c1` · `cmp eax, esi` and `setg cl` | 13 > −1 | 1 | 1 |

The result follows from [N1570](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf)
sections 6.7.2.2, 6.3.1.1, 6.3.1.8 and 6.5.8. Under the C11 and C17 rules
the *enumerator constant* `UV_TIMER` has type `int`. The expression
`UV_TIMER > -1` is true in **both** builds. An expression of the
*enumeration type* uses its implementation's compatible integer type.
With `unsigned int` the signed limit converts to unsigned. With
`unsigned char` both operands compare as `int` after promotion.
[GCC documents the default and its exceptions](https://gcc.gnu.org/onlinedocs/gcc/Structures-unions-enumerations-and-bit-fields-implementation.html).
Neither result indicates a miscompilation.

#### How we held the input fixed

The whole MinGW header set failed in MSVC mode. For example, reparsing
MinGW preprocessor output ran into a conflicting declaration of
`__debugbreak`. For the controlled comparison we [selected five byte
ranges](../../examples/c/enum_interface.py) from one Clang expansion.
They are the [anonymous enum](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/include/uv.h#L198-L205),
the public handle typedef, the getter prototype from its result type
onward, and the two complete clients. A pointer client needs no definition
of the struct. There is no substitute getter. Both invocations compiled
the very same `selection.i` with `-std=gnu11 -O3 -fno-strict-aliasing`.
Only the target and output filename changed. We also tried Clang's
CL driver with `/std:c17 /O2 /Zl`.

Each time we linked with the same MinGW GCC test driver and a getter
from an actual libuv build. We repeated the experiment with the other
getter. The MSVC target here is **Clang under Linux**. We used neither
Microsoft's `cl.exe` nor the SDK. A mixed link tests the particular
binary interface. It cannot establish that two different C implementations
agree on the declarations throughout a larger program.

To repeat the question with a native C compiler and full headers, use
[the standalone CMake run](../../examples/c/README.md#run-the-enum-clients-with-a-native-toolchain).
It builds libuv's own static library, asks the compiler about all three
types and runs both clients. With GCC and Clang on Linux and MinGW GCC
under Wine it produced the unsigned answer. These extra observations
are outside the proof count below.

[Type probes](../../examples/c/enums.py) with `_Generic` and `_Static_assert`
check the caller’s types independently of its machine instructions or
answers. We ran the native Linux programs and the Windows programs under
Wine. Each binary tested 18 values from `UV_UNKNOWN_HANDLE` through
`UV_FILE`, excluding the end marker. For each one the [driver](../../examples/c/enums/caller.c)
used seven boundaries and 4,096 deterministic 32-bit patterns. Some
inputs repeat. See [all 27 builds, proofs and code bytes](c-enum-clients.csv).

| Client profile | Getter choices per client | Binaries | Effective comparison | Differences from explicit cast per binary |
| --- | --- | ---: | --- | ---: |
| Linux GCC 14 and Clang 22, default | GCC, Clang, CompCert | 6 | Unsigned | 36,901 |
| Linux CompCert 3.18 | GCC, Clang, CompCert | 3 | Signed | 0 |
| Windows MinGW GCC and Clang, default | GCC, Clang | 4 | Unsigned | 36,901 |
| Windows selected GNU target | GCC, Clang | 2 | Unsigned | 36,901 |
| Windows selected MSVC target, two driver modes | GCC, Clang | 4 | Signed | 0 |
| Both platforms, GCC and Clang, `-fshort-enums` | GCC, Clang with the same flag | 8 | Signed | 0 |

In **442,812 of 1,994,058** paired evaluations, inserting the cast
changed the result. Every answer agreed with its measured type. The
one-byte builds still measured a 96-byte struct aligned to eight bytes
and the same offset 16. We never paired incompatible widths.
[GCC warns](https://gcc.gnu.org/onlinedocs/gcc/Code-Gen-Options.html)
that `-fshort-enums` changes the ABI. Hard-coding a four-byte access
would also select the wrong bytes here. One Windows getter changed from
`8b 41 10 c3` to `0f b6 41 10 c3`, a zero-extending byte load and return.

#### From that observation to a theorem

1. Heather [reads the header](../../examples/c/enums/declaration.hthr)
   and [the call](../../examples/c/enums/source.hthr). This grammar accepts
   a distinct, sequential list of enumerators starting at zero, the
   handle typedef and prototype, and the two forms of return. It
   obtains the index 13 from the names. The compatible type and
   surrounding record layout still come from the compiler.
2. [Evidence for the link](../../examples/c/enums/link.hthr) includes
   the complete getter object, the caller and callee instruction ranges
   in the linked image and the exact destination of `CALL`. The external
   tools select these ranges. The [execution proof](../../examples/c/enums/run.hthr)
   checks the prologue, call and return through both sets of instructions.
   It permits the writes to private stack space, including the link word
   used by CompCert's getter. The result includes the return register,
   preserved state, memory outside both frames and the C result on that heap.
3. [The comparison](../../examples/c/enums/compare.hthr) starts with
   the same getter, allocation space, C heap, handle address and limit.
   It derives equality of the loaded tags. For **every signed 32-bit
   limit** and every admitted nonnegative tag, the final RAX values
   differ **exactly when the limit is negative and the effective
   comparison signedness differs**. This includes casting just one side.
4. We also [construct the calls](../../examples/c/enums/exercise.hthr)
   in the thread model. We place both code ranges, choose a stack,
   write only the type field of a local handle, supply both arguments
   in the appropriate registers and establish the premises of the
   general theorem. Each generated `runs` covers every byte-sized tag
   and every limit. Its `timer` corollary gives the register for 13
   and −1. The [two-target proof](../../examples/c/enums/contrast.hthr)
   checks the common prefix, differing byte at offset 17, common suffix
   and common getter. This is a constructed placement. Loading the
   PE or ELF file in an OS remains outside the proof.

The [independent Rocq comparison](../../examples/c/rocq/Isolated.v)
executes both Clight clients, including the call. Both use `Int.cmp`.
[CompCert's default](https://github.com/AbsInt/CompCert/blob/v3.18/cparser/Cutil.ml#L323)
is `IInt` for [this enum](https://github.com/AbsInt/CompCert/blob/v3.18/cfrontend/C2C.ml#L513-L528).
Changing only the type passed to `sem_binary_operation` from `tint` to
`tuint` changes the same example from one to zero. A correct proof
about the CompCert export would give the wrong prediction for the
uncast GNU client if we discarded that choice on import.

[Reproduce the experiment and interactive comparison](../../examples/c/README.md#compare-enum-clients).
When replacing a getter, preserve both its type as seen by each client
and its representation. Checking the return bits alone misses this case.

## Getting from a checkout to a theorem

Keep an **addressable build**. A path under source control cannot tell you
which configuration supplied an inline function, typedef or macro.

1. Select a command from a [compilation database](https://clang.llvm.org/docs/JSONCompilationDatabase.html).
   Match both file and variant. [The prototype](../../examples/c/compile_commands.py)
   handles POSIX GCC, Clang and MinGW commands using a restricted option set.
   It never runs a database command through a shell. It selects a locally
   configured driver, probes the target and language defaults and reruns
   preprocessing in the recorded directory. Other modes can supply a saved
   `.i`. This assumes a trusted checkout, compiler and build environment.
2. Archive the bytes consumed by the parser, working directory, exact argument
   vector, target, driver versions and include order. Track generated headers,
   predefined macros, language switches, environment-dependent search paths,
   resource directory, sysroot, SDK, clock macros and build revision too.
   Today's receipt covers the two commands, versions, target, hashes,
   declaration byte ranges, variable slots, imports and symbol. It cannot
   reconstruct the entire environment. Treat saved inputs as source code
   with the same confidentiality as the included headers.
3. For GCC use the *actual* `gcc -E` result. For MSVC, capture the developer
   environment and [`cl /P`](https://learn.microsoft.com/en-us/cpp/build/reference/p-preprocess-to-a-file?view=msvc-170)
   output, preserving line directives, packing pragmas and encoding. On
   Windows, read the native argument vector or driver format. POSIX command
   parsing would corrupt Windows quoting and response files. Compare the
   result with the SDK and CRT for that exact configuration. Clang can
   interpret a preprocessed file only to the extent that its type system,
   extensions and predefined intrinsics match the original implementation.
4. Resolve the definition and all declarations it depends on. Capture
   canonical types *and* their spellings, integer rank, promotions, value
   category, explicit and inserted conversions, record and bit-field
   layouts, alignment, attributes, lifetime, calling convention and source
   origins. For an unsupported construct report the first offending range
   and the dependency path to it. Refuse a whole proof claim when required
   information is unavailable. A parse tree with an opaque body still makes
   a useful navigation tool.
5. Store the typed term beside its proof. Re-import when a dependency changes
   and compare the term, configuration and obligations. A difference can
   require a new proof, a new profile or just review of a changed source
   spelling. Recheck the compiled code separately after every change to
   optimization, LTO, linker input, symbol visibility or target features.

For a large file the prototype [indexes the dump](../../examples/c/clang_index.py)
by declaration, retaining a single Clang invocation and its declaration
identities. It still decodes each top-level declaration once. A named load
can then revisit just the selected ones. On [SQLite](c-sqlite-frames.md#selecting-one-helper)
the writer needed two more reads on each target. This costs temporary
space for the whole JSON file. The declaration index alone does not
justify a single typing or name resolution decision.

For a GCC compilation there is also a [direct load](../../examples/c/README.md#load-with-gcc-alone).
GCC checks its own expansion, keeping the build's language flags and
warnings. Its catalogue identifies a definition. [Heather reads](../../examples/c/source/read.hthr)
the program from bytes, starting the typedef resolver with an empty
scope. We tried this with `CLANG` set to a nonexistent command.
The eleven read-only benchmark definitions and `copy_bytes` passed
their contracts with GCC 14 at `-std=gnu17 -O2`. This includes four
repeated bodies. GCC 14, 15 and 16 on Linux yielded identical proof
files for the two zlib size functions in the CMake static build.
MinGW GCC 14 selected the other data model. The `__extension__`
prefix on its `size_t` typedef suppresses a diagnostic and leaves
the type computation unchanged.

The [SQLite example](c-sqlite-frames.md#loading-the-gcc-version)
uses this route on inputs Clang refused. It does not depend on
replacing the headers or inventing declarations in their place.
The selector still proposes the ranges. It skips quoted literals
in earlier declarations, tracks syntactic nesting, checks for a
file-scope boundary and refuses ambiguous typedefs. This is a narrow
selector for simple declarations, with no theorem that all relevant
parts of the translation unit have been selected.

The prototype uses Clang JSON because we can inspect it and build the reader
with the Python standard library. LLVM [explicitly disclaims](https://github.com/llvm/llvm-project/blob/main/clang/include/clang/AST/JSONNodeDumper.h#L112-L116)
stability and completeness. Use a versioned exporter based on
[LibTooling](https://clang.llvm.org/docs/LibTooling.html) if this grows.
Produce a small per-function artifact with source locations and evidence for
type and layout choices. Cross-check GCC-specific cases using the
[GCC plugin interfaces](https://gcc.gnu.org/onlinedocs/gccint/Plugins.html).
A dump after lowering to GIMPLE can help explain the compiler, but already
reflects its lowering choices. [Tree-sitter C](https://github.com/tree-sitter/tree-sitter-c)
is good for interactive selection and editing. [pycparser](https://github.com/eliben/pycparser)
is convenient for preprocessed portable examples. Neither supplies the
target compiler's conversions, SDK contracts or an execution semantics.

For a refusal in a nested call, the [diagnostic](../../examples/c/obstacles.py)
shows the dependency path, the exact position in the expanded bytes and
a bounded excerpt. This makes two very different numbers comparable.
In our Clang builds the first obstacle to importing `sqlite3_open` was
its signed `int` result at byte 2,866,182 on Linux and 6,727,426 on
Windows. Those are expanded lines 122,813 and 206,416. Both GNU line
markers led back to `sqlite3.c` line 196,368, the actual definition.
A marker is a navigation aid. Only the expanded input is used for the
proof, and in this case the function still has no proof.

### What can survive a source edit?

[`--prove-as`](../../examples/c/README.md#reuse-a-proof-on-the-definition-you-just-loaded)
names one of thirteen existing contracts. It is an instruction to **try**
a theorem. Its precondition includes the equation that reads this input
as the particular program to which the proof applies. A user can also
supply their own Heather theorem over the loaded data.

For the seven read-only loops and three unsigned zlib functions the
[rule](../../examples/c/contract/result.hthr) takes a typed graph and
its termination proof. Recover the **actual statement tree in the
new definition**. Use the general statement correspondence in both
directions and determinism of the graph with its callees. This proves
that for all inputs in the contract, an execution to `out` exists
exactly when `out` is the specified successful result. That excludes
a modeled fault too. The copy and its caller have
[different rules](../../examples/c/contract/memory.hthr) for memory.
The [word writer](../../examples/c/contract/network.hthr) checks the
four byte assignments. The Clang expansion of [SQLite](c-sqlite-frames.md)
loaded unchanged from Linux and MinGW-w64 databases. That requires
recognizing `static` and `unsigned char` and checking the surrounding
`u8` and `u32` typedefs. A separate reader checks the GCC expansion.

We loaded `find_in_lanes` as `find_byte`, and a definition named
`locate` in Clang's freestanding Windows mode. The latter changed the
local names, used two project typedefs and put the comparison in a
macro. Both proved first match. Keeping the expected name and changing
`!=` to `==` passed the import yet failed to apply the theorem.
These [controls](../../examples/c/check.py) separate recognizing the
language from reusing a behavioral proof. A graph difference could
also be an equivalent program requiring another proof.

### A different loop and a real counterexample

Take [`find_byte`](../../bench/programs/find_byte/find_byte.c).
We moved the second comparison into the loop and added an early
return. These are the two loops, with the same initialization.

```c
while (i < n && xs[i] != c) i++;
return i;
```

```c
while (i < n) {
    if (xs[i] != c)
        i++;
    else
        return i;
}
return i;
```

We [loaded both files](../../examples/c/README.md#compare-two-versions).
The original came from GCC 14 and the edit from Clang 22. The
graphs differ. [The new rule](../../examples/c/flow/guard.hthr)
checks the split of `a && b` for arbitrary typed tests, loop body,
initialization and result expression. An error in `b` must stay
unreachable if `a` was false. In the search this is precisely the
step that prevents a read of `xs[n]` on loop exit.

For a terminating execution on either side, use induction on
its length. The other side may need a different number of steps.
After a successful test both programs run the same body in front
of different continuations. [A separate lemma](../../examples/c/flow/context.hthr)
shows how to follow the shared part even when it returns, faults
or waits for another function. Only a fallthrough uses the
correspondence for the next iteration. A return discards the
outstanding loop whatever the remaining statements are.

The [comparison](../../examples/c/contract/compare.hthr) requires
both complete trees to come from the two sets of literal bytes.
It obtains both proofs of closedness from the parser. The proofs
themselves need not compare equal. For each input, the trees agree
on every finite result, including a modeled fault. If neither ever
finishes, this agreement alone says nothing about safety or progress.
The [application to search](../../examples/c/contract/transfer_search.hthr)
additionally transfers termination and first match on every readable
prefix from the old proof. The edited graph never has to equal the
old one. The CLI uses this rule on functions without callees.

Now change just the early return to `return n;`. The import still
succeeds. Failure to apply the split rule is inconclusive. For
the input `[65]`, length `1`, byte `65`, a [second check](../../examples/c/contract/witness.hthr)
proves the original returns **0** and the changed function returns
**1**. It checks both executions, uniqueness of the answers and
the exact numeric inputs after conversion. An attempt to supply
`321` instead of `65` as a byte must fail.

We also compiled the three versions at `-O2 -std=c17` against a
single caller object per toolchain. GCC 14 and Clang 22 on Linux,
MinGW GCC 14 and freestanding Clang 22 targeting the Microsoft
x64 ABI all printed `0`, `0` and `1` on this one input. The Windows
links used a MinGW caller and CRT under Wine. These twelve executions
check the concrete observation. The [original machine proofs](#from-an-actual-object-to-the-search-result)
only cover the unedited search at `-Os`. We extended them as follows.

### When do the searches have a result?

Consider a finite, available prefix `xs` of stable, initialized bytes,
a 64-bit unsigned bound `n` and an eight-bit needle `c`. All three
sources have **exactly the same condition for a successful read-only
execution** in the model.

- There are at least `n` available bytes, **or**
- a byte equal to `c` occurs at an available index strictly below `n`.

The [scan rule](../../examples/c/first/domain.hthr) proves this by
induction on the distance to the bound. Each step has to supply
the actual graph transition for a match, a miss or the first
unavailable byte. It records that every earlier byte missed. A
nonmatching step advances strictly without wrapping. On success
the first two programs return the least matching index below `n`,
or `n` if there is none. [The changed return](../../examples/c/first/wrong.hthr)
always yields `n` on this domain. On every other input, each source
execution reaches `Fault::outside(0, xs.len())`. This diagnostic is
part of the model. It places no requirement on the behavior of a
C binary after undefined behavior.

[The statement proof](../../examples/c/first/statements.hthr)
checks the original loop against the imported instructions and
transfers both success and fault to the early return. The proof
for the mistaken edit checks that graph separately. Both K1 kernels
finished all **4,459 entries** in the import of `first::wrong`.
This includes the rule, the particular programs and their classification.
It starts at typed programs. The additional proofs that read
expanded C text and follow machine instructions use the arena.

The [machine invariant](../../examples/c/object/prefix.hthr)
gives this distinction a use. A caller can provide read permission
and matching memory contents only through an early match, including
the matching byte. If execution got beyond that prefix, its history
would say that this very byte missed. For the usual call with `n`
readable bytes, a [short proof](../../examples/c/object/call.hthr)
immediately supplies the more general premise. The machine still
needs its code, return address and the other call conditions.

### Did the compiler preserve the edit?

An incorrect edit can be compiled correctly. Consider the three
searches above. We checked the returned value for each against
**its own source**, then asked which answers still meet the original
contract. The [driver](../../examples/c/edits.py) uses the GCC
catalogue or Clang's tree to select the definition. In each build
it saves the expansion, feeds **that file** to the code generator
and quotes its selected definition and relevant typedefs for Heather.
It also builds directly from C. The two routes gave identical
`.text` in all 24 cases. The direct comparison is a separate test.

| Compiler and ABI | Option | Original | Early return | Changed return |
| --- | --- | ---: | ---: | ---: |
| GCC 14, System V | `-Os` | 18 | same | 4 |
| GCC 14, System V | `-O2` | 34 | 41 | 4 |
| Clang 22, System V | `-Os` | 24 | same | 4 |
| Clang 22, System V | `-O2` | 33 | same | 4 |
| MinGW GCC 14, Windows x64 | `-Os` | 19 | same | 4 |
| MinGW GCC 14, Windows x64 | `-O2` | 35 | 35, different | 4 |
| Clang 22, Windows x64 MSVC target | `-Os` | 25 | same | 4 |
| Clang 22, Windows x64 MSVC target | `-O2` | 34 | same | 4 |

Sizes are bytes of code, including internal alignment. “Same” means
the entire text sections match within that row. The MinGW files
also have 13 trailing NOP bytes on the searches, 12 on the changed
return. The proofs check those bytes separately. For example, both
MinGW `-O2` searches have 48-byte text sections. One clears `R9D`
on entry and branches on a nonzero length. The other checks for
zero first. Their common first load is at byte 25. On Linux the
GCC edit adds another RET and intervening alignment.

The [entry](../../examples/c/edits/entry.hthr) and
[iteration](../../examples/c/edits/step.hthr) proofs handle those
differences. The nonempty GCC `-O2` loops have the length ready in `RAX`
and the index in `RCX` or `R9`. Clang has the index in `RAX`.
A miss either consumes the last byte or leaves a smaller number of
bytes and a valid next read. A hit can return immediately. Each
path has to restore control and preserve the memory, vectors and
registers specified by the [call contract](../../examples/c/edits/loop.hthr).

All eight configurations used just two instructions
for the bad edit. On Linux `48 89 f0 c3` moves `RSI` to `RAX` and
returns. On Windows `48 89 d0 c3` moves `RDX` to `RAX` and returns.
Both copy `n`. In the C, a successful test returns `n` explicitly.
The only other way to return is to advance `i` to `n`. The
[source proof](../../examples/c/edits/source.hthr) follows the
imported graph, including its loads and promotions, to establish this
for every readable prefix. The [machine proof](../../examples/c/edits/execute.hthr)
needs no readable input array on this path. Dropping the read is
legal here. It does not enlarge the source domain. On an empty
array with `n = 1` the graph reaches a modeled bounds fault. Ordinary nonvolatile loads on readable, stable memory
have no other observable effect in this fragment.

For each literal ELF or COFF object, [`Case::Checked`](../../examples/c/edits/file.hthr)
requires a source theorem and the instructions at the definition’s
name. The [symbol rule](../../examples/c/object/leaf.hthr) checks
the executable section, the symbol and the absence of a relocation
that could patch the code. On ELF it checks the exact symbol size.
On COFF the proof supplies the extent.
[`on_machine`](../../examples/c/edits/machine.hthr) takes that evidence,
a loaded section, a well-formed call, the input correspondence and
the usual undisturbed-machine hypotheses. It reaches a return
whose `RAX` is the unique successful answer of the parsed statements.
This proves a property of the inputs presented to Heather. The
compiler commands, selection of source spans and installation of
bytes in memory remain external facts.

We also [combined](../../examples/c/edits/cross.hthr) the edited
source proof from one compiler with the original object from the
other, changing `-Os` to `-O2` or vice versa on the same ABI.
All eight pairings worked. This is a substitution result. It gives
no evidence that the compiler actually generated the old object
from the edited source. In a control, putting the original GCC
object into the edited `-O2` proof without changing the expected
layout failed at the object check.

Finally, [the difference theorem](../../examples/c/edits/difference.hthr)
characterizes *every* disagreement with the changed return. It is
exactly the presence of a match in the prefix. For a separate
execution check, one [caller object](../../examples/c/edits/ask.c)
per ABI ran against each provider. It compared `find_byte` with
`memchr` on all 364 strings of length 0 through 5 over `00 41 ff`
and all 256 needles, also placing a needle just beyond each prefix.
Only three needles can occur. For each of those, there are
`3^n − 2^n` matching strings of length `n`. That gives **903 hits
in 93,184 calls per object**. The two correct versions had no
disagreements. Each changed return disagreed precisely 903 times,
7,224 in 2,236,416 calls overall. These are expected discrepancies
against the *old requirement*. No compiler error was observed.

Another 48 calls test the boundary. Passing `NULL` and zero
length gave 0 on every object. With just `{65, 0, 255}`, bound
`SIZE_MAX` and needle 255, the two correct versions returned 2.
The mistaken edit returned `SIZE_MAX`. These calls are specific
to this function and its ordinary pointer parameter. No array
size is imposed by its declaration. The search stops before
forming an invalid address. The tests did **not** pass either
argument combination to `memchr`.

### Selecting a function in an existing object

A separate [validator](../../examples/c/README.md#check-an-object-you-already-have)
takes one saved import and a relocatable object. We tried two
symbols in one file with GCC and Clang on both targets, at `-O2`
and `-Os`. The first source is called `find_in_lanes`. The second
uses the early return in `find_byte`. A third function calls an
external symbol, so there is a relocation elsewhere in `.text`.
All 16 combinations of search and object passed. This replay had
25,252 entries. The earlier 24 individual objects and their eight
alternative pairings shared a separate replay of 25,193 entries.

In GCC 14's `-Os` Linux object the first two bodies are identical,
each 18 bytes long. `find_byte` starts at `.text+0x12`. Supplying
the correct bytes from offset zero failed the position proof. Moving
the third function's relocation into `find_byte` while leaving the
code bytes alone failed the relocation proof. This illustrates why
a search for an instruction sequence is insufficient evidence of
what a linker will use.

### Can the checker handle other compiler versions?

The [first validator](../../examples/c/edits/select.hthr) can try
five proved instruction layouts per ABI. On a wider set of builds,
only 64 of 112 functions had one of those layouts. In particular,
GCC 15 and 16 both missed at `-O2`. Here is what happened to
`find_in_lanes` on Linux.

| Driver at `-O2` | Index | Needle | What happens to the length |
| --- | --- | --- | --- |
| GCC 14 | RCX | DL | Move RSI into RAX before the loop. Keep it there on exhaustion. |
| GCC 15 | RDX | CL | Copy EDX to ECX before using RDX as a counter. RAX still starts with the length. |
| GCC 16 | RAX | DL | Read RSI in the loop. A separate exit moves it into RAX. |
| Clang 19 and 22 | RAX | DL | Compare with RSI after the increment. Fall through to a copy of RSI on exhaustion. |

GCC 14 and 15 both used 34 bytes. Decoding just the loop while
assuming the incoming register assignment there would miss the
extra move in GCC 15. Clang's Windows `-Oz` uses RDX for a counter,
too, but here RDX initially holds the *bound*. The proof recovers
the bound in RAX.

We [built one translation unit](../../examples/c/search_builds.py)
from the two search definitions and a third function with an external
call. We used C17, seven optimization settings and eight combinations
of driver and target. Each job supplied both its compiler's expansion
and the object made from those bytes. A second build starting at the
`.c` file had to have identical `.text`. None of the 56 jobs
failed that comparison.

| Platform | Drivers | `-O0` | `-Og` | `-O1` | `-O2` | `-O3` | `-Os` | `-Oz` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Linux x86-64 | GCC 14.2, 15.3 and 16.2, Clang 19.1 and 22.1 | 10/10 | 10/10 | 10/10 | 10/10 | 10/10 | 10/10 | 10/10 |
| Windows x64 | MinGW GCC 14.2 and freestanding Clang 19.1 and 22.1 with MSVC target | 6/6 | 6/6 | 6/6 | 6/6 | 6/6 | 6/6 | 6/6 |

These are two functions many times over. The
[register proofs](../../examples/c/search_paths.py) cover 96 of the
112 builds. In the other 16, twelve start with `push %rbp` and
four with `sub $0x28,%rsp`. A [second generator](../../examples/c/spill_paths.py)
proposes stack locations for these cases. It has to recover the inputs
at the comparison and the saved registers on return.

#### From disassembly to a path proof

1. Read the symbol position and a disassembly. Follow both
   successors of every conditional branch. For COFF use the end
   of the reachable instructions as a proposed extent. For ELF
   check against the symbol size. Keep the raw bytes of intervening
   alignment instructions.
2. Find the byte comparison. Propagate register contents from the
   ABI entry up to this point. [The invariant](../../examples/c/validation/paths.hthr)
   has one variable index, a decreasing number of bytes left and a
   history of earlier misses. The generator also proposes which
   registers now hold the length and the low eight bits of the
   needle. A different assignment changes the invariant.
3. Generate a proof of the path from entry to the first comparison
   or a return, then another from the comparison to its next visit
   or a return. Heather checks instruction decoding and symbolically
   executes the paths. A proof term for the wrong branch, a missing
   instruction or a wrong register need not type-check. The
   [branch lemmas](../../examples/c/validation/tests.hthr) handle
   operand order, zero tests, equality and unsigned comparisons.
4. [Compose the two paths](../../examples/c/validation/run.hthr)
   by induction. The program can only return or revisit the
   comparison with a strictly smaller count. The [certificate](../../examples/c/validation/certificate.hthr)
   connects the named object and source to a return with unchanged
   memory and vector registers, the stated register frame, the
   first-match property and the unique result of the parsed C.
   [The machine theorem](../../examples/c/validation/machine.hthr)
   retains the loading, permissions and undisturbed execution
   premises.

The [stack proof](../../examples/c/spill/certificate.hthr) changes
the memory conclusion. The caller lends a writable region below RSP
and, on Windows, may lend part of the home space above the return
address. The [slot check](../../examples/c/spill/area.hthr) places
each access inside the grant and keeps the return word outside it.
Outside that grant all bytes must agree on return. The input prefix
needed to reach the first match or the bound must be readable and
protected against those writes.

The 112 checks needed **35** distinct path proofs, 25 using registers
and 10 using the stack. Identical code under the same ABI can reuse
those proofs. Each use must still pass the independent source, symbol,
relocation and byte checks. A single file with the register cases
exceeded the 8 GiB memory limit. We split the work into four files
per method. The register replays contained 25,486, 25,446, 25,486
and 25,190 entries. The stack replays contained 25,205, 25,233,
25,233 and 25,205 entries. Each count includes shared imports.
All eight finished with zero axioms, unfinished entries or dependent
entries.

A control changed `38 14 07` to `38 0c 07` in both the object
and the quoted code. Leaving DL in the proposed disassembly failed
the decoding proof. Changing the disassembly to CL made decoding
pass. The iteration proof then failed because nothing established
that CL held the requested byte. Neither control involved a real
compiler error. Three more controls changed an offset in the stack
comparison, changed the slot loaded for the result and moved *every*
access to the index onto the return address. The generator read the
changed bytes and proposed the changed offsets. All three failed
the proof.

Both methods handle a scalar loop with a single byte comparison,
a unit stride and no internal calls. A different C algorithm or
vectorized implementation can meet the very same requirement and
need a different proof.

### Can the caller keep its stack budget?

Take the [original loop](../../bench/programs/find_byte/find_byte.c)
built by GCC 14 and the [early return](../../examples/c/early.c)
built by Clang 22. Both return the first matching index, or the
length on a miss. Can an existing caller switch just the provider?
We kept the first source, symbol name, ABI and stack grant, and
asked Heather for the [same judgment](../../examples/c/validation/exchange.hthr)
about the second object's bytes. Then we tried the converse.

The two numbers in each grant are bytes below incoming RSP and bytes
starting at RSP + 8. The second number excludes the return address.

| Target | Original GCC | Early return Clang | Original grant | New grant | Which substitution fits? |
| --- | --- | --- | --- | --- | --- |
| Linux | `-O0` | `-O0` | 44, 0 | 48, 0 | GCC in place of Clang |
| Linux | `-O0` | `-O3` | 44, 0 | 0, 0 | Clang in place of GCC |
| Linux | `-O3` | `-O3` | 0, 0 | 0, 0 | Both |
| Windows | `-O0` | `-O0` | 24, 32 | 40, 0 | Neither |
| Windows | `-O0` | `-O3` | 24, 32 | 0, 0 | Clang in place of GCC |
| Windows | `-O3` | `-O3` | 0, 0 | 0, 0 | Both |

The unoptimized Windows case shows why summing stack bytes would
be misleading. MinGW's 56 bytes include 32 on the other side of
the return word. Neither grant contains the other. With 40 below
and 32 above, Heather proves both versions satisfy the original
definition. These are sufficient allowances. A failed containment
test alone does not demonstrate a fault on any real call.

[Run this comparison](../../examples/c/README.md#replace-a-search-without-changing-its-caller)
and inspect `use_second` in the generated proof. The caller still
has to place the selected code at the entry, supply a valid return
and lend the stated memory. Under the [machine assumptions](../../examples/c/validation/exchange.hthr)
the code returns, preserves the vector registers and memory outside
the grant, and agrees with the original parsed source. RAX holds the
result, RSP reflects the return, and RCX, RDX and R9 may change.
For the same query, `same_value` compares answers even across ABIs.
Substitution itself requires a matching calling convention.

### Checking the actual text in Heather

`read.py --source-proof` adds a second way to reach a proof. Give the
independent reader **the name, expanded definition bytes, selected typedef
declarations, data model and callee interfaces**. The generated module
states that reading them succeeds and produces the Clang import.
The proof is `Refl()`. It works only if both sides compute
to the same typed program, including the widths, argument and local slots,
load indices, tests, jump destinations and return expressions.

[The importer](../../examples/c/typedefs.py) follows the compiler's
references to earlier unsigned typedefs. It quotes the declarations
including their semicolons. [Heather](../../examples/c/source/typedef.hthr)
starts from an empty scope, checks the specifiers in any valid order,
and resolves each alias by name. It checks the proposed underlying type,
then derives the widths used in the graph. For example, `size_t` and
`z_size_t` are `unsigned long` on this Linux build and `unsigned long long`
on MinGW. They stay 64 bits. The `uLong` declaration means `unsigned long`
in both builds, so its width changes. The [data model](../../examples/c/source/model.hthr)
also determines the size of `long` in the zlib record reader.

Keeping only the widths would lose a necessary check. The new
[prototype comparison](../../examples/c/source/prototype.hthr) keeps
the actual C types through the interface check in the
[linked zlib client](c-zlib-migration.md#can-both-declarations-have-the-right-width-and-still-conflict).
It only covers functions with an unsigned result and one named unsigned
scalar parameter. The expression reader still works at the width level.

1. The [scanner](../../examples/c/source/token.hthr) and
   [grammar](../../examples/c/source/grammar.hthr) use ordinary
   [parser combinators](../../lib/std/parse.hthr). The scanner has to
   consume the whole byte interval and the grammar the whole token list.
   [Precedence](../../examples/c/source/expressions.hthr) is explicit.
   For example `i < n && xs[i] != c` parses as a conjunction of two
   comparisons. A plain preprocessor line marker at the start of a line
   can interrupt the expression. This happens when a macro from a header
   expands `INT_MAX`. No positions, implicit casts or tokens from the
   compiler's tree are passed to the grammar.
2. The [resolver](../../examples/c/source/bindings.hthr) collects slots in
   declaration order. It separately tracks which locals are in scope. A
   typed position witnesses the lookup. The
   [type rules](../../examples/c/source/types.hthr) account for promotion to
   at least 32 bits, the difference between shifting and arithmetic, and
   the type of unsuffixed decimal and hexadecimal literals. Only nonnegative
   signed values are needed, apart from an explicit unsigned cast of `-1`.
   Check that arithmetic has an unsigned result. `CompEq::nat_eq_opt` lets
   a type transport **compute** when no conversion is required. The ordinary
   decision procedure can leave an opaque proof under the transport.
3. [Elaboration](../../examples/c/source/read.hthr) uses the same `Statement`
   type and emission function as the Clang route. The comparison is equality
   after emission. The [source theorems](../../examples/c/source/results.hthr)
   for the byte search and zlib state both successful parsing and actual
   execution for all allowed arguments. A direct call uses a
   [typed slot](../../examples/c/source/invoke.hthr) for each callee.
   `--source-proof` includes each callee definition and checks its body
   too. Each prototype in the caller comes from the corresponding function.
4. [A separate execution rule](../../examples/c/flow/structured.hthr) keeps
   a list of remaining statements. When the loop condition succeeds, it puts
   the loop itself after the body. It has no numeric jump targets.
   [The correspondence](../../examples/c/flow/agreement.hthr) is proved in
   both directions for every closed statement, including faults and calls.
   Each step uses the same argument values and callee contracts. Matching
   the next statement to a slice of code is the main
   [invariant](../../examples/c/flow/placement.hthr).
   [`structured`](../../examples/c/source/structured.hthr) recovers that
   exact tree from the successful parse and transfers the result. This
   checks the lowering of control flow. Both executions still share the
   expression, memory and call rules.

The [seven benchmark definitions](../../examples/c/source/bench.hthr)
are also literal substrings of their original files. In
[zlib's size definition](../../examples/c/source/zlib.hthr) `ZEXPORT` has
been expanded away. We reproduced those eight byte intervals with Clang 19
and 22. The [wrapper](../../examples/c/source/caller.hthr) has one spelling
and two environments, with `uLong` bound to 64 or 32 bits. The
[replacement result](../../examples/c/source/relink.hthr) holds of the
structured program under both environments. The tenth read-only definition,
`gz_intmax`, is generated in the per-build proof because line markers
contain filenames and visibility attributes vary across builds.
Leaving the old programs in place while changing `!=` to `==`, switching
`return lo` to `return hi`, or removing the widening cast in `dot`
makes the checker reject the respective proofs. A fourth test defines
`size_t` as 32 bits outside the quoted interval. Clang supplies the
changed type in the graph. The independent reader rejects the equality.

This establishes a claim about a small **specified reader**. It still
assumes that the selected intervals, lexical environment and target
correspond to the intended translation unit. In this dialect `size_t` and
zlib's `z_size_t` denote unsigned 64-bit words, and the four `uintN_t`
names denote the indicated unsigned widths. The simple CLI loader checks
these requirements against the selected declarations. In the standalone
benchmark fixtures and specialized readers the stated environments
remain inputs. The [typedef tests](../../examples/c/source/typedef_tests.hthr)
include an alias without its base, a forward reference and a Linux
declaration of `size_t` interpreted under the Windows model.
The checker requires plain ASCII identifiers, disallows shadowing, uses
a fixed set of operators and expects valid preprocessed definitions.
It does not implement C's preprocessing tokens, validate an entire
translation unit or prove its grammar and rules adequate for ISO C.
See the [negative checks](../../examples/c/source/rejections.hthr).

For broader coverage, check derivations from an industrial front end
and keep the supported derivations explicit. Extend scope checking to
the surrounding translation unit, including pragmas, conflicting and
repeated declarations and local typedefs. A more ambitious target
would be a grammar with a theorem about [its language](../../examples/compiler-sketch/parse_numbers.hthr)
and a simulation from the resulting structured tree into a published C
semantics. A pretty-printer round trip alone would leave the connection
to the engineer's file open.

## What a replacement theorem should mean

The simple examples are deterministic and terminating under their stated
preconditions. For real C we need to keep three quantifiers in view.

1. **Every allowed call.** Specify the profile, a relationship between
   initial states and a caller contract. Show that the contract is
   satisfiable, includes the intended uses and supplies everything
   required at each call site. Keep memory that belongs to the caller
   outside the callee's write footprint.
2. **Every allowed source choice.** Establish freedom from undefined
   behavior, including for all permitted evaluation orders. If a loop
   should always finish, establish progress and termination as well.
   One good execution cannot discharge those obligations. State a weaker
   compiler-specific guarantee explicitly if that is all that applies.
3. **Every observable replacement behavior.** Show that it is permitted
   by the source from a related state, with related return values and
   final memory. Include I/O, volatile events, calls, errors, faults and
   divergence as appropriate. Do not gain a proof by mapping an undefined
   source execution to arbitrary behavior or by giving a failing target
   the empty set of observations. Require progress and no new faults.
   If the API promises full equivalence, prove the reverse direction too.

For a deterministic total read-only routine observed only by calls,
this reduces to the same answer and unchanged observable memory.
If addresses escape, check the [function identity relation](c-windows-identity.md)
for the caller as well. That is why the direction of
`Preserved` in the example suffices. It carries a successful source
execution forward and the replacement is deterministic. That direction
alone would permit a nondeterministic replacement to add a wrong answer.

The [relation library](../../lib/std/core/relation/core.hthr) distinguishes
`MayRefines` from `MustRefines`. Reuse
[finite and infinite simulations](../../lib/std/core/relation/transition.hthr)
and [labelled transitions](../../lib/std/core/relation/labelled.hthr).
Use the same caller-facing contract for the imported program, the
replacement and the two object proofs. The [readback example](../../examples/c/store/replace.hthr)
demonstrates sequential composition for two direct calls with one
shared input block. Factor out a general rule that carries the
untouched part of memory through any sequence of such substitutions.
The [allocator example](c-libuv-resize.md) adds one mutable function
table. Its proof reaches a new provider and leaves an obligation about
what the provider does. The [bounded allocator](c-libuv-pool.md#replacing-a-second-callee)
discharges this obligation for selected calls. The comparison includes
an inlined copy and two linked providers. A change of provider can
require more stack even if every returned byte agrees.
Threads and arbitrary open contexts need
further generalization.

## Where Heather needs work

The broadest gap is a representation of C objects and their legal accesses.
The copy and record examples exercise a small part of it. Here is how to
turn the remaining work into tests of increasing scope. These are
proposals, with no change to the priority of other work.

| Investment | What is already useful | Test of a real improvement |
| --- | --- | --- |
| Signed integers, promotions and result types | [Words](../../lib/std/word.hthr), [checked signed addition](../../examples/c/position/arithmetic.hthr), [left shift](../../examples/c/shift.hthr), [integer returns](../../examples/c/convert/source.hthr), [enum promotions](../../examples/c/enums/conversion.hthr) and the signed record reader | Bring signed results and `_Bool` into the general expression language. Distinguish the signed type of a promoted byte product from its unsigned destination. Include minimum divided by −1, negative right shift and implementation-defined narrowing. |
| Object identity, lifetimes and stores | [Shared allocations](../../examples/c/store), [an overlapping move and its representation](c-libuv-shift.md), [a stale pointer](../../examples/c/pointer/controls.hthr), [resize, failure and release](c-libuv-resize.md) and [an allocator with its own storage](c-libuv-pool.md) | Support multiple live blocks sharing an arena. Track partial pointer copies through subsequent ordinary stores. Derive disjointness, one-past and zero-length obligations from the library contract at each call. |
| Layout, types and provenance | [Native layouts](../../lib/native/c_abi/layout.hthr), their [correctness proof](../../lib/native/c_abi/sound.hthr), checked record declarations, conditional reads, [field writes](../../examples/c/buffer/heap.hthr), [pointer accessors](../../examples/c/pointer/file.hthr) and [following a stored pointer into a second object](../../examples/c/field/follow.hthr) | Show that a function pointer retained in memory still has a compatible type across translation units. Cover subobjects, padding, bit-fields, unions, effective type, indeterminate bytes, alignment, character access and valid pointer reconstruction. Equality of numeric addresses cannot settle all of these. |
| Calls, effects and modular proofs | Explicit callee slots, [mutable callbacks](../../examples/c/install/finish.hthr), [failure and error effects](../../examples/c/resize/difference.hthr), [glibc's error getter](c-libuv-errno.md), [world interfaces](../../lib/std/world.hthr) and labelled steps | Extend the size wrapper to multiple translation units and a mutable out-parameter. Prove preconditions, returned ownership, allowed writes and observable events. Verify an allocator behind the import slot through failure, the Windows error getter and the return to C. Exercise `restrict` violations and separate, valid aliasing examples. |
| Practical ABI and linker support | [System V](../../lib/native/c_abi/sysv.hthr), [a struct result under two ABIs](c-libuv-buffer.md), [ELF](../../lib/native/elf/bridge.hthr), linked executable segments, the COFF reader, [linked PE slices](../../examples/c/install/linkage.hthr), [named DLL exports](c-windows-identity.md) and [x86](../../lib/x86) | Derive the dynamic relocation and provider binding from the files and loader rules. Extend the two-section DLL reader to imported calls and unwind metadata. Add an aggregate parameter and preserve escaping function pointers through folding. On a Windows builder run MSVC, clang-cl and MinGW with their actual headers and runtimes. |
| A C call from verified code | [A C leaf implements an import](c-zlib-migration.md#a-separate-check-through-the-heather-compiler), [a typed declaration](c-zlib-migration.md#what-can-the-typed-import-prove) and [a checked nested call](c-zlib-migration.md#what-if-the-callee-needs-stack-alignment) | Connect a typed declaration directly to an independently proved C definition. Follow a non-leaf provider through the whole return, including allowed register and memory effects. Keep the check of the stack address without requiring `-mstackrealign`. |
| Proof authoring and checking | Typed positions, the statement compiler, [loop rules](../../examples/c/reductions.hthr), the arena checker and the smaller independent kernel | Generate proof obligations per statement, with source locations. Factor word arithmetic from control flow and share computations in conversion. Independently recheck both the small models and the large proofs. |
| Cross-system reuse | [The K1 trust boundary](../trust-base.md) and the [export proposal](../../work/export-proofs.md) | Begin by aligning a single expression, a load and a loop step in two systems. A portable certificate needs a checked interpreter or sound translation in the receiving system and an assumptions report. An exported Rocq term cannot be cited in Heather today. |

An authoring test comes from [`c_dispatch`](../../examples/c/tactic/dispatch.hthr).
It checks the ABI argument, source contract, instruction requests and
return in one application. The proof can share the
[byte coverage argument](../../examples/c/tactic/coverage.hthr) with
`c_inspect`. A default proof argument currently cannot invoke a
user theorem with the earlier arguments of its enclosing declaration.
It would be useful to let a checked default such as
`by c_inspect(h, cert, actual)` run after the caller has supplied those
arguments. The test is to keep the same surface call, blame the first
uncovered byte on the actual caller, and replay both exports in K1.
[Current edit costs](../../examples/c/record/README.md#time-a-complete-caller-proof)
give a baseline including the cold start.

One [reproducible cost](../../issues/x86-closed-decoder-consumer.md)
appears between reading an instruction and using it. Heather can derive
the instructions of GCC's IPv6 guard from bytes alone. The execution
proof with those computed terms ran out of elaboration fuel. Give it
the same instructions with a checked equation per decode and that
proof takes 8.1 million elaboration steps and passes. Keeping those
terms available for symbolic execution would make a byte importer
considerably easier to use.

Record profile switches when stating the obligations. `-fwrapv` is a choice
about some signed operations. It cannot license an out-of-bounds load.
`-fno-strict-aliasing` constrains optimizations. It cannot extend a lifetime.
GCC documents [the specific semantics of these flags](https://gcc.gnu.org/onlinedocs/gcc/Code-Gen-Options.html).
Plain `const` and `volatile` confer no ownership or synchronization.
Save the floating-point and vector profiles for separate tests of rounding,
exceptions, fused operations, excess precision and fast-math assumptions.

Leave concurrency as a separate project. At minimum distinguish C11
atomics and data races, hardware order and the
[Linux kernel memory model](https://github.com/torvalds/linux/tree/master/tools/memory-model).
A proof for an undisturbed thread or a fixed interleaving does not establish
a lock-free algorithm under any of these models. A GNU11 parser for kernel
headers would be useful well before those proofs are possible.

For an example spanning several rows of this list, see the
[bounded allocator](c-libuv-pool.md). It supplies the implementation
required by an indirect-call contract in libuv. The proof covers the
return to C and a storage invariant that can serve another call.
On Linux the [live resize proof](c-libuv-pool.md#returning-the-old-bytes-to-a-real-caller)
follows both compiled wrappers through a copy, a change of ownership
and three writes to the allocator's bookkeeping. It can also establish
that an oversized request left the input intact.

## What was checked, and what is still trusted

A proof about an expansion does not certify the path from a checkout to
that expansion. A proof about an object has a similar boundary at load
time. A useful review starts with the following evidence.

| Stage | Checked evidence | What the user still has to establish |
| --- | --- | --- |
| Select a build | Command, working directory, driver, target, hashes, declaration intervals and expanded input in the [receipt](../../examples/c/read.py) | The intended build, configuration, generated headers, macro definitions and source. The tools can misreport that connection. |
| Import a body | Typed graph. For the narrower reader, parsing the literal expanded bytes yields the same graph, tree or procedure. `--load` also checks unsigned typedef chains. The record examples compare all measured offsets. | Adequacy of this fragment for the selected C dialect, scope, completeness of declarations and external bindings. The compiler and host tools still choose the bytes and supply the layout observations. |
| Prove a call | Explicit execution and return values, with hypotheses on inputs, access to memory, other calls and machine state. For writes, an account of the modified region and the frame. | The caller establishes these hypotheses. The example does not derive full C provenance, lifetime, ownership or initialization from arbitrary source. |
| Identify code | Complete object literals, symbol and relocation conditions, instruction decoding and execution in Heather. For the readback libraries this includes the linked executable segments. For strings, the handle caller, enum comparisons, SQLite frame prefixes and the allocator experiment we check selected slices, trusting the external section map and symbol selection. | Identity with the installed artifact, correctness of the processor and ABI models and their applicability to the run. Dynamic loading, CPU features and lack of contradictory interference are hypotheses. |
| Recheck | A replay file for each main group of claims. The harness demands zero axioms and no unfinished or dependent entries in the arena. | The [trusted base](../trust-base.md) of the checker used. The independent reference checker cannot finish all the same proofs today. |

### Replay measurements

In the [combined check](../../examples/c/README.md#replay-every-c-example-together)
we imported all 700 Heather modules under `examples/c` into one file.
It checked 37,430 declarations including the libraries. Both kernels
rejected the resulting 8,623,735 nodes at the default 8,000,000 limit,
even with `--partial`. With an explicit `--max-nodes 9000000` and
`--fuel 3000000000`, the arena replay finished all 52,004 entries.
It reported zero axioms, unfinished entries and dependent entries.
This covers the checked-in modules. The proof files generated from
particular builds get their own replays.

The [wrapper-first experiment](c-zlib-migration.md) on top of
`5fcd8dd7a` includes all four executables for each compiler in its
own replay. A single experimental wire for twelve links checked in
the frontend, but had 8,266,919 nodes, above the command's 8,000,000
node limit. This budget is separate from reduction fuel. The
per-compiler split preserves all the checks and leaves the replay
limits unchanged.

A later comparison using the library at `8282ae485` made it possible
to locate the costs. We read back the declarations by name, re-encoded
the full linked list and required byte-for-byte equality with each
replayed file before using its zero-based slot numbers.
[The 142 unfinished or dependent entries](c-reference.csv) identify
the declaration, owning module and wire digest. The same declaration
can have different numbers in different projects.

| Proof input | Entries in the complete arena replay | Reference unfinished | Reference dependent |
| --- | ---: | ---: | ---: |
| Benchmark and zlib graphs | 4,308 | 0 | 0 |
| Statement correspondence | 4,332 | 0 | 0 |
| Reordered loop test | 4,361 | 0 | 0 |
| `source`, wrapper substitution and reader controls | 5,733 | 30 | 9 |
| `search`, loaded `locate` | 6,330 | 13 | 8 |
| `size-linux` and `size-windows`, each | 5,752 | 13 | 13 |
| `write-linux` and `write-windows`, each | 5,957 | 7 | 4 |
| `sqlite`, frame inputs | 5,927 | 6 | 2 |

All ten arena replays used zero axioms. Three finished in the
reference kernel at the default budget. In a separate run both
kernels also finished the [first-match and invalid-read proofs](../../examples/c/first/wrong.hthr)
in 4,459 entries. In all seven incomplete projects the small kernel
ran out on [one short tokenization](../../examples/c/source/token.hthr).
The name lists for each Linux and Windows pair agree, even though the
proof inputs differ. An incomplete import includes expensive library
proofs, test examples, and the actual proofs of parsing the concrete
source. Making the tokenizer example faster alone would leave 82
other unfinished occurrences in these runs. [Further analysis](../../issues/small-kernel-c-loops.md)
should measure each contribution independently.

The following measurements predate that integration.
These are overlapping imports, **never additive**. Each row counts the
linked entries including all imported libraries. The arena replay finished
each row with zero axioms. In the last two columns the smaller reference
kernel used its default limit of 100 million steps **per declaration**.
An unfinished entry reached that limit. A dependent entry checked but
relied on an unfinished one. Any nonzero count means this replay was
incomplete. We did not accept partial replay.

| Input | Entries | Unfinished | Dependent |
| --- | ---: | ---: | ---: |
| Just the benchmark and zlib graphs | 4,299 | 0 | 0 |
| [General statement correspondence](../../examples/c/flow/agreement.hthr) | 4,323 | 0 | 0 |
| All top-level `examples/c/*.hthr` including the seven read-only proofs | 5,883 | 33 | 21 |
| [Wrapper and its callees](../../examples/c/source/relink.hthr) and [reader controls](../../examples/c/source/rejections.hthr) | 5,707 | 32 | 10 |
| [Population count from a parsed loop](../../examples/c/count/source.hthr) | 6,284 | 24 | 14 |
| Byte stores, controls and substitution | 6,552 | 41 | 28 |
| Record reader, controls and field loads | 5,906 | 16 | 3 |
| [Signed offsets and controls](../../examples/c/position/controls.hthr) | 6,004 | 19 | 8 |
| [Record update, controls and neighboring fields](../../examples/c/buffer/controls.hthr) | 6,085 | 21 | 12 |
| [Pointer fragments and lifetimes](../../examples/c/pointer/controls.hthr) | 5,949 | 11 | 2 |
| [Member reads and pointer paths](../../examples/c/field/controls.hthr) with [symbol names](../../examples/c/object/names.hthr) | 6,016 | 12 | 2 |
| [Integer conversion controls](../../examples/c/convert/controls.hthr) | 6,134 | 14 | 2 |
| [Enum declaration and conversion controls](../../examples/c/enums/controls.hthr) | 6,309 | 13 | 2 |
| [Both SQLite word writers](../../examples/c/sqlite/inputs.hthr) | 5,912 | 12 | 8 |
| [Four allocator wrappers](c-libuv-resize.md) with two compilers, either target | 5,980 | 5 | 2 |

See [the reproduction](../../issues/small-kernel-c-loops.md) for the
imports and the division between library and example costs. In particular
the pure control-flow theorem finishes while evaluating a parser on a
concrete string or proving an arithmetic bound can run out. This points to
conversion costs. A change to the meaning of C would do nothing to solve
them.

For the larger proofs we used the **arena only**. The fuel limit there
applies to the whole file. The harness picks a limit by group and fails
if any proof is unfinished. These are example runs on the specified
toolchains. A different compiler, path or library revision can change
the files. Counts include transitive imports. For zlib and libuv the
table uses a fresh check of the saved proof inputs against Heather
`f86bc7414`. Individual build receipts and the interactive reports
retain their original replay counts. For example, the zlib replacement
had 43,178 entries at `0aa5e070f`. Rebuilding at that revision reproduced
the original wire file byte for byte. Comparing the names of the entries
after accounting for the location of generated files explains the change
to 43,169. Seventeen benchmark and example entries left the imports and
eight reader entries joined them.

| Output of [check.py](../../examples/c/check.py) and the library experiments | Declarations | Arena entries |
| --- | ---: | ---: |
| `objects.k1`, search | 17,134 | 24,031 |
| `counts.k1`, population count | 21,488 | 28,928 |
| `copies.k1`, byte stores | 17,567 | 24,669 |
| `hosted.k1`, calls to `memcpy` | 17,615 | 24,758 |
| `callers.k1`, linked copy and search | 17,820 | 25,050 |
| `direct.k1`, Heather and original search | 31,658 | 41,956 |
| `replaced.k1`, linked caller with the new search | 32,047 | 42,603 |
| `again.k1`, getter after setter | 17,273 | 24,177 |
| `versions.k1`, zlib strings | 21,125 | 28,340 |
| `library.k1`, zlib arithmetic and records | 22,332 | 30,123 |
| `redirected.k1`, zlib with a new size calculation | 32,498 | 43,169 |
| `comparison.k1`, libuv mixed-compiler callers per target | 21,404 | 28,838 |
| `clients.k1`, Linux enum comparisons | 22,669 | 30,621 |
| `clients.k1`, Windows enum comparisons | 22,689 | 30,641 |
| `frames.k1`, four [SQLite builds](c-sqlite-frames.md) per target | 21,904 | 29,674 |
| `dispatch.k1`, [libuv allocation](c-libuv-resize.md) per target | 17,925 | 25,232 |
| `registration.k1`, allocator change and follow-up request per target | 22,194 | 30,089 |
| `changes.k1`, allocator controls per target | 22,199 | 30,108 |
| `restore.k1`, [`uv__free`](c-libuv-errno.md) per target | 18,468 | 26,141 |
| `linux.k1` or `mingw.k1`, header controls per target | 18,489 | 26,169 |
| `connected.k1`, Linux controls through the glibc getter | 18,699 | 26,525 |

## Reproducing the comparisons

The [example instructions](../../examples/c/README.md) start with a
single command after the release build. They also explain how to
keep a receipt, select one build, check a function from a `.i` file,
or audit another compilation database. Use a trusted build and fresh
output directories. Treat expansions and objects like source code.
They can include local paths and the contents of private headers.

### Compiler tests and real objects

We used a Linux x86-64 host, Python 3.12, GNU binutils, glibc, CMake
3.31.10 with Makefiles, GCC 14.2, 15.3 and 16.2, Clang 22.1.8,
MinGW-w64 GCC 14 and Wine 10. Debian's `gcc-mingw-w64-x86-64-posix`
package `14.2.0-19+27+b1` uses GCC `14.2.0-19`. Its driver reports
`14-posix` and its version macros report 14.0.0.
The freestanding Clang target needs no
Windows SDK for these small examples. It does need platform headers to
try hosted code. Use the actual [zlib tree](https://github.com/madler/zlib/tree/da607da739fa6047df13e66a2af6b8bec7c2a498)
with `zconf.h` in place. CMake runs on a private copy.

```sh
cargo build --release -p heather-k1-cli
export ZLIB=/path/to/zlib-1.3.2
export GCC=gcc CLANG=clang-22 MINGW_CC=x86_64-w64-mingw32-gcc-posix
python3 examples/c/profiles.py gcc clang mingw reader --zlib "$ZLIB" -o target/profiles.json
GCC=gcc-15 python3 examples/c/profiles.py gcc --zlib "$ZLIB" -o target/gcc15.json
GCC=gcc-16 python3 examples/c/profiles.py gcc --zlib "$ZLIB" -o target/gcc16.json
python3 examples/c/check.py --out target/c-check --wine --native --zlib "$ZLIB"
export RCFLAGS="--preprocessor=$MINGW_CC --preprocessor-arg=-E --preprocessor-arg=-xc --preprocessor-arg=-DRC_INVOKED"
python3 examples/c/zlib_audit.py "$ZLIB" --out target/zlib-check \
  --extra-gcc gcc-15 --extra-gcc gcc-16 --interposition --replacement --wine
```

`RCFLAGS` selects the matching preprocessor for `windres`. Set `WINE`
to your Wine executable if needed. Without Wine use `--drivers --objects`
in place of `--wine` for `check.py` and `--mingw` for `zlib_audit.py`.
Without a cross compiler omit the Windows switches. A different
instruction sequence can invalidate a proof. Inspect the saved object
before extending a certificate. The scripts do not silently downgrade
a failed proof to a successful test.

To recheck one artifact on its own, use for example
`target/release/heather replay --arena --fuel 1000000000 --json target/c-check/objects.k1`.
The [script](../../examples/c/k1.py) enforces the repository's process
limits and verifies the completion report. The greatest allowance in
these experiments was three billion steps for the whole arena run.
`target/release/heather replay --json target/c-check/claims.k1` exercises
the smaller checker and currently reports an incomplete replay.

### External semantics

* [CompCert v3.18](https://github.com/AbsInt/CompCert/tree/14d616046360a0b2611ebdfc2f98368af402e1f7)
  with bundled Flocq and MenhirLib, Coq 8.20.1, OCaml 5.3 and Menhir
  20240715. This tag's `VERSION` file says `3.17`. Pin the commit.
  Configure the source build with
  `./configure -clightgen -no-runtime-lib x86_64-linux`, then run
  `make depend` and `make -j2 clightgen`. Keep that build available.
* [Cerberus](https://github.com/rems-project/cerberus/tree/c36d9da3c5a981605f7ae819ea4309ecac65604d)
  with its dependencies including Lem, OCaml 5.3 and Dune 3.21.1.
  We built `make prelude-src` and
  `dune build --profile=release -j1 cerberus-lib.install cerberus.install`.
  For this local install tree set `CERB_INSTALL_PREFIX` to its
  `_build/install/default` and `CERBERUS` to the executable in `bin`.
* [CN](https://github.com/rems-project/cn/tree/79e22b503af135b02c69395ba4f50cd586a218b0)
  with Z3 4.13.3. Use the Cerberus revision pinned by
  [CN's dependencies](https://github.com/rems-project/cn/blob/79e22b503af135b02c69395ba4f50cd586a218b0/cn.opam),
  `a0f7071dbfe0d3a204d7a6257b8de8bc4b0a202a`. This is a **different**
  build. We used `dune build --profile=release -j1 cn.install`. Select
  this environment for the last command only, with `CN` pointing at
  the desired executable.

```sh
export COMPCERT=/path/to/CompCert LIBUV=/path/to/libuv-1.52.1
python3 examples/c/profiles.py clightgen --compcert "$COMPCERT" --zlib "$ZLIB" -o target/exports.json
python3 examples/c/profiles.py cerberus --zlib "$ZLIB" -o target/cerberus.json
python3 examples/c/check.py --cerberus --zlib "$ZLIB"
python3 examples/c/rocq/check.py "$COMPCERT" --zlib "$ZLIB" --libuv "$LIBUV" --coqchk --cn
```

The first command after setting `COMPCERT` checks both Csyntax and
normalized Clight for the full sample. The final command makes new
normalized exports in a temporary directory, checks the function and
linking proofs, then runs `coqchk`. To omit CN and its annotation check,
leave off `--cn`. These tools are optional. None of them is loaded by
Heather or its kernel.
