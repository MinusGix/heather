---
title: Prove what existing C does and replace one function at a time
reviewed: 2026-12-31
milestone: hih-foreign-code
---
## Done when
Choose a function in a real build, see which assumptions it needs, and
prove a call. Replace it and recheck the same caller. Include a routine
that writes a buffer while keeping its neighbors intact.

## Evidence
The [feature tables](../docs/surveys/c-features.md) collect the
implemented readers, models, proofs and checks on real builds.

Heather reads the expanded byte search and proves that it stops at
the first match. The [same caller](../examples/c/copy_find.c) copies
bytes and searches the destination. [After relinking](../examples/c/caller/compare.hthr)
with the generated search it still returns the same value and leaves
the same live memory. This includes disjoint ranges of one allocation.

The [source comparison](../examples/c/README.md#compare-two-versions)
also carries the first-match guarantee across an early return. A
slightly different edit loses that property. Both a proof and a
compiled caller distinguish the resulting answers on a one-byte array.
The [object comparison](../docs/surveys/c-source-survey.md#did-the-compiler-preserve-the-edit)
establishes precisely when the answers differ. GCC and Clang both
eliminated the loop in the incorrect edit. This preserves that edit
on readable prefixes. Each correct edit can also use the other
compiler's original object on the same ABI. [The validator](../examples/c/README.md#check-an-object-you-already-have)
can generate the decoder, entry and iteration proofs for a new
register assignment directly from an existing object. [Both kernels](../examples/c/first/domain.hthr)
check the exact source domain from typed programs. The machine
proof requires readable input through the first match or up to the
bound. It handles a three-byte array with a match and `n = SIZE_MAX`.

[An automatic check](../docs/surveys/c-frames.md) proved returns,
preserved registers and data accesses for 182 of 2,120 definitions
in six builds. It can bound writes by the field lent to a setter
without a proof written for that function. It leaves the return
value open.

The [decoder inventory](../docs/surveys/c-libuv-decoded.md) reads
objects from an existing build. For twelve shared files it gives
`Program` proofs for 204 of 571 symbols, including 94 without a
previous proof of their frame or result. Relocations are the main
obstacle to using that path on a whole object.

[The scalar checker](../docs/surveys/c-scalar.md) reads an expression,
checks the chosen integer semantics and follows a linked call back
to its caller. A compiler can evaluate a machine negation that would
overflow if evaluated in C. A source refinement has to preserve every
defined result. Its converse can fail on one input.

An [edit to libuv](../docs/surveys/c-identical-objects.md) left four
linked executables byte-for-byte unchanged. The GCC and Clang source
snapshots both admit a checked refutation of the edit. The original
proof about the bytes still applies. [Existing builds](../docs/surveys/c-scalar.md#working-with-existing-source-and-binaries)
can supply the preprocessing commands, objects, linked calls and tail
jumps for these comparisons.

The [caller experiment](../docs/surveys/c-caller-range.md) checks a
proposed input condition from a third C definition. With `--exact`
it must admit precisely the arguments giving a common defined result.
For two direct forwarders, the proof follows the argument calculations,
tail jump and return and establishes exactly which caller inputs work.

[CompCert and Cerberus](../docs/surveys/c-libuv-clight.md) take the
same slices. Both Clight executions give the same number on every
input. Cerberus exhibits the undefined source intermediate. The
machine comparison includes two CompCert objects which save the
stack pointer. An assembly caller observes this difference through
both returns without changing the C result.

[Returning to the expanded C](../docs/surveys/c-libuv-flags.md) gave
a proof of the value for five libuv queries in four builds. For
`uv_udp_using_recvmmsg` we reproduced a platform difference with
a public sequence of calls. For `uv_is_active` the theorem describes
a difference whose reachability needs separate evidence.

[Linking a timer setter to a getter](../docs/surveys/c-libuv-updates.md)
gives a stronger result for a shared field. We varied the compiler of
the caller, writer and reader independently. The theorem accounts for
the spill, two distinct return slots, both calling conventions and the
updated heap. The distinct compiler choices need no intermediate-state
assumptions at the call site.

[Four archive members](../docs/surveys/c-libuv-buffer.md) implement the
same struct constructor. One ABI returns two registers. Another puts the
result in a caller-supplied object with the fields in a different order.
These proofs need separate layout and calling convention checks.

We checked [84 of 1,910 definitions across twelve zlib builds](../docs/surveys/c-zlib-functions.md),
including the actual bytes of a setter and two observers. Replacing a
size calculation worked at a call site. Another build had inlined it.
[Replacing the wrapper first](../docs/surveys/c-zlib-migration.md)
leaves a C object providing a Heather import. We checked both calls in
one client across sixteen links. In four controls the replacement had
the right bytes and alias, but the actual call went to the old code.
The [combined libuv run](../docs/surveys/c-libuv-coverage.csv) covers
144 of 2,794 definitions with a body proof and 44 more with a frame
proof. For [one Windows switch](../docs/surveys/c-libuv-dispatch.md)
we checked the client object, 828 relocated table words in two libraries,
and the complete set of inputs where the result agrees with Linux.
The set contains exactly one positive input.
In a client of one getter, [changing Clang's Windows target](../docs/surveys/c-source-survey.md#can-a-correct-getter-give-a-different-answer)
changed one byte and the answer for every negative limit.

[Two Windows DLLs](../docs/surveys/c-windows-identity.md) make a
separate obligation visible. Changing an LLD flag left both functions
correct for every call but made their pointers compare equal in a
helper. Any replacement whose address can escape must preserve the
identity observations of its callers as well.

The [SQLite frame writer](../docs/surveys/c-sqlite-frames.md) shows
how to check an inlined function and substitute two calls independently.
The [libuv allocator](../docs/surveys/c-libuv-resize.md) shows which
bytes survive growth, why a failed resize can end a lifetime and which
callback runs after changing the table. The two-call proof reaches
the import slot of a real runtime. A [getter declaration](../docs/surveys/c-libuv-errno.md)
changes the number of lookups. Both strategies check through the return
from `uv__free` given the handler contract. On Linux we also proved
the resolved jump and glibc's access to thread-local storage.

[The IPv6 shift](../docs/surveys/c-libuv-shift.md) compares a loop
in libuv with three substitutions that call `memmove` and `memset`.
It proves the exact precondition for each length. From the guard
in four original archive members, Heather checks the zero-count
bypass, scalar loops and Clang's word copy. In eight linked images
it accounts for every changed byte between the guard and the exit.
The surrounding parser and final output copy have been tested
through the public caller. The wrong length loses bytes in
138,816 calls.

[The string copy](../docs/surveys/c-libuv-strscpy.md) has a complete
machine proof for the four original objects and sixteen linked calls.
An input-only condition characterizes exactly when scanning first and
calling `memmove` preserves every cell. The caller's use of the return
changes that condition. We checked both rules on the two expanded bodies
and all 602,288 pairs of calls.

[The public error-name caller](../docs/surveys/c-libuv-errname.md)
provides the missing precondition for a real replacement. Every one of
its 85 cases passes a read-only literal. The two source versions preserve
each other's outcomes, including on the default path with an open
formatter. The numeric inputs agree on just 18 of the names. Across
eight original images we checked the public entry, two jump tables,
344 near calls to the copy and the return paths. For every other input
we reach the linked formatting destination with the source arguments.
The return theorem needs a formatter contract only on those inputs.

## Remaining
Most functions have no verdict. Three of 159 zlib definitions fit the
general read-only importer. We need a broader account of integer
conversions, the lifetime of objects and the effects of calls. The
Windows experiments use Clang, MinGW and Wine. Try Microsoft's compiler
with its headers on a Windows builder. The independent small kernel
can check the graphs and the three search outcomes but runs
out on the full reader.

The [typed import](../docs/surveys/c-zlib-migration.md#what-can-the-typed-import-prove)
produces a caller with an assumption about its C provider. For the zlib
builds we can check the actual caller and both providers separately
without that assumption. The [stack test](../docs/surveys/c-zlib-migration.md#what-if-the-callee-needs-stack-alignment)
found a missed alignment requirement behind a correct numeric result.
Padding the caller's frame repaired that case. We still need a general
rule connecting the typed assumption to a proof about C with memory
effects.

## Resume
Start with the [example](../examples/c/README.md) and
[what Heather needs](../docs/surveys/c-source-survey.md#where-heather-needs-work).
The [bounded allocator](../docs/surveys/c-libuv-pool.md) supplies
the [callback contract](../examples/c/resize/compose.hthr), including
the two failure policies. A live resize now has a machine proof of
the returned bytes. Extend the example to two simultaneously live
allocations with one serving as a caller frame. Keep the [object route](linux-replacement.md)
available for unsupported sources.

## Handoff
`examples/c/read.py --list` reports the first obstacle in each definition.
`--database` selects a build and `--load DIR` saves a checked import.
[`validate.py`](../examples/c/validate.py) checks a saved search
against an existing object. [The comparison across optimization levels](../examples/c/README.md#try-the-same-source-at-different-optimization-levels)
exercises eight compiler and target combinations.
Add [`--gcc-info`](../examples/c/README.md#load-with-gcc-alone) for
GCC builds, including the SQLite writer on Linux and Windows.
`--prove-as find_byte` also requires the first-match theorem for that input.
[The library audit](../examples/c/README.md#audit-an-existing-build-with-gcc-and-clang)
compares source ranges, objects and proofs. The
[migration run](../examples/c/README.md#replace-the-wrapper-first)
keeps all four ELF inputs together per compiler and checks their
relocations and destinations. See
[[small-kernel-c-loops]] for replay costs and the [combined example](../examples/c/README.md#replay-every-c-example-together)
for the explicit wire size limit. The [Rocq results](../examples/c/rocq)
are independent of Heather. This proposal leaves the priority of
the binary work unchanged.
