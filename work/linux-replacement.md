---
title: Replace a Linux library routine with a proved Heather version
reviewed: 2026-12-30
milestone: hih-foreign-code
---
## Done when
You can link the same C program with either the original object file or Heather’s replacement. A proof about both files tells you why the caller gets the same result and what memory each routine can touch.

## Evidence
For `find_byte` the [same C caller](../examples/c/caller.c) links with
the original or the replacement. A [proof about both](../examples/c/direct/paired.hthr)
gives the first match or the length and states which registers and memory
are preserved. This works with the ELF files made by GCC and Clang at
`-Os`. The [example](../examples/c/README.md) also checks two COFF files
for the original.

In the [readback caller](../examples/c/copy_find.c), the GCC and Clang
objects copy first and search second. We [checked the linked bytes](../examples/c/caller/linked.hthr)
and [relinked](../examples/c/caller/replace.hthr) with the generated
search. In both versions the result and final live memory
[agree](../examples/c/caller/compare.hthr), even across address layouts.
We also [checked zlib objects](../docs/surveys/c-zlib-functions.md)
and replaced `compressBound_z` in a real build. One compiler had already
inlined the call.

## Remaining
The proof about linked copies assumes the executable segment is loaded
verbatim. It covers private calls in those shared objects. The zlib
wrappers that go through the linkage table assume its resolved contents.
Check the dynamic resolution and stack conditions for a real shared
library routine with a pointer argument.

## Decision
Minus, 2026-12-24, on the elaborator, and then on libraries in general: "Essentially plan on doing similar thing for various libraries in due time for our own proven versions to make replacing easier without modeling all of C/C++/Rust." So no model of C or Rust is made. Whatever a compiler wrote is read as machine code. A first version of ours stays close to the original, with a similar interface, so that the proof has less to bridge.

## Resume
Run `python3 examples/c/check.py --objects --native` after building the
release CLI. See [the search contract](../examples/c/direct/returns.hthr)
and [the library comparison](../examples/c/zlib_audit.py). The
[source experiment](design-c.md) can help find a specification. A proof
on the bytes can establish it independently of any C front end.

Take `memchr` from `lib/native/examples/buffers.hthr` and the bytes gcc makes for the same loop. State both theorems with the statement in `lib/native/machine/called.hthr`, and prove that they give equal answers. Check empty and last-byte cases.

## Handoff
See [[foreign-binary-contracts]] and `docs/native/verified-drop-in-equivalence-design.md`. The model is `lib/x86`. The old proof about `strlen` is `git show legacy-final-2026-12:crates/cli/tests/fixtures/lift_obj/c_strlen_mode1.hthr`. Record build flags, conditions on the input, the memory it may touch and the registers it must keep.
