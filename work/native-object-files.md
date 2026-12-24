---
title: Object files with proved code that C can link
reviewed: 2026-12-24
---
## Done when
`heather build` gives a C program every function that the new compiler can compile, with a proof about the exact file, and no function goes through C any more.

## Evidence
- Functions that call others, and themselves, are linked into a C program too, and the header says how much stack each needs.
- `heather build buffers.hthr --export sum --export memchr --obj found.o --header found.h` works for functions on machine words, `Bool` and buffers. The kernel checks the file before it is written, and `--proof` keeps the proof.
- A test links `sum`, `memchr`, `memcmp` and `lower_bound` into C programs in three ways and compares them with plain C, also for empty buffers and for buffers that end at a page which can't be read. Another calls one function of each shape.
- A function that can't be compiled is refused by name and with the reason. Nothing falls back to C.
- Small wrong files are refused, and a file with a symbol at the wrong place is proved to break the claim (`lib/native/examples/object.hthr`).

## Remaining
- Functions on `Nat` still go through C, and the output says so. [[no-c-in-the-build]] lists what each kind needs.
- A file has only code: no tables of constants and no relocations.
- A function has what it calls in its own code, so two that call the same one have a copy each.
- A called function needs `register native` in Heather first, as the reader says.
- A build of four functions takes 7 seconds, most of it for loading the compiler's proofs. The first one in a new project takes about a minute.
- A `spec fn` that is called by an exported function isn't refused.

## Decision
Questions 20 to 24 at the end of [section 12 of the design](../docs/native/compiler-design.md#questions-about-object-files), each with a recommendation. The first asks how long C stays for functions on `Nat`.

## Resume
A table of constants as a second section: describe it in `Elf::read` first, then add it to `Linked`. One copy of a function that several others call needs relocations, or one theorem about the code of a whole file.

## Handoff
- `lib/native/object/`: `format` (what a file means), `write`, `linked` (what is assumed about the linker), `exported` (the theorem), `outcome` (what the command asks the kernel). [What it rests on](../docs/trust-base.md#object-files).
- `crates/k1-cli/src/build/native.rs` is the command, and `crates/k1-cli/tests/objects.rs` the tests. `Client::elaborate` in `crates/k1-modules/src/lazy.rs` elaborates one source and evaluates it.
- [[many-imports-rescope-names]] is the time, [[native-reader-long-functions]] the limit on one function, [[spec-fn-in-compiled-code]] and [[flat-tuple-expressions]] came up on the way.
