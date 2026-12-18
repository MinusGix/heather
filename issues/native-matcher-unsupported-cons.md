---
title: native_matcher refuses refname with unsupported constructor Cons
status: closed
labels: [native,compiler,dsl]
area: heather-in-heather
milestone: [nh-front]
created: 2026-12-18
updated: 2026-12-18
---

In `perf/bench/regex/routes.hthr`, declaring `refname = "refs/(heads|tags)/[a-z0-9_/]+"` with `native_matcher def` instead of `native_regex def` fails during generation with `unsupported constructor Cons` for `refname_run`. The generic path (`native_regex def` plus `regex_run`) succeeds. The same failure was seen at `cc9d42495737` and `fc19428d3360` (docs/native/regex-benchmarks.md, "ALSO FAILING ON MASTER").

The message comes from `reflect_record_update` in `lib/lang/ownership/owned.hthr`, the last fallback of `reflect_ctor`. One guess, not yet confirmed: `closed_table` returns `None` for `refname::words()` or `refname::classes()`. The read then falls through to the list path, and the literal's `Cons` chain reaches the constructor reflector. `hex`, `ident` and `word` succeed. To find the cause, compare their literals and sizes against refname's, and check `closed_table`'s `HGlobal` and `table_words` conditions on them.

## Done when

`native_matcher def refname = …` generates and certifies `refname_run` and `refname_scan`, or the refusal names the real limit (for example a table size) in a message that says what to change.

## Log

- 2026-12-18: Root cause, in three layers, each fixed:

  1. A list literal past 256 elements (crates/elab/src/expr.rs VEC_ITEMS_ABOVE) elaborates as a 64-element Cons head and a fold over one vector node, so past entry 64 the table reader's whnf of the spine gives entries that are reads out of that vector, not `ofNat(k)` literals. `table_word` declined them, `closed_table` answered None, and the read fell through to the in-memory list path, whose literal Cons reached `reflect_record_update`. refname's word table is 340 entries (16 rows of width 20, plus the clamp row). Fix: `table_word` asks the host for `numeral(BitVec::toNat(entry))` for any other entry (lib/lang/ownership/owned.hthr, `table_word_numeral`); the certificate still decides it.
  2. The certificate spelled the 4096-byte table piece (512 words padded) as one Cons spine 4096 deep, which overflowed the checker's stack; and stated in any spelling, one routine's `emits_0` and its piece's `piece_is` evaluated all 512 words' bytes in one declaration, past the kernel's fuel. Fix: `table_read_prog` lays a table past 256 entries out as consecutive `table_piece` items of 256 entries (lib/std/arch/x86_64/x86_64_stack_runs.hthr: `table_chunks`, `table_pieces`, `chunks_bytes_table`, `table_pieces_back`, `table_pieces_len`, `Site::pieces_resident`; `resident_join` in x86_64_fetched_code.hthr); `moves_table_read` takes the chunks, and the FunctionIR and bytes-level table proofs go through `table_read_prog_within`. A table of 256 entries or fewer is one piece, as before. crates/cli/src/native/verified.rs spells a piece of eight or more whole words as `x86_64_stack_runs::table_piece([words])`, the emitter's own term, so emission compares syntactically.
  3. A program of up to four routines stated its bytes by one `refl` mapping `toNat` over all of them; refname_run is 10.4 KB. Fix: crates/cli/src/owned/staged.rs takes the byte-prefix chain (`labels::byte_prefixes`) for any program past 4096 bytes, not only for staged-rooms programs.

  refname_run and refname_scan (examples/owned-native/matchers.hthr) certify with `EndToEnd` and agree with a C matcher on 100k inputs (crates/cli/tests/native_owned.rs `owned_native_matcher_with_a_long_table`).
