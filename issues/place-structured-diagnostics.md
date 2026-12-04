---
title: placement: structured never-silent diagnostics from place (fixing lex_tokens silent refusal)
status: closed
labels: [ownership,placement,diagnostics]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-04
updated: 2026-12-04
---

Found while stress-testing a multi-kind lexer (`lex_tokens`: 3 `&mut List<u64>`
outputs, outer `while` with two inner `while` loops inside nested `if/else`
arms). `lex_tokens` passed `heather check`, yet `heather compile-owned` failed
with:

> error: `owned fn lex_tokens` cannot be compiled to native code: placement
> (`owned::place_program`) refused it, though every function of its program is
> in the fragment `place` covers: a gap of `place` or of `place_why`
> (`lib/lang/ownership/place_why.hthr`)

## Root cause & diagnostic principle

`placement::place` (`lib/lang/ownership/placement.hthr`) returns
`Option<bytes_level::Program>` (`None` on any refusal), and a separate untrusted
walker `place_why.hthr` tries to guess which construct outside `Func::fragment`
caused `None`. Whenever `place` refuses for a reason `place_why` doesn't mirror
(e.g. `Callee::Refused`, `inline_body`/`inlines`/`outs_ok` checks on nested
inlined loops at `placement.hthr:773-855`, or slot/id checks), the user gets a
completely silent refusal.

We want to avoid maintaining arcane separate error-guessing heuristics: rich,
elaborate structured diagnostics produced straight from the actual failure point
(naming the exact function index/name, statement/path, callee/inline check or
slot state, and rough reason) are far better for both humans and AI agents and
cannot drift out of sync with `place`.

## Scope

1. Add a structured diagnostic path (e.g. `place_diagnose` / `Result`-bearing
   report mirroring every `None` site in `placement.hthr`, or having `place`
   itself delegate to a `Result` helper whose `Ok` projection is `place`) so
   `heather compile-owned` **never** prints "every function is in the fragment,
   yet `place` refused" — it always pinpoints *where* and *why*.
2. Diagnose and fix the actual `place` gap that refused `lex_tokens` (nested
   inner `while` loops inside `if/else` arms of an outer `while` loop with
   multiple `&mut List<u64>` outputs).
3. Add a regression test compiling and running `lex_tokens` (or its reduced
   repro) through `heather compile-owned`.

## Related
- [[owned-ergonomics-and-magick]]
- [[owned-nested-loop-pass-words]]
- [[place-complete-inlined-loops]]

## Log

- 2026-12-04: Fixed. (1) `place_diag` (lib/lang/ownership/place_diag.hthr) mirrors `place`'s own walk (`Func::place_at` / `place_go` with the same `PCx`) and reports `[function, node, reason, a, b, c]` frames, following a refusal into an inlined loop's walk; a walk it can't explain still yields a gap frame (reason 0), so compile-owned never refuses silently. `heather compile-owned` renders the frames ("in {function}, at node {n}: {fault}; then …"), with the old `place_why` fragment hint appended where it has one. (2) The lex_tokens refusal was the nested-loop reflection bug ([[owned-nested-loop-mut-buffer]]): the diagnostic, run with that fix reverted, says "a call of function 1 (one of its loops): the loop is inlined there, and its own walk refused; then in function 1, at node 44: a call of function 2 (an `owned fn` it calls): its results have no slots". (3) With it fixed, the certificate ran out of kernel fuel in one `refl` over a 388-id routine scope; staged it a node at a time (lib/native/bytes_level/bytes_level_scope_staged.hthr lemmas, crates/cli/src/owned/staged.rs `scope_text`). lex_tokens (eight entry words: text, three `&mut List<u64>` outputs) compiles, certifies with zero axioms and runs natively (examples/owned-native/nested.hthr, native_owned.rs). Tests: lib/_tests/lang/ownership/place_diag_tests.hthr.
