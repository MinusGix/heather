---
title: heather check stops at the first error
status: closed
labels: [diagnostics, cli, ergonomics, lost-in-cutover]
area: infrastructure
milestone: [none]
created: 2026-12-23
updated: 2026-12-24
---

Three mistakes, one message:

```heather
theorem a: 1 = 2 { Refl() }
theorem b: 1 = 3 { Refl() }
theorem c: missing = 3 { Refl() }
```

`heather check` reports `a` and stops. You repair it, run it again and learn about `b`.
With several files, only the first error of the first bad file is shown. The old checker went on
after an error and listed all of them, each at its place.

This hurts most after a change to something that many files use. Someone has to repair one
place, wait, and repair the next, without knowing if there are three more or three hundred.

## Wanted

- Go on after a declaration that fails. A theorem with a readable statement can be taken as
  stated, so its users are still checked.
- What uses a broken function or type gets a short hint that names it, and no error of its own
  that may be false.
- Other modules that don't import a broken one are checked as well.
- The last line counts: `3 errors in 1 file`. The exit status stays 1. Nothing about a
  broken module goes into the cache.
- Errors come in the order of the files and lines, however many threads run.

`pass` in `crates/k1-modules/src/lib.rs` goes over a file one declaration at a time and returns
at the first error. The editor already goes on, as described above (`Walk` in
`crates/k1-modules/src/editor.rs`). `heather check` could run it over each file that has an
error, so that there is one way to go on and both show the same.
A set limit keeps a broken core file from printing thousands of lines.

## From the audit of 2026-12-24

- Several mistakes of spelling in one file: the parser finds them all, and only the first is printed.
- Two holes in one proof, `⟨?one, ?two⟩`: only `?one` is shown. Someone who sketches a proof wants to see all that is left. An unfinished proof should print every hole of its declaration, each with its goal and context.

## Done when

The three theorems above give three errors in one run.

## Log

- 2026-12-24: Done: `heather check` takes the walk of the editor over each module that failed (`every_error` in `crates/k1-modules/src/editor.rs`), and
  goes on with the modules that do not import it. The elaborator notices when something looks for a declaration that failed
  (`crates/elab-v2-arena/src/missing.rs`), so what only uses it is one note. Every `?hole` of a proof is shown. A name with an error never
  means an imported declaration instead. `a_check_shows_every_error` in `crates/k1-cli/tests/diagnostics.rs` tests all of it.
