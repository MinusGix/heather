---
title: "heather check points at the declaration, not at the expression that read refuses"
status: closed
labels: [diagnostics,native]
area: infrastructure
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

The test `what_has_no_code_is_refused_with_the_expression_at_fault` in `crates/k1-cli/tests/native_read.rs` fails in 24 of its 30 cases. The message of `read`
is right, but it stands at the declaration that says `by read`:

```text
f0_0.hthr:6:1: error: `read` can't make code for `Nat`: the function gives something of this type back, and no register or buffer holds it. …
fn f::native → Native(f) { by read }
^
```

It should stand at `Nat` in `fn f(n: Nat) → Nat { n }`.

## Since when

Commit 2a090df73, "heather check shows every error and every hole". The test passes on its parent 3ce303af8 (4 passed) and fails on it (3 passed, 1 failed). It fails in the same way on
claude/next at 4f2b5fcec and 33bf64154.

## Probable cause, not checked

`read` finds the place by elaborating the function once more, in `Module::blame` (`crates/elab-v2-arena/src/blame.rs`), which `crates/elab-v2-arena/src/lib.rs` calls for a failed
declaration. `heather check` now takes its errors from `every_error` in `crates/k1-modules/src/editor.rs`, which goes through a file in another way. If that way doesn't come
past `blame`, the editor has shown the wrong place all along.

## Done when

The test passes, and the editor shows the same place as `heather check`.

## Log

- 2026-12-24: Done since a9091043a, "An error in another declaration keeps its place". The search for every error put the place of the declaration over the one that `read` had found. The test passes, and the editor
  takes its errors from the same search.
