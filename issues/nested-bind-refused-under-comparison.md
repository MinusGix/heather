---
title: A nested bind under a comparison is refused as a bind in a type
status: open
labels: [frontend,parser,elaboration,monads,diagnostics]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A nested bind under a comparison is refused, with a message about
something else:

```
import option;
fn get(n: Nat) → Option<Nat> { Some(n) }
fn test(n: Nat) → Option<Bool> {
    Pointed::ret((<- get(n)) == 3)
}
```

```
error[parse/syntax]: parse error: a nested bind `(<- e)` is supported in
function/lambda value expressions, not in types, proofs, or quoted code
```

This is a function's value. The comparison is read as a proposition (a
type) before anything says a `Bool` is wanted, and a bind in a type is
what the message refuses. Naming the action first is accepted:

```
    let v <- get(n);
    Pointed::ret((v == 3: Bool))
```

## Why it matters

In Rattle's x86-64 model ([[rattle-x86-model-adoption]]) the usual shape
of a check is a comparison of something just read:
`if (← regs).cpl != 0 then raise …`, `when ((← readFlag) == expected) …`.

## What is wanted

`(<- e)` under a comparison in a value, bound ahead of the statement as
elsewhere; or, failing that, a message that names the comparison. It goes
with [[comparison-of-comparisons-not-read-as-bool]]: both are the
comparison being taken for a proposition where a `Bool` was meant.

## Until then

The importer binds such an action, and those that run before it, by name
ahead of the statement (`hoist` in `scripts/lean-import/translate.py`),
under `// workaround: [[nested-bind-refused-under-comparison]]`.
