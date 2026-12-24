---
title: A parameter can be named only in some calls
status: open
labels: [elaborator,bug]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`f(a = x)` says "there is no parameter `a` here" although `f` has one, if all parameters of `f` are explicit and
`f` is a function, or comes from another file. Measured on 2026-12-24 with

```heather
theorem leads(a, b: Nat, h: a == b): (b == 0) → (a == 0) { |r| h.trans(r) }
fn twice(n: Nat) -> Nat { n + n }
fn give(n: Nat := 3) -> Nat { n }
```

| | in the same file | from another file |
|---|---|---|
| `leads(a = x, b = y, h = p)` | works | no parameter `a` |
| `leads(_, _, p)`, where `p` is `y == x` | works | type mismatch |
| `twice(n = 2)` | no parameter `n` | no parameter `n` |
| `give(n = 2)`, which has a default | works | works |

The second row is the same flaw. If a proof fails, the elaborator tries again and begins with what is expected of a call
(`retry_forward`). That only leaves an argument for later if the parameters of what is called are known
(`call_with` in `crates/elab-v2-arena/src/surface.rs`). So a proof can stop working when its lemma moves to another file.

## Where

The names and kinds of the parameters are in `Module::modes`. Two places leave them out if all are explicit:

- `item_now` in `crates/elab-v2-arena/src/lib.rs`, for a function. For a theorem and an axiom they are recorded.
- `form_of` in `crates/k1-modules/src/lib.rs` (`plain`), for everything that is imported.

## What to do

Record them always. What to look at: `retry_forward` would then do something for many more calls, so some terms can
change (`scripts/same-terms`), and each import carries its names, which costs memory. More programs are accepted than
today, so Minus decides whether it is wanted. If it isn't, the message should say why the name can't be used.

## Done when

All rows of the table work in both columns, or the message is true. See also [[second-try-changes-the-statement]].
