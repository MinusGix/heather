---
title: A match takes one value, and a pair in its place hides the recursion from the guard
status: open
labels: [frontend,elaboration,patterns,recursion]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A `match` takes one value. Several are matched as a pair, and that hides
the structure from the termination guard:

```
import list;
fn both<A>(xs: List<A>, ys: List<A>) → Nat {
    match xs, ys {                       // parse error: expected `{`, found Comma
        Cons(_, xt), Cons(_, yt) => 1 + both(xt, yt),
        _, _ => 0,
    }
}
fn both2<A>(xs: List<A>, ys: List<A>) → Nat {
    match Pair(xs, ys) {
        Pair(Cons(_, xt), Cons(_, yt)) => 1 + both2(xt, yt),
        _ => 0,
    }
}
```

```
error[elab/unclassified]: recursive call to `both2` is not structurally guarded: it
must occur inside a `match` on one of `both2`'s own parameters
```

Related, in the same arm grammar:

- an arm is a constructor pattern or `_`; a name that binds the whole
  value is refused (`other => 0` gives "`other` is not a constructor of
  `Option`");
- a numeric literal is refused (`0 => 1` gives "expected constructor name
  in a `match` arm, found Num(0)");
- there are no or-patterns (`A | B => …`).

## Why it matters

Rattle's x86-64 model ([[rattle-x86-model-adoption]]) matches on several
values throughout (an operand's size and its kind, two flags, a request
and its answer), names the whole value in a last arm, and matches on small
numbers.

## Until then

The importer matches a pair (`// workaround: [[match-on-several-values]]`),
prints a whole-value name as `_` with a `let` in the arm, expands an
or-pattern into one row for each alternative, prints `0` as `Zero`, and
leaves a declaration with any other numeric literal pattern untranslated,
to be done by hand. A recursive
function over two values has to be restated by hand as nested matches.
