---
title: An arm that names the matched value gets the outermost one in a match with `with (ih)`
status: open
labels: [language,diagnostics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

In a `match` with a recursive result (`with (ih)`), an arm that uses the value being matched gets the outermost value at every level. The same function
written with a direct call gives what one means. Both are accepted, and nothing says that they differ.

## Example

```heather
inductive T { leaf, one(t: T), two(t: T) }

// Meant: take away each `one` at the front.
fn plain(t: T) → T {
    match t {
        one(_) with (ih) => ih,
        _ => t
    }
}
theorem a(): plain(T::one(T::leaf)) == T::one(T::leaf) { Refl() }   // not leaf

fn plain2(t: T) → T {
    match t {
        one(t) => plain2(t),
        _ => t
    }
}
theorem b(): plain2(T::one(T::leaf)) == T::leaf { Refl() }
```

With `generalizing`, the name means the current value, as in the direct call:

```heather
fn gen(t: T, n: Nat) → T {
    match t generalizing (n) {
        one(_) with (ih) => ih(Succ(n)),
        _ => t
    }
}
theorem c(): gen(T::one(T::leaf), 0) == T::leaf { Refl() }
```

So a word that is there for another variable changes what `_ => t` means. All of this was checked at `d0db5fc58`.

The first form can be explained: `ih` is this whole `match` for the smaller value, and `t` is a name from outside it. But `_ => t` reads as "leave it as it is".

## Where it has bitten

- `dataMembers` in `lib/k1/syntax/fmt.hthr` is `plain` from above. `dataMembers(SGeneric([120], SName([121])))` is the whole `SGeneric(…)` again,
  although it is there to take it off. The file is the formatter written in Heather, not the one behind `heather fmt`. `fmtRender` in it is right, because it has `generalizing`.
- `choose` in `examples/compiler-sketch/whichever.hthr`, while it was being written: `_ => c` put the whole function in the place of its last line. The program
  still passed its check, since it was a correct program, only another one.

A rough search over `lib/` and `examples/` found no other function with it. In proofs a wrong one doesn't check.

## What could be done

1. **Let the name mean the current value everywhere,** as with `generalizing` and with a direct call. This is what I would do. Each arm knows its own value, since it is the pattern.
2. **Or refuse it:** an error when an arm of a `match` with `with (…)` names the matched variable, which says to write the pattern again (`leaf => T::leaf`), or to name the outer
   value first (`let whole = t;`).
