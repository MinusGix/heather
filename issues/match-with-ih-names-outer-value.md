---
title: An arm that names the matched value gets the outermost one in a match with `with (ih)`
status: closed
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

## What existing code means by it

Both. I looked at every function in `lib/` and `examples/` where an arm of such a `match` names the matched value (a rough search by text). That is five functions and one that was never committed:

| Function | It wants | It got |
| --- | --- | --- |
| `free` in `lib/native/machine/plan.hthr`: is what lies in this register also somewhere else? It has to look through *all* of `hs` | the outer value | the outer value |
| `mono_carrier` and `mono_dictionary` in `lib/std/tactic/core/mono.hthr`: having found an order, they look for its rules in the whole table `es` | the outer value | the outer value |
| `dataMembers` in `lib/k1/syntax/fmt.hthr`: take the parameters off the fields | the current value | the outer one: **wrong** |
| `choose` in `examples/compiler-sketch/whichever.hthr`, while it was being written: `_ => c`, leave this line of code as it is | the current value | the outer one: **wrong** |

`fmtRender`, in the same file as `dataMembers`, wants the current value and gets it, since it has `generalizing`.

- `dataMembers` is repaired. With the bug, `struct P<A, B>(n: N) { x: A }` was printed with its parameters again among the fields. `fmtParametersOnce` and `fmtParametersRoundtrip` fail without the repair. The test for structs that was there before has no parameters. (This is the formatter written in Heather, not the one behind `heather fmt`.)
- In `choose` it put the whole function in the place of its last line. The program still passed its check, since it was a correct program, only another one.

In proofs such a name is common and harmless: a theorem that means the wrong one doesn't check.

## What the language should do

**An error,** in a function, when an arm of a `match` with `with (…)` and without `generalizing` names the matched value. The reader of the code can't tell which one is meant, and the two bugs show that the writer can't either. There are two ways out, and both work today, so the message can offer them:

```text
error: `xs` is the value from outside this `match`, also in the recursive result `ih`
  7 |         Cons(x, _) with (ih) => Cons(count(x, xs), ih)
    |                                                ^^
  help: for the whole list, name it before the match: `let all = xs;`
  help: for the list at this point, call the function itself: `Cons(x, rest) => Cons(count(x, xs), often(rest))`
```

For `[7, 7]` the first counts `[2, 2]`, and the second `[2, 1]`.

**Why not let it mean the current value?** I had recommended that first. It is what `generalizing` and a direct call do, and what `_ => t` looks like. But `free` and the two in `mono.hthr` would change their meaning without a word, and `free` would then miss copies that come earlier in the list. After the error has been there for a while, nobody relies on the old meaning any more, and the name could be allowed again with the new one.

**What it takes** (read in the code, not tried):

- The place is `cases_of` in `crates/elab-v2-arena/src/nominal.rs`. There all is known: the matched value, the names after `generalizing`, and which arms have `with (…)` (`arm.kind.ih`). `self.proving` says whether this is a theorem.
- The error is for a `match` on a plain variable, outside of theorems, without `generalizing`, with `with (…)` in at least one arm. *Every* arm counts then, also one without `with`: in the example it is `_ => t`.
- An arm may give the name a new meaning, as in `one(t) with (ih) => t`. That is fine. So the test has to follow scopes, and a search for the word isn't enough.
- `let all = xs;` before the match must stay allowed, so the test is about the name and not about the value.
- A refusal test for the message, and one each for the two ways out, `generalizing`, a theorem, and an arm that binds the name again.
- `free`, `mono_carrier` and `mono_dictionary` need the `let` first. The table above is from a search by text. The check itself will find what that missed.

## Done

2026-12-24: it is an error now, in `no_outer_value` in `crates/elab-v2-arena/src/nominal.rs`, with both ways out in the message. The tests are in
`crates/k1-cli/tests/matches.hthr` and `matches.rs`. In `lib/`, the check found `mono_carrier`, `mono_dictionary`, `free` and `dataMembers`, and nothing else.

The error stands only where the name would mean the outer value. With `generalizing` it means the value at this point, and also if something in scope mentions
the value, such as `h: P(t)`: each arm then knows `h` for its case, and `ih` asks for it. Both are still accepted. A `with (_)` that uses no result is too.
A name in a proof inside a function counts like any other. No function in `lib/` has one.

If the name gets the new meaning everywhere one day, nothing that is accepted now will change.

## Log

- 2026-12-24: Another one of these: `only_these` in `examples/compiler-sketch/references/programs.hthr`, a function that changes one kind of node in a program and leaves the others. The arm `_ => c` gave back the whole program at every node. It is written with one arm for each constructor now.
