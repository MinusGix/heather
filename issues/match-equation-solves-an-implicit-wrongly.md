---
title: In an arm, the equation of a match can solve an implicit parameter wrongly
status: open
labels: [k1,elaboration]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-25
---

In `match is: reads(n) { None => … }`, `is` says `reads(n) = None`. Used as an argument whose type has to give an implicit parameter, it doesn't fit, and with a `have` of the same type it does:

```heather
import std::data::list::list;

inductive Tried(reads: Nat → Option<Nat>): Nat → Sort {
    failed(n: Nat, no: reads(n) = None): Tried(reads, n),
}

theorem right(reads: Nat → Option<Nat>, n: Nat): Option<Tried(reads, n)> {
    match is: reads(n) {
        None => {
            have no: reads(n) = None := is;
            Some(Tried::failed(n, no))
        },
        Some(_) => None,
    }
}

theorem wrong(reads: Nat → Option<Nat>, n: Nat): Option<Tried(reads, n)> {
    match is: reads(n) {
        None => Some(Tried::failed(n, is)),
        Some(_) => None,
    }
}
```

The message for `wrong` is

```text
error: type mismatch
        None => Some(Tried::failed(n, is)),
expected: Option<Tried(reads, n)>
   found: Option::<Tried(?1, n)>
```

It came up in `ask_until_says` (`lib/std/world/terminal.hthr`), where the `have` stands now.

**Perhaps:** the type of `is` is still written with the variable that stands for the matched term, so `?1(n)` meets a variable and not `reads(n)`. Or `?1` is solved by a function that ignores its argument, before `Tried(reads, n)` is looked at.

**Done when** `wrong` checks, or its message says what `?1` was compared with. Then the `have` in `ask_until_says` can go.

## Log

- 2026-12-25: A shorter case from lib/std/text/lines.hthr. In `match cut: t.cut() { Some((line, rest)) => { have shorter := Text::cut_shorter(cut); by omega } … }`, where `cut_shorter({ t, line, rest: Text }, h: t.cut() = Some((line, rest)))`, the implicit arguments stay open although the goal shows them, and the next `by omega` says `tactic needs a fully resolved goal and rules`, with any goal. With `have shorter: len(rest) < len(t) := …` it is fine.
