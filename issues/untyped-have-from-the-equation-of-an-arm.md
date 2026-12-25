---
title: In `match is: f(x)`, a call that takes `is` can't tell what `x` is
status: closed
labels: [elaborator,bug]
area: language
created: 2026-12-25
updated: 2026-12-25
---

In the arm of `match is: …`, a call that gets `is` can't tell its implicit arguments:

```heather
import std::word;
import std::data;

class Asks<T: Type> { size: T → ℕ, once: T → Option<ℕ> × T, less: ∀ t: T, ∀ n: ℕ, once(t).fst = Some(n) → size(once(t).snd) < size(t) }

fn once<T: Asks>(t: T) → Option<ℕ> × T { T.once(t) }

theorem once_less<T: Asks>({ t: T }, { n: ℕ }, is: once(t).fst = Some(n)): T.size(once(t).snd) < T.size(t) { T.less(t, n, is) }

theorem f<T: Asks>(t: T): 0 = 0 {
    match is: once(t).fst {
        None => Refl(),
        Some(line) => {
            have less := once_less(is);
            Refl()
        },
    }
}
```

"type mismatch", and the whole theorem is underlined. `?hole` after the `have` shows `is: once(t).fst == Some(line)` as it should be, and `less: T.size(once(?7).snd) < T.size(?7)`. The equation that waits is `once(?7).fst =?= Some(line)`: `is` was compared as if its left side had become the pattern already, as other facts in an arm do.

It checks

- without the `match`, for a parameter `is: once(t).fst = Some(line)`;
- if `once` is the class's own `T.once`;
- after `have again: once(t).fst = Some(line) := is;`, with `again`;
- if the `have` says its type.

In a function with `decreases`, the message is another one: "omega: counterexample to …", since `less` has holes. `ask_until` in [terminal.hthr](../lib/std/world/terminal.hthr) has the workaround.

## Done when

`f` checks as it is written, and `ask_until` needs no type at its `have less`.

## Log

- 2026-12-25: Closed. An arm asks first whether `C = C` is wanted where `is` stands, and a side with holes fitted that. Now only a side without holes does. `ask_until` has no type at its `have less` any more.
