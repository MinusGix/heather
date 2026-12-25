---
title: by omega in a case that cannot happen, whatever the goal is
status: open
labels: [tactics,omega,ergonomics]
area: language
created: 2026-12-24
updated: 2026-12-25
---

In a case that can't happen, the facts in scope contradict each other, and then every goal holds. `omega` only looks at goals about numbers. For any other goal it
says "unsupported goal or hypothesis (expected linear Nat arithmetic)". So `lib/std` has two ways around it, 68 times:

```heather
theorem Vector::ext(…): x ≈ y {
    λ i j row column => match j {
        0 => same(i, row),
        k + 1 => false_elim(by omega),          // 29 times in 19 files
    }
}
Cons(_, _) => match (by omega: Empty) {},       // 39 times in 19 files
```

`k + 1 => by omega` should be enough. If the goal isn't arithmetic, `omega` proves `Empty` from the hypotheses. If that fails, the message is about the goal as it is written, and shows
values for which the hypotheses hold. `linarith` does this already for goals with `<` and `<=`.

## Done when

`Vector::ext` in `lib/std/linear/matrix.hthr` ends with `k + 1 => by omega`, and neither spelling is left in `lib/std`.

## Log

- 2026-12-24: Minus, on `have absurd: Empty := by omega; match absurd {}` in `solve.hthr`: omega should see by itself that the case is impossible. `False` already is a name for `Empty`, and until this is built `false_elim(by omega)` is the shortest form.
- 2026-12-25: Built. `by omega` proves any goal if what is known about numbers contradicts itself, and otherwise the message says for which numbers it doesn't. Both spellings are gone from `lib/std/text` and `lib/std/world`. For the other folders it is one line, and then `heather fmt --write` on the changed files:

    ```bash
    grep -rlE "false_elim\(by omega\)|match \(by omega: Empty\) \{\}" lib | xargs sed -i 's/false_elim(by omega)/by omega/g; s/match (by omega: Empty) {}/by omega/g'
    ```

    I tried it on all of `lib`: 288 places in 131 files, and two don't take it. `lib/native/examples/own_vector.hthr:22` runs out of steps, and an arm of a `match` whose type nothing says, as in `lib/std/text/word_lines.hthr`, needs `false_elim`.
