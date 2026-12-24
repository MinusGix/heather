---
title: A loop can't be left with return if an output beside it isn't used in it
status: open
labels: [native,reader]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

A loop can be left with `return` or `?` if it writes to the output, or if there is no output. With an output beside it that the loop doesn't use, it is refused:

```heather
fn main(out: &mut Output) → u8 {
    let mut n: u8 := 0;
    for a in 5 {
        n := n + 1;
        if n = 3 { return 1; }        // nothing here uses `out`
    }
    0
}
```

    cannot compile main: `read` can't make code for `v6`: there is no code that decides which constructor this is (in `Pass::of`, …)

**Why.** The loop gives a choice: it went on, with its state, or it was left, with the result of the function. The result of `main` has `out` in it, and the state doesn't, since the loop doesn't change it. The reader keeps a choice as a tag and the fields of all its cases, and a case without the output would need one all the same (`how_kept` in `crates/elab-v2-arena/src/tactics/read/choice.rs`). If all cases have it, that works.

**What to do instead today:** put the loop into a function of its own, which takes only what it needs and returns a `u8` or a `Bool`.

**Two ways:**

- The elaborator puts everything that the result has into the state, too, if the loop can `return`. Then both cases have it. But the statements about such a loop get a variable that never changes.
- The reader takes the output from its scope, where it stands anyway: there is only one, and it takes no register. Then `slot` needs a term for the case without it, which can be the output before the loop.

## Done when

The program above compiles, or the message says what to do instead.
