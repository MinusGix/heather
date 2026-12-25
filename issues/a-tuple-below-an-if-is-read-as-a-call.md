---
title: A tuple on the line below an `if { }` is read as a call of it
status: open
labels: [syntax, diagnostics]
area: language
milestone: [none]
created: 2026-12-25
updated: 2026-12-25
---

```heather
import std::core;
import std::core::pair;

fn f(p: Nat, c: Bool) → Nat × Nat {
    let mut q := p;
    if c { q := 1; }
    (q, p)
}
```

```text
error: assignment requires a local var in this block
    if c { q := 1; }
           ^
```

`if c { … }` and the tuple below it are read as `(if c { … })(q, p)`, so the `if` is no statement any more. The message is about the assignment, and nothing points to the `(`. It works if the last line is `q`, or if anything stands between the two.

It should be a statement: an `if`, `match` or loop that begins a statement ends with its `}`, as in Rust. If the call has to stay possible, the message should name the `(`. `match` and `for` haven't been tried.

Found with the trial of [ownership in the source](../docs/language/ownership-in-the-source.md).
