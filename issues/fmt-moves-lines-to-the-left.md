---
title: The formatter moves the last line of a statement to the margin
status: closed
labels: [tooling,syntax,bug]
area: language
created: 2026-12-24
updated: 2026-12-25
---

`heather fmt` keeps the breaks that the author made ([[formatter-keeps-line-breaks]]), but it moves some of the lines. Each of these files is changed:

A statement with a `let` loses the indentation of its last line:

```heather
theorem b(x, y: ℕ, h: x <= y):
    let m = x + 1;
    m <= y + 1
{
    by omega
}
```

becomes

```heather
theorem b(x, y: ℕ, h: x <= y):
    let m = x + 1;
m <= y + 1
{
```

A line that continues an operator goes back to the level of the line above:

```heather
theorem c(x, y, z: ℕ, h: x <= y):
    x + z
        <= y + z            // written back as `    <= y + z`
{
```

After a comment before the first field, the last field goes too far to the right:

```heather
    Two {
        // The first.
        a: 1,
        b: 2,               // written back with 12 spaces
    }
```

In a list it is the other way round: after a comment before the first element, all but the first go 4 spaces too far, up to the next comment.
`lib/x86/Thread/Programs/Hello.hthr` has its comments at the ends of lines for that reason.

```heather
    [
        // One.
        f(1),
        f(2),               // written back with 12 spaces
        f(3)                // and this one
    ]
```

And `λ n (le: 0 <= n) => le` becomes `λ n(le: 0 <= n) => le`, which looks like a call. `λ (m: ℕ) => …` becomes `λ(m: ℕ) => …`.

Nearly every statement in `lib/std/cost` that begins with `let` is affected, since the cost of a run is stated as "let this be the run; then …". They are written with
braces, `theorem b(…): { let m = …; … } { … }`, which the formatter leaves alone.

[[fmt-type-starting-with-a-block]] has another case.

## Done when

The three texts and both lambdas come back unchanged.

## Where it stood

The first text, the third, the list after a comment and `λ n (le: …)` are mended in the next layout (`Rules::mends` in `crates/syntax-v2/src/next.rs`), with a test. The second is as it should be: a sign that goes on with a chain stands under its first part. `λ(m: ℕ) =>` stays as all of `lib/` writes it. It is closed when `heather fmt` follows that ([[formatter-keeps-line-breaks]]).

## Log

- 2026-12-25: Closed. `heather fmt` follows [the layout](../docs/library/layout-design.md) now (`crates/syntax-v2/src/next.rs`), with a test for this.
