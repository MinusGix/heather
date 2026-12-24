---
title: register native accepts a rule that the reader can never use
status: closed
labels: [native,reader]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

`register native` accepts a rule that the reader can never use, and nobody hears of it until a program needs it.

`Arguments::each` in [arguments.hthr](../lib/native/arguments.hthr) is the rule for `args[i]`:

```heather
theorem each(from: u64, stack: Text, i: u64, n: ℕ, h: n < len(arguments(from, stack)), p: i.toNat() == n): at(arguments(from, stack), n, h) == text(from, stack, i)
```

When `at` began to take its proof in bars, `∥i < len(xs)∥`, this still checked: a bare proof can be given where one in bars is wanted. But then `h` stands *inside* of something in the statement, so matching finds no value for it. All of `lib/` checked without an error, and each program with `args` was refused:

    cannot compile main: `read`: nothing says what parameter 5 of `Arguments::each` is

That was found only by the tests that build programs (2026-12-24).

## Done when

`register native f;` refuses a rule with a parameter that neither the left side of its equation nor a later premise can say. The message names the parameter: "nothing says what `h` is. It stands in the statement only inside of `∥…∥`. Write its type as `∥n < len(…)∥`".

`nothing says what parameter … is` in `crates/elab-v2-arena/src/tactics/read/forms.rs` is where it is noticed now. The kinds of the parameters are found when the rule is registered, so it can be decided there.

## Log

- 2026-12-24: The check is there: `register native f;` refuses a rule if a parameter stands in the left side of its equation only as a proof in bars, and no later premise speaks of it. A rule that can never fit for another reason is still accepted, and noticed where it is used.
