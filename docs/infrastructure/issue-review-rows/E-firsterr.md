`heather check` stops at the first bad declaration. This file has three mistakes, and one
is shown:

```heather
import std::core; import std::num;
theorem a(n: Nat): n = n { ?one }
theorem b(n: Nat): n = n { ?two }
fn c(n: Nat) → Nat { nope }
```

```
error: unsolved hole `?one`
```

The old checker went on with the next declaration and reported all three. That matters most
when a definition changes: one wants to see which of twenty proofs broke, and
gets them one run at a time. It also matters with several open goals in a file.

What the old one did, and worked:

- A declaration that fails is taken by its statement, if that checks. Later ones can use
  it, and nothing is reported twice.
- If the statement fails too, a use of the name says nothing more. It isn't a new mistake.
- The command still fails at the end, and prints how many errors there were.
- A file whose import has errors isn't checked, and says which import.

`a: P { … }` holds nothing that a later proof can compute with, so theorems are the easy case. For a `fn`, a
proof that unfolds it can't be checked, and should be left out rather than fail.

The parser already goes on after an error (`parse_file` in `crates/syntax-v2`).

## Done when

The file above gives three errors in one run, and a declaration that only fails because an
earlier one did is not reported.
