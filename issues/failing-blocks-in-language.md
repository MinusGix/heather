---
title: Say in a file that something must be refused
status: open
labels: [testing, design, language, lost-in-cutover]
area: infrastructure
created: 2026-10-25
updated: 2026-12-24
milestone: [none]
---

A library wants to show that a wrong use is refused, next to the theorem that allows the right one.
The old checker read a comment:

```heather
// expect-error: only when both sides compute
theorem wrong: 1 = 2 { Refl() }
```

`heather check --expectations` and `heather test` then wanted exactly this refusal: the message contains the text,
or it is of a kind such as `(mismatch)` or `(kernel)`. A declaration that checked after all was an error. Today the comment is
ignored, the file fails, and such a test has to be a string in Rust
(`crates/k1-cli/tests/diagnostics.rs`). A user of Heather can't write one at all.

A false statement is better as a theorem, `theorem not_wrong: ¬ (1 = 2) { … }`. This is for the rest: a type
error, a missing instance, a function that doesn't end, the words of a message.

The old library had 1,428 of these comments in 375 files: 557 about tactics, 165 about ownership, 144 about native
code, 142 about the core library, and the rest in between. What today's checker refuses without a test is
listed in [[refusals-without-a-test]].

## To decide

The comment, or a block in the language as in Idris 2:

```heather
failing "only when both sides compute" {
    theorem wrong: 1 = 2 { Refl() }
}
```

Minus liked the block on 2026-10-24 and worried about noise beside theorems. A plain
`heather check` could honour a block, while the comment needs an option. A block could also name the
theorem that it guards, so that an editor can link and fold it. The comment is less to build and the old matcher can be
taken over: `git show legacy-final-2026-12:crates/cli/src/expect.rs`. The checker goes on
after an error ([[check-reports-every-error]]), so one file can hold many such tests.

## Done when

A project has a file with two expected refusals, `heather check` accepts it, and it fails when one of them
is no longer refused or is refused for another reason.

The text before the move to K1: `git show legacy-final-2026-12:issues/failing-blocks-in-language.md`.
