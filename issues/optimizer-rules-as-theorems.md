---
title: Use theorems marked as rules in the compiler, also from a user's file
status: open
labels: [native, optimizer, readability, metaprogramming, lost-in-cutover]
area: heather-in-heather
created: 2026-11-16
updated: 2026-12-24
milestone: [nc-optimizer]
---

Someone who knows a good way to compute something writes it as a theorem in their own file, and the compiler uses it:

```
rule theorem clear_bits(x, y: BitVec(64)): x - (x & y) == x & (x ⊕ y) { by bv_decide }

fn low(x, m: u64) → u64 { x - (x & m) }
fn low_native → Native(low) { by read }
```

Today the file checks, and the word `rule` does nothing: `low` is compiled as it is written, without a message. (So is `csimp theorem`.) The
previous compiler had 45 such rules, and a program could add its own: `git show legacy-final-2026-12:examples/x86-native/own_rule.hthr`.

## What should happen

- The rule is turned into operations once, where it is declared. One that the compiler can't use is refused
  there, with the reason.
- Importing a file brings its rules. The order of imports doesn't change the code.
- A condition such as `h: k < 64` is asked of what the compiler knows at that place ([[facts-on-demand]]).
- A rule may say how one operation is computed by another, also in several steps, and may be about a whole function: "use `fast` for `clear`,
  here is the proof that they are equal". `csimp theorem` was that.
- A rule about loops works the same way (a new loop, and a relation between the two states).
- **A report** says for one function which rules were used, and which would have matched except for a missing fact.

Minus agreed on the form, the report and the direction on 2026-11-16.
`docs/native/compiler-design.md` §9 has the design today. Its open question 2 belongs here: how does a rule whose
result is several operations enter the walk?

Until then the word should be refused, as [[partial-fn-means-fn]] asks.

## Done when

The example compiles to code without a subtraction, the same rule with a wrong right side is refused as a theorem, and the
report names `clear_bits`.

A rule that would lead back to itself is refused, alone or through others. The old tests for that and for wrong shapes:
`git show legacy-final-2026-12:crates/elab/tests/csimp.rs`.

## Worth reusing

`docs/native/optimizer-rules-design.md`, and the rules themselves in
`git show legacy-final-2026-12:lib/native/function_ir/function_ir_rules.hthr`.

The text before the move to K1: `git show legacy-final-2026-12:issues/optimizer-rules-as-theorems.md`.
