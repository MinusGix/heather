---
title: A theorem can't be imported if its statement has a proof that a tactic found
status: open
labels: [bug,modules,elaborator]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A theorem that checks can make its file impossible to import, when its statement has a proof that a tactic finds, such as
the bounds of `xs[i]` or a `by omega` inside a function, and the theorem's proof is a call that takes parts of the statement.

```heather
// c1.hthr
import std::word;
import std::data::list::buffer;
import std::data::list::written;
import std::data::lanes::core;
import std::data::lanes::write;

theorem s(n, m: Nat, xs: List<u8>, out: Buffer(u8, m), p: m <= len(xs)):
    Lanes::write(n, m, λ i h _ => xs[i], λ i there _ => Lanes::load(xs, i, n, by omega), out) = write_each(m, λ i h _ => xs[i], out)
{
    Lanes::write_same(n, m, λ _ => Gives::load(n, m, xs), out)
}
```

```heather
// use.hthr
import self::c1;
fn wrong → Nat { nonsense }
```

`heather check c1.hthr` passes. `heather check use.hthr` should say that it doesn't know `nonsense`, and says

    error: cannot build module: ("import changed during replay", Symbol { module: "c1", name: "s" })

**Cause.** I printed both statements in `compare` (`crates/k1-modules/src/lib.rs`), with 53552896 merged in. They have the same meaning and
differ in one place, the proof that `omega` found for `i + n <= len(xs)`. The stored one has the names put in
(`…(xs, i + n)…`, 88,413 characters printed). The one that is elaborated again has it as a function that is applied to the names
(`(λ n m i there room => …)(…)`, 79,020 characters). So the check that both are the same term is too strict here, or the statement
should be stored as it is before the proof is looked at.

**When it shows.** Only if the importer is elaborated with all imports again, so today for a file with an error, whose own message is
lost. Smaller versions without `Lanes::write_same`, or with a proof that is a hypothesis, are fine.

**What I did.** The theorems in `lib/std/data/lanes.hthr` had such statements. They name both programs now
(`Bytes::add_by(…) = Bytes::add(…)`), which also reads better, and the file can be imported.

Same message, other causes: [[instance-named-as-a-field]], [[replay-refuses-a-local-family]], [[import-fails-if-a-proof-fixes-a-universe]].

**Done when** `use.hthr` gets the message about `nonsense`, with a test.

## Log

- 2026-12-24: Tried on `claude/object-files` (22b0ec09, which has e9b9789f5: an import is elaborated once and never again). It is gone there: `heather check use.hthr` says that it doesn't know `nonsense`, and `c1.hthr` checks as before. The second elaboration, which the message compared with, doesn't exist any more. To close when that branch is in master.
