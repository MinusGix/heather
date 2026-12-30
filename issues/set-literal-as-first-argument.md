---
title: A set literal as the first argument crashes the checker
status: closed
labels: [frontend,notation,collections]
area: language
created: 2026-12-24
updated: 2026-12-30
---

`[x]` is a set where a set is expected ([[finite-set-notation]]). As the first argument of a call, before anything says what is in the set, it crashes the checker:

```heather
import std::finite;

theorem t(x: ℕ, s: FinSet<ℕ>): [x] ⊆ [x] ∪ s { FinSet::le_union_left([x], s) }
```

```
thread '<unnamed>' panicked at crates/elab-v2-arena/src/solve.rs:1074:48:
index out of bounds: the len is 2571 but the index is 2673
error: cannot build module: ("…", "worker panic")
```

`FinSet::le_union_left(s, [x])` works. So do `FinSet::of([x])` and `([x]: FinSet<ℕ>)` as the first argument. The fields of a structure are the same: in `Code { graph: …, reads: λ a => match a { 1 => [i, n], … } }`
the literals crash, and with `Code<ℕ, ℕ> { … }` they don't.

It came with the merge of the signs into `claude/next` (8eb67b815). `claude/set-signs` alone (440496b74) takes such a call. Two things meet:

1. **The crash.** `FromList<FinSet<?>, ?>` needs `Compare<?>`, and since 276bd1f77 it is an error if two instances fit. `Search::oldest` notes the conflict and returns an ordinary error. So the search undoes the
   candidate and goes on, and with it go the holes that the noted class names. `instance_from` then prints that class.
2. **The refusal behind it.** Without the crash the example is refused: "two instances fit here, because nothing says yet which type is meant". The next argument says it. A number waits for that (`Elab::is_open_number`), and a
   literal should too.

## A repair that was tried

In a checkout of its own, on f8ee9c53b. The example and the one with `Code` check, and so does all of `lib/std` with `[x]` in every place below. The tests `sets`, `claims`, `ranges` and `turned` pass. The full suite hasn't run with it.

```diff
diff --git a/crates/elab-v2-arena/src/instance.rs b/crates/elab-v2-arena/src/instance.rs
index 4dfe17376..b9a27c415 100644
--- a/crates/elab-v2-arena/src/instance.rs
+++ b/crates/elab-v2-arena/src/instance.rs
@@ -850,7 +850,8 @@ impl<'a> Search<'a> {
         let mut best = (module.age_of(&self.used.borrow()[used..]), i);
         let conflict = |other: usize, terms| {
             self.conflict.set(Some(Conflict { class: ty, ids: [candidates[i].0, candidates[other].0], terms }));
-            Box::<Error>::from(TWO)
+            // Going on would undo the holes that the class names.
+            two_meanings(TWO.into())
         };
         let left = if open.is_some() { a.unsolved(ty)? } else { 0 };
         let others: Vec<_> = match open {
diff --git a/crates/elab-v2-arena/src/lib.rs b/crates/elab-v2-arena/src/lib.rs
index 177bd2be9..c8c3a5233 100644
--- a/crates/elab-v2-arena/src/lib.rs
+++ b/crates/elab-v2-arena/src/lib.rs
@@ -1277,7 +1277,7 @@ impl<'a> Elab<'a, '_> {
             X::Call(h, args) if args.is_empty() && self.unbound(*h, "Refl") => self.a.fresh(self.ctx, t)?,
             // Not one that a later argument's type mentions: that would be solved
             // for it. The type of the whole call is compared with the goal.
-            _ if self.is_open_number(i, t, d)? && !self.a.arguments_need(rest.rest, d)? => self.a.fresh(self.ctx, t)?,
+            _ if (self.is_open_number(i, t, d)? || self.is_open_literal(i, t, d)?) && !self.a.arguments_need(rest.rest, d)? => self.a.fresh(self.ctx, t)?,
             // `Some(0)` still has a number that waits for its type.
             _ => match self.while_waiting(true, |el| el.first_tried(|el| { el.leaves = true; el.check(i, t, d) }))? {
                 Ok(x) => return Ok(x),
diff --git a/crates/elab-v2-arena/src/sets.rs b/crates/elab-v2-arena/src/sets.rs
index e6200e1b9..a95fa46eb 100644
--- a/crates/elab-v2-arena/src/sets.rs
+++ b/crates/elab-v2-arena/src/sets.rs
@@ -42,6 +42,15 @@ impl Elab<'_, '_> {
         }
     }
 
+    /// Whether this is such a literal of a type like `FinSet<?>`. Another argument
+    /// may say what is in the set.
+    pub(super) fn is_open_literal(&mut self, i: Index, t: E, d: usize) -> Result<bool> {
+        if !self.only_listed(i) || self.module.library(LIST, "Operator::FromList").is_none() { return Ok(false) }
+        let list = self.module.library(LIST, "List");
+        let t = self.a.expose(self.module, t, &|id| Some(id) == list, d)?;
+        Ok(matches!(self.a.head_of(t), Global(id, _) if Some(id) != list) && self.a.unsolved(t)? != 0)
+    }
+
     /// Such a literal where something other than a list is expected.
     pub(super) fn made_from_list(&mut self, i: Index, t: E, d: usize) -> Result<Option<E>> {
         if !self.only_listed(i) { return Ok(None) }
```

The crash isn't only about sets. In a proof, `rw(Condition::taken(on))` with `on: next < n && next != at` on words ended the same way, at `solve.rs:667`. With the repair it says "two instances of `Decide::<¬(…)>` fit here,
`Decide::imp_dec` and `Decide::not_dec`, and they aren't equal by computing". That one isn't reduced to a small example. Whether `¬P` should have two instances is a question of its own.

## What it costs

`lib/std/finite` and `lib/std/graph` write `FinSet::of([x])` in 21 places where `[x]` would do, most often in `FinSet::has_union(FinSet::of([x]), s, a)`, and `Code<ℕ, ℕ> { … }` in an example. Each of these files has a comment that names this issue.

## Done when

The example and the one with `Code` are tests, and these places say `[x]`.

## What was done

- `Elab::is_open_literal` in `crates/elab-v2-arena/src/lib.rs` now exposes non-`List` literal target types (such as `FinSet<?A>`) and postpones list literals whose target type still has unsolved holes until later arguments or the enclosing goal solve them.
- `Elab::instance_from` in `crates/elab-v2-arena/src/instance.rs` marks open-type ambiguity (`terms.is_none()`) as non-resource while `self.waiting` is true so speculative argument/field elaboration can defer nested literals (such as `Code { ... }`).
- Simplified all 7 `lib/std/{finite,graph}` workaround files (`counting`, `product`, `set`, `sum`, `examples`, `reach`, `shortest`) back to `[...]` and `Code { ... }`, and added regression tests in `crates/k1-cli/tests/sets.hthr`.

