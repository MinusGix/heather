---
title: The small kernel evaluates a term in order to compare it with itself
status: open
labels: [kernel,performance]
area: kernel
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

This is behind most of the proofs of `lib/std` that the small kernel doesn't finish. When it runs out of steps, it is usually comparing a term with itself, spelled the same on both sides. It evaluates both, and one of
the things inside is a number in a word, a `*`, or a loop. Of 1093 such proofs whose last comparisons I printed, 664 are of this kind, and 234 of the 363 in the heap and its hash table.

The kernel already looks for equal spellings (`same_argument` in `crates/k1/src/check.rs`). But the look has three gaps:

1. It happens for the arguments of a call, and not for types or for terms that are compared as a whole.
2. It gives up at `Succ`, pairs, projections, equations and recursors. `a < b` is `Succ(a) <= b`, so it gives up at each `<`.
3. It gives up after 32 nodes.

## The change

It fills the three gaps, and adds no rule: a term is equal to itself, and the kernel uses that today. It has 20 lines more and 24 less, since the look is in one place then.

Measured on master 888c01e0d with `claude/next` of 24 December, all of `the_rest_of_std` (22,243 declarations with what they import), 5 million steps for each. "Rests on one" are those that need an unfinished one.

| Small kernel | Unfinished | Of them, heap and its hash table | Rests on one | Time |
| --- | --- | --- | --- | --- |
| today | 1109 | 377 | 720 | 298 s |
| **with this change** | **579** | **191** | **652** | **114 s** |
| with the exception of [question 101](../docs/questions.md) alone | 722 | 249 | 700 | 209 s |
| with both, and the next section | 439 | 120 | 674 | 100 s |

Three proofs finish today and don't with the change: `Nat::hash_eq`, `Utf8::decode_chars_eq` and `Utf8::decode_chars#agrees`. I haven't looked why.

**Tests with the change.** Of the tests of `heather-k1`, `heather-k1-corpus` and `heather-k1-omega`, 112 pass and one fails, `growth`, because it got better:

- No case of `growth.tsv` costs the small kernel more than before. `rw inside a sum` and `signs in a sum` take a fifth or a sixth, `ground, calls` and `statements in a loop` a quarter or a fifth.
- `omega` now takes 3.2 times the steps for twice the size, so the test asks to take [[small-kernel-repeats-shared-terms]] out of that line.
- `signs of quotients` took all of the 10 million steps at each size, so nobody saw how it grows. Now it finishes with 2.4 million, and twice the size takes 6.2 times the steps. The test allows 4.5.

All six tests of `library.rs` pass, with the limits as they are.

<details><summary>The whole change</summary>

```diff
--- a/crates/k1/src/check.rs
+++ b/crates/k1/src/check.rs
@@ -224,7 +224,7 @@ impl Checker<'_> {
     }
     fn equal_inner(&mut self, a: &Expr, b: &Expr, ty: &Expr) -> Result<bool> {
         self.f.charge(1 + a.bulk() + b.bulk())?;
-        if same_atom(a, b) {
+        if self.same(a, b)? {
             return Ok(true);
         }
         let ty = self.whnf(ty)?;
@@ -283,38 +283,33 @@ impl Checker<'_> {
         let u = self.infer(b)?;
         Ok(self.types(&t, &u)? && self.equal(a, b, &t)?)
     }
-    // Hashes only reject. Confirm small argument trees exactly before
-    // re-inferring them on dependent neutral spines. Limit speculative
-    // work even for shared DAGs and fall back to ordinary conversion.
-    fn same_argument(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
+    /// Whether both are written the same. Then they are equal, and evaluating
+    /// them would do the same work twice, if it ends at all. A no means nothing.
+    /// Hashes only reject. Shared parts are walked again each time, so there
+    /// is a limit.
+    fn same(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
+        if a.structural_hash() != b.structural_hash() { return Ok(false); }
         let mut todo = vec![(a, b)];
-        for _ in 0..32 {
-            let Some((x, y)) = todo.pop() else {
-                return Ok(true);
-            };
+        for _ in 0..4096 {
+            let Some((x, y)) = todo.pop() else { return Ok(true) };
             self.f.charge(1 + x.bulk() + y.bulk())?;
-            if same_atom(x, y) {
-                continue;
-            }
+            if same_atom(x, y) { continue; }
             match (&**x, &**y) {
-                (App(f, x), App(g, y)) | (Lam(f, x), Lam(g, y)) | (Pi(f, x), Pi(g, y)) => {
-                    todo.extend([(f, g), (x, y)])
-                }
+                (App(a, b), App(c, d)) | (Lam(a, b), Lam(c, d)) | (Pi(a, b), Pi(c, d)) | (Sigma(a, b), Sigma(c, d))
+                | (Refl(a, b), Refl(c, d)) | (ElimEmpty(a, b), ElimEmpty(c, d)) | (MkSquash(a, b), MkSquash(c, d)) => todo.extend([(a, c), (b, d)]),
+                (Succ(a), Succ(b)) | (Fst(a), Fst(b)) | (Snd(a), Snd(b)) | (Squash(a), Squash(b)) => todo.push((a, b)),
+                (Pair(a, b, c), Pair(d, e, f)) | (Id(a, b, c), Id(d, e, f)) | (J(a, b, c), J(d, e, f))
+                | (SEq(a, b, c), SEq(d, e, f)) | (ElimSquash(a, b, c), ElimSquash(d, e, f)) => todo.extend([(a, d), (b, e), (c, f)]),
+                (ElimNat(a, b, c, d), ElimNat(e, f, g, h)) => todo.extend([(a, e), (b, f), (c, g), (d, h)]),
+                (Sort(l), Sort(r)) | (Unit(l), Unit(r)) | (Triv(l), Triv(r)) | (Empty(l), Empty(r)) if l == r => {}
                 (Const(i, l), Const(j, r)) if i == j && l == r => {}
                 _ => return Ok(false),
             }
         }
         Ok(todo.is_empty())
     }
-    /// Ends of an identity type, whose type is known. Like arguments, equal
-    /// spellings need no evaluation.
-    fn end(&mut self, a: &Expr, b: &Expr, ty: &Expr) -> Result<bool> {
-        Ok(a.structural_hash() == b.structural_hash() && self.same_argument(a, b)? || self.equal(a, b, ty)?)
-    }
     fn term(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
-        if a.structural_hash() == b.structural_hash() && self.same_argument(a, b)? {
-            return Ok(true);
-        }
+        if self.same(a, b)? { return Ok(true); }
         let t = self.infer(a)?;
         self.equal(a, b, &t)
     }
@@ -330,6 +325,7 @@ impl Checker<'_> {
     fn rigid_inner(&mut self, a: &Expr, b: &Expr) -> Result<bool> {
         // Computed successors can greatly outnumber the input syntax.
         // Charge each predecessor comparison without nesting Rust calls.
+        if self.same(a, b)? { return Ok(true); }
         let (mut left, mut right) = (a.clone(), b.clone());
         let (x, y) = loop {
             self.f.charge(1 + left.bulk() + right.bulk())?;
@@ -386,7 +382,7 @@ impl Checker<'_> {
             (Fst(a), Fst(b)) | (Snd(a), Snd(b)) => self.rigid(a, b)?,
             (Squash(a), Squash(b)) => self.types(a, b)?,
             (Id(t, a, b), Id(u, c, d)) | (SEq(t, a, b), SEq(u, c, d)) => {
-                self.types(t, u)? && self.end(a, c, t)? && self.end(b, d, t)?
+                self.types(t, u)? && self.equal(a, c, t)? && self.equal(b, d, t)?
             }
             (Refl(t, a), Refl(u, b)) => self.types(t, u)? && self.equal(a, b, t)?,
             (ElimEmpty(m, _), ElimEmpty(n, _)) | (ElimSEmpty(m, _), ElimSEmpty(n, _)) => {
```

</details>

## Three examples

None of them finishes in 5 million steps today. With the change each needs less than 200 thousand.

```heather
// 1. The types are the same, and `64 * r` in them is opened, bit after bit.
theorem rows_small(count, r: u64, some: 1 <= count.toNat(), fits: (512 * count).toNat() = 512 * count.toNat(), low: r.toNat() <= count.toNat()): (64 * r).toNat() = 64 * r.toNat() { by omega }

// 2. `b >> 9 < count` on words is `Succ((b >> 9).toNat()) <= count.toNat()`. The `Succ(…)` is compared with itself.
theorem in_memory(b, count: u64, low: b >> 9 < count): b.toNat() < 512 * count.toNat() { by omega }

// 3. The same with a number.
theorem in_page(b: u64, page: Nat, low: (b >> 9).toNat() < page): b.toNat() < 512 * page { by omega }
```

A larger one is `State::take` in [state.hthr](../lib/std/memory/heap/state.hthr): a loop over 512 places is compared with itself, round after round.

## What is left then

Of the 191 in the heap and its table, some 70 go away if two calls are compared like this, before either is evaluated:

- The same function on both sides: compare the arguments first. That is the exception of question 101.
- Otherwise unfold only one side, the function that was defined later. Its definition may use the other one, and then both sides start with the same name. An example is `pattern_at(a, b, c)` against its own body.
  Today both sides are evaluated to the end.

This is about the order of work, too, and a yes still comes from the ordinary rules. My version has 50 lines more, and I'd wait with it until the first change is in.

Most of the 120 that are left even then compute with numbers in words, which is a shape of its own: [[small-kernel-doubles-its-work-with-each-bit]].

## Done when

`in_page` and `in_memory` stand in [shifts.hthr](../crates/k1-cli/tests/shifts.hthr) and finish in 200 thousand steps, and the list in [unfinished](../crates/k1-cli/tests/unfinished/README.md) is written again, which takes out what finishes then.

The kernels belong to the kernel review ([parallel-work.md](../docs/infrastructure/parallel-work.md)), so the change isn't in any branch. Related: [[small-kernel-compares-equal-spellings-by-unfolding]] has two of the three
gaps, [[small-kernel-opens-structures-first]] is the same for structures.

## Log

- 2026-12-24: First written about `Succ` alone. One line for it takes the unfinished ones in `std/memory` and what it imports from 471 to 372. Looking at types too: 356. All kinds of terms: 342. 4096 nodes in place of 32: 208.
