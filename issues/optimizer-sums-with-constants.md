---
title: Four constants added to a word are too much for the optimizer
status: open
labels: [native,optimizer,performance]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

```heather
fn four(x: u64) → u64 { x + 1 + 2 + 3 + 4 }
```

`heather build --export four` says that the kernel needs more than 100 million steps to run the compiler, and "Split the function into shorter ones". It is as short as that.

## The cause

Every way to compute a value is kept, and the rules look at all of them (`Graph::forms` in [matching.hthr](../lib/native/optimize/matching.hthr)). So they do for a constant. The 10 above is also `4 + 6`, `7 + 3`, `9 + 1`, and so on, and for a rule that asks for a sum plus a constant, each of these is a sum. Each match makes more sums of constants, which are forms of constants again.

It gets worse when a value is found to be a constant late. After `if p < 32`, the word `p >> 6` is 0, and `392 + 18 * (1 + (p >> 6 >> 6))` is 410. The same function with `410` written out took 31 million steps, and with the sum over 178.

## The change

Of a constant, the rules only see the constant. This is all of it, with its proof. It isn't on my branch, since the optimizer isn't my part.

```diff
--- a/lib/native/optimize/matching.hthr
+++ b/lib/native/optimize/matching.hthr
@@ -235,10 +235,18 @@ namespace Native {
         }
 
         namespace Graph {
+            // The ways to compute a class that rules look at. Of a constant that is the constant.
+            fn seen_forms(f: Option<Node>, fs: List<Node>) → List<Node> {
+                match f {
+                    None => fs,
+                    Some(f) => one_of(is_constant(f.op), [f], fs)
+                }
+            }
+
             fn forms(p: Property, c: Option<Class(p)>) → List<Node> {
                 match c {
                     None => Nil,
-                    Some(c) => c.forms
+                    Some(c) => seen_forms(c.cheap, c.forms)
                 }
             }
 
@@ -283,12 +291,19 @@ namespace Native {
             }
         }
 
+        theorem seen_forms_are(g: Table<Value>, f: Option<Node>, fs: List<Node>, w: Value): MaybeIs(g, f, w) → NodesAre(g, fs, w) → NodesAre(g, Graph::seen_forms(f, fs), w) {
+            match f {
+                None => |_, i| i,
+                Some(f) => |c, i| one_of_is(|fs: List<Node>| NodesAre(g, fs, w), is_constant(f.op), [f], fs, (c, ()), i)
+            }
+        }
+
         theorem forms_are(p: Property, g, vals: Table<Value>, G: Graph(p), h: Holds(p, g, vals, G), n: Nat, w: Value, x: Table::get(g, n) == Some(w), o: Option<Class(p)>): Table::get(G.classes, n) == o → NodesAre(g, Graph::forms(p, o), w) {
             match o {
                 None => |_| (),
                 Some(c) => |q| {
                     let i = h.each(n, c, q);
-                    carry(NodesAre(g, c.forms), _, w, Option::some_inj(_, _, chain(flip(i.here), x)), i.forms)
+                    carry(NodesAre(g, Graph::seen_forms(c.cheap, c.forms)), _, w, Option::some_inj(_, _, chain(flip(i.here), x)), seen_forms_are(g, c.cheap, c.forms, _, i.cheap, i.forms))
                 }
             }
         }
```

Steps of the kernel for one function, in millions, with `claude/next` at 29042e699. "Over" means that the kernel stopped there with `Overflow`.

| | Now | With the change | And without `add_later` |
| --- | --- | --- | --- |
| `x + 1 + 2 + 3` | 8.7 | 2.4 | |
| `x + 1 + 2 + 3 + 4` | over 183 | 11 | 1.3 |
| `x + 1 + 2 + … + 10` | over 183 | over 173 | 8.5 |
| `392 + 18 * (1 + (p >> 6)) + (x + 1)` after `p < 32` | over 184 | 2.0 | |
| `5 + (4 + (3 + (2 + (1 + (p >> 6)))))` after `p < 100000` | over 187 | 114 | 2.8 |
| `take` of the heap | over 180 | 99.3 | 97 |
| `give` of the heap | over 180 | 56 | 55 |
| all of `Pages::new` | over 180 | 42 | 41 |

The three of the heap compile and run from C, and most of their parts have as many instructions as before (two have two fewer). All of `lib` checks with the change (43,415 declarations). Of the tests I ran `race`, `native_read`, `objects`, `division`, `calls`, `words`, `matrices` and `ground`. One of them fails, `what_has_no_code_is_refused_with_the_expression_at_fault`, and it fails in the same way without the change. I haven't run the full suite with it.

## What is left for `add_later`

`(x + c) + y == (x + y) + c`, where `c` is a constant. If `y` is a constant too, they trade places, so every order of the constants is written down. `add_add` puts them together anyway, so the rule has nothing to do there. A rule can say that something is a constant, but not that it isn't.

My first version of this issue also blamed `mul_add`. With the change above it can stay.

## Done when

`x + 1 + 2 + … + 10` compiles, `take` stays well below the limit, and the two sums with `p` above are among the tests.
