---
title: Writing declarations takes exponential time if two modules have the same large term
status: open
labels: [kernel,perf]
area: kernel
created: 2026-12-24
updated: 2026-12-24
---

`wire::encode` finds a term that it has written before in a map from `Expr` to its number. `Expr` compares two terms by their hash, and then part by part
(`crates/k1/src/expr.rs`, `PartialEq for Expr`). Two equal terms from different modules share nothing with each other, so the comparison visits them as trees. If each has a lot of sharing inside, as the
code from `by read` has, that doesn't end.

**To see it.** `lib/native/examples/loops.hthr` has a loop with `xs[i] * BitVec::udiv(a, b)`. This file has the same one:

```heather
import std::word;
import native::native;
import native::forms;
import native::examples::loops;

fn scaled(xs: List<u64>, n, a, b: u64, fits: n.toNat() <= len(xs)) → u64 {
    let mut s: u64 = 0;
    for i in n { s := s + xs[i] * BitVec::udiv(a, b); }
    s
}
fn scaled_native → native::native::Native(scaled) { by read }

namespace Native { fn three → Nat { 1 * 3 } }
```

`heather check` takes less than a second. `target/release/examples/print … Native::three` had not ended after 60 s of CPU time, and was still in `Expr::eq` below `wire::encode`. Without the import of `loops` it
takes seconds. `heather build` isn't affected, since it doesn't write the linked declarations. Everything else that calls `encode` on them is: the independent replay (`crates/k1-cli/src/check.rs`) and `k1-arena`'s tools.

**What to do.** Number the terms from the bottom up: the key of a node is its tag with the numbers of its parts, and a second map from the address to the number saves visiting a shared part twice. Then no two
terms are ever compared as trees, and the bytes stay the same.

**Since the optimizer's branch, the library has such terms itself:** `scaled` and `scaled_hashes` in `lib/native/examples/loops.hthr`. So `heather check --out` on `lib/native/entry.hthr` doesn't end there. No test does that.

**Tried:** this patch. Loading the file above into `print` then takes about 10 s, and the values are the same. It wasn't run against the test suite, and isn't committed, since it is outside the optimizer's task.

```diff
diff --git a/crates/k1/src/wire.rs b/crates/k1/src/wire.rs
index 8dfaa50be..88cd83717 100644
--- a/crates/k1/src/wire.rs
+++ b/crates/k1/src/wire.rs
@@ -8,7 +8,10 @@ use crate::nesting;
 struct Writer {
     data: Vec<u8>,
     nodes: Vec<u8>,
-    ids: HashMap<Expr, (u32, usize)>,
+    /// Terms by address, and by what was written for them. Two equal terms from different places are
+    /// found by the second, without a comparison of all their parts.
+    seen: HashMap<*const Node, (u32, usize)>,
+    ids: HashMap<Vec<u8>, u32>,
     depth: usize,
     nesting: usize,
 }
@@ -121,7 +124,7 @@ impl Codec for L {
 
 impl Codec for Expr {
     fn write(&self, w: &mut Writer) -> Result<()> {
-        let (id, depth) = if let Some(&pair) = w.ids.get(self) {
+        let (id, depth) = if let Some(&pair) = w.seen.get(&(&**self as *const Node)) {
             pair
         } else {
             let outer = std::mem::take(&mut w.data);
@@ -136,10 +139,17 @@ impl Codec for Expr {
             if depth > nesting::limit() {
                 return Err(Error::Wire);
             }
-            w.nodes.append(&mut w.data);
-            w.data = outer;
-            let id = w.ids.len().try_into().map_err(|_| Error::Wire)?;
-            w.ids.insert(self.clone(), (id, depth));
+            let node = std::mem::replace(&mut w.data, outer);
+            let next = w.ids.len().try_into().map_err(|_| Error::Wire)?;
+            let id = match w.ids.get(&node) {
+                Some(&id) => id,
+                None => {
+                    w.nodes.extend(&node);
+                    w.ids.insert(node, next);
+                    next
+                }
+            };
+            w.seen.insert(&**self, (id, depth));
             (id, depth)
         };
         w.depth = w.depth.max(depth + 1);
@@ -310,6 +320,7 @@ pub fn encode(decls: &[Decl]) -> Result<Vec<u8>> {
     let mut w = Writer {
         data: vec![],
         nodes: vec![],
+        seen: HashMap::default(),
         ids: HashMap::default(),
         nesting: 0,
         depth: 0,
```
