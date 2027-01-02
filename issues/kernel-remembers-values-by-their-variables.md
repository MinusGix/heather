---
title: The kernel computes a call again for each variable around it, also if the call doesn't mention it
status: open
labels: [k1,performance,kernel,sharing]
area: kernel
created: 2026-12-24
updated: 2027-01-01
---

```heather
let rows := table(4, λ i => table(4, m(i)));
λ i j => entry(rows, i, j)
```

The value of `rows` is written out where it is used, so the kernel sees `table(4, …)` under `λ i j`. It remembers what a call is together with *all* values of the variables around it. So it computes the rows again for every `i` and `j`. In a recursion that multiplies: 48 rounds took more than 20 million steps.

Since 2026-12-24 the elaborator helps, with a pass that gives such a `let` a variable of its own (`bind_lets` in [block.rs](../crates/elab-v2-arena/src/block.rs), 200 lines). It has to guess what runs often, and where the type needs the value it goes back.

## The repair at the root

The same as for [types](block-values-under-binders.md): remember the call by the variables that it mentions. `table(4, …)` mentions neither `i` nor `j`, so it is computed once.

This is easier to see than for types. A call only looks at the entries of its own variables, so its value is the same wherever those are the same. The key goes by the innermost one that it mentions, and the entries outside of that one are then the same too.

It is [question 104](../docs/questions.md), since it changes the trusted kernel. Tried, and on no branch:

```diff
@@ -308,6 +308,15 @@ impl Values {
         if first == N(0) { self.envs[up.0 as usize].first = n; } else { self.extended.insert((up, t), n); }
         Ok(n)
     }
+    /// The environment without its last `i` entries.
+    fn outside(&self, mut n: N, i: u32) -> Result<N> {
+        for i in 0..i {
+            let e = self.envs[n.0 as usize];
+            if e.t == NONE { return Err(Error::Unbound(i)); }
+            n = e.up;
+        }
+        Ok(n)
+    }
     fn lookup(&self, mut n: N, mut i: u32) -> Result<T> {
         loop {
             let e = self.envs[n.0 as usize];
@@ -426,9 +435,11 @@ impl Checker<'_> {
         }
         if n.tag != App { return self.vm.thunk(Src::Term(e, env), None); }
         // A call written twice in one body is worked out once.
-        if let Some(&t) = self.vm.open.get(&(e, env)) { return Ok(t); }
+        let i = self.innermost(e)?;
+        let at = self.vm.outside(env, i)?;
+        if let Some(&t) = self.vm.open.get(&(e, at)) { return Ok(t); }
         let t = self.vm.thunk(Src::Term(e, env), None)?;
-        self.vm.open.insert((e, env), t);
+        self.vm.open.insert((e, at), t);
         Ok(t)
     }
     /// The body of a binder with its variable standing for `x`.
```

| Kernel steps from an empty cache | today | with it | |
| --- | ---: | ---: | ---: |
| `std` | 430.9 M | 394.2 M | −8.5 % |
| `native` | 730.6 M | 695.3 M | −4.8 % |
| `x86` | 1264.4 M | 1128.7 M | −10.7 % |
| [48 rounds with a matrix](../crates/k1-cli/tests/lets.hthr), with the pass | 213 k | 173 k | |
| the same without the pass | more than 20 M | 173 k | |

No proof of the library fails with it. The largest loss is `MulRow::works`, from 7.3 to 7.7 M.

**In time, nothing of this can be seen.** In turns with today's kernel, and from an empty cache, `std` takes 101.8 s of CPU instead of 104.8 (4 runs each), and `native` 189.4 instead of 182.1 (3 runs each). Single runs differ by 5 to 10 %. So the reason for it isn't speed. It is that the pass can go, and that no `let` can multiply the work anymore, whatever stands around it.

## 🔴 ALSO FAILING ON MASTER

On 2027-01-01, `scripts/test --release -p heather-k1-cli --test diagnostics a_let_is_computed_once` failed in a clean checkout of `master` at `1ab363b1e600` (1 failure in 1 test). The kernel exhausted its step budget on `fibonacci` at [lets.hthr line 34](../crates/k1-cli/tests/lets.hthr#L34). The same proof fails before and after the first Wave A1 changes. Check where sharing is lost on the current evaluator before applying the earlier measurements above.

## Wave A4, 2027-01-01

The bytecode compiler flattened `kept` into a function of three arguments. When `power` supplied only the first, the VM made a closure without a place to keep `rows`. Even inside a returned lambda the invariant search could select the prefix `get(rows)` of a call to `get(rows, i)`. The emitted call takes both arguments together and never reads the prefix.

Compiling the remaining lambda in the environment of the supplied arguments and looking inside flattened calls brings `fibonacci` to 68,365 kernel steps. The focused CLI test now passes. The [VM parity tests](../crates/k1-arena/tests/vm.rs) cover both paths, a changed input and a skipped argument. This repairs the VM regression. The separate question of the elaborator pass and the full comparison below remains open.

## Done when

- The kernel does this, and the pass in the elaborator is gone, with `lets.hthr` checked as it stands.
- A test computes every remembered call again and compares, as the one for types does (question 100, in the works as `claude/fast-kernel-types`).
- `scripts/perf ab master` says that it is no slower. Steps don't count the way out to the innermost variable.
