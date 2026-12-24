---
title: omega takes 26 seconds in the third loop of a merge
status: open
labels: [k1,tactics,omega,performance]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Merging two lists into a third, with three loops in one function, takes 31 s to check. `scripts/perf why` says that one `omega` has 26 s of it.

```heather
fn merge(to, xs, ys: List<u32>, n, m: u64, p: n.toNat() <= len(xs), q: m.toNat() <= len(ys), room: n.toNat() + m.toNat() <= len(to)) → List<u32> {
    let mut out = Buffer::mk(to, room);
    let mut i = 0;
    let mut j = 0;
    while i < n && j < m {
        if xs[i] <= ys[j] { out[i + j] := xs[i]; i := i + 1; } else { out[i + j] := ys[j]; j := j + 1; }
    }
    while i < n && j <= m { out[i + j] := xs[i]; i := i + 1; }
    while j < m && i <= n { out[i + j] := ys[j]; j := j + 1; }
    out.items
}
```

The goals are `(i + j).toNat() < n.toNat() + m.toNat()`. As a theorem with its three hypotheses that takes nothing. The first loop alone takes 2.9 s, the first
two 3.7 s, and the third loop brings 27 s more, so the cost comes from what is in scope there about the earlier loops. With the last two loops in
a function of their own, the whole file takes 1.4 s ([bench/programs/merge](../bench/programs/merge/merge.hthr)).

**Done when** the function above is checked in about the time that its loops take apart.

## Log

- 2026-12-24: Kruskal's algorithm in one function, with a loop for the keys, one that fills a table which carries a proof, and one over the edges with six `omega`s about that table: 11.7 s for this function, 0.6 of them in the kernel.
  With plain lists and tests in place of the proofs ([bench/programs/kruskal](../bench/programs/kruskal/kruskal.hthr)) it is 1.9 s.
