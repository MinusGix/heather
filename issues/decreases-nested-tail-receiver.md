---
title: Measured recursion through a nested match loses the list receiver in the unfolding proof
status: open
labels: [frontend,elaboration,proofs,termination]
area: language
milestone: [nh-front]
created: 2026-12-16
updated: 2026-12-16
---

Found while implementing [the chunk parser](../lib/std/parser/chunks.hthr).
The measured definition checks. Asking for its unfolding equation exposes
a rejected companion. The following reproducer needs only the standard
list and option libraries.

```heather
import nat;
import list;
import option;

fn count<T>(p: T → List<T> → Option<List<T>>,
    progress: (b: T) → (t, r: List<T>) → p(b, t) = Some(r) → r.len() <= t.len(),
    xs: List<T>) → Nat decreases xs.len() {
    match xs {
        Nil => 0,
        Cons(b, t) => match hit: p(b, t) {
            None => 0,
            Some(r) => {
                let small = progress(b, t, r, hit);
                let n = count(p, progress, r) decreasing next;
                n + 1
            },
        },
    }
    on decreasing next := omega;
}
theorem empty<T>(p: T → List<T> → Option<List<T>>,
    progress: (b: T) → (t, r: List<T>) → p(b, t) = Some(r) → r.len() <= t.len()):
    count(p, progress, []) = 0 { rewrite count_unfold(p, progress, []); refl }
```

The error is at `count_unfold`. Heather reports that `count#ext` was
refused because `List::len` takes a receiver of type `List<T>` and the
receiver has type `T`. A plain generic traversal recursing on the tail
produces its unfolding equation. In the original chunk reader, spelling
the measure as `List::len(xs)` also fails with `T` where `List<T>` is
expected. Check the bound variables in the generated companion under the
inner match before attributing this to method lookup.

Acceptance means the example and its unfolding proof both check. The
parser currently recurses on fuel and proves that input length suffices.
A direct measured definition would remove the fuel argument and its
associated bookkeeping. See [[parser-combinator-library]].
