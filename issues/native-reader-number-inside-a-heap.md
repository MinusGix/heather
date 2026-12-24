---
title: `by read` takes over 100 million steps for `Pages::new` with a number in it, and few if it is a function of its own
status: open
labels: [native,reader,performance]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-12-24
updated: 2026-12-24
---

For the reader. This is refused after a minute and a half:

```heather
fn fill_sum(mem: &mut List<u64>, long: len(mem) = 8192, n: u64) → u64 {
    let mut h: Pages(16) := Pages::new(mem, room16(long), region16);
    let s := fill_on(16, &mut h, n);
    mem := h.words;
    s
}

fn fill_sum::native → Native(fill_sum) { by read }
```

```text
error: the kernel ran out of steps before it could decide this declaration. It may still be correct. The tactic found a proof, but it is too long.
```

With the first line in a function of its own, `fn new16(mem, long) → Pages(16) { Pages::new(mem, room16(long), region16) }`, with its own
`by read` and `register native`, the same is read in a few seconds. `fill_on` has registered code in both.

I haven't looked for the reason. The number 16 may be it: `512 * 16` can be computed, and with a variable it can't. In
[the primes](../lib/native/examples/primes/on_heap.hthr) `new16` is a function of its own as well.

## Done when

The function above is read as it stands.
