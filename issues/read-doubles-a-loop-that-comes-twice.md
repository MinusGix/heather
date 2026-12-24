---
title: by read makes four loops of two that are the same
status: open
labels: [native,bug]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

```heather
fn two(xs: List<u32>, m: u64, fits: m.toNat() <= len(xs)) → u32 {
    let mut s: u32 = 0;
    for i in m { s := s + xs[i]; }
    for i in m { s := s + xs[i]; }
    s
}

fn two::native → Native(two) { by read }
```

`two::native.code` has four loops, and loads 40 words for `m = 10`. The source has two loops, and loads 20. Three such loops become six.

It is only so if the loops are the same and load something. With `s := s ⊕ xs[i]` in the second loop there are two, and with `s := s + 1` in both, too.

The optimizer takes them out again: the machine code of `two` has two loops. So a program isn't slower for it. It takes the compiler longer, and the time that `time_counted` finds for the code as it is read is twice what it should be. That is how it was noticed.

## How to see it

```heather
theorem time(xs: List<u32>, h: (10: u64).toNat() <= len(xs)): Option::unwrap_or(two::native.counted(Native::operations, two::native.code)(xs, 10, h), 0) = 82 { Refl() }
```

It says `left: 164`.

I haven't looked for the cause in the reader.

## Done when

The theorem above holds.
