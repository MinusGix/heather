---
title: A loop can't ask for the length of the buffer that it fills
status: closed
labels: [k1,native]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

For machine code. A loop that fills a buffer asks for its length in the test, and the source has two names for the buffer:

```heather
fn f(to: List<u8>, small: len(to) < pow(2, 64)) → List<u8> {
    let mut out = Buffer::mk(to, le_refl(len(to)));
    let mut o: u64 = 0;
    while o.toNat() < len(to) {
        out[o] := 7;
        o := o + 1;
    }
    out.items
}
```

> it needs a buffer as it was before it changed, in a loop or after a call

`to` is the list from before the loop, so the program that comes from the reader asks for the length of the old buffer in each round. That is right, and nothing of the old contents is read. A length
doesn't change, and it is in a register of its own. So the operation `size` could be allowed for a buffer that has changed, where a load can't be.

`base64_lent` in [bench](../bench/README.md) stops at this. Everything before it works since [[native-reader-sums-in-tests]].

*Another way* is that the reader asks for the length before each loop that changes a buffer. That would be one more value held in every such loop, whether it is needed or not.

**Done when** the function above compiles, and `base64_lent` runs in the race.

## Log

- 2026-12-24: Done by machine code: `size` is allowed for a buffer that has changed. The function above compiles, with 6 instructions in a round. `base64_lent` gives the same answers as gcc's. The race
  measures `base64`, which has its letters as a table, and `base64_lent` was measured by hand once: 2.4 cycles for a byte, where `base64` takes 2.1 and gcc 1.96.
