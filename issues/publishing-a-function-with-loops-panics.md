---
title: The elaborator panics: "unpublished batch: InvalidBlock", for two loops and a proof by omega after them
status: closed
labels: [elaborator,crash,loops]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::word;
import std::data::list::buffer;

struct Long {
    items: List<u32>,
    full: 1000 <= len(items),
}

fn copy(to, a: List<u32>, r: 1024 <= len(to), p: 1024 <= len(a)) → Long {
    let mut out: Buffer(u32, 1024) := Buffer::mk(to, r);
    for i in (32: u64) {
        for j in (32: u64) {
            out[i * 32 + j] := a[i * 32 + j];
        }
    }
    Long { items: out.items, full: { have h: 1024 <= len(out.items) := out.room; by omega } }
}
```

    thread '<unnamed>' panicked at crates/elab-v2-arena/src/lib.rs:894:63:
    unpublished batch: InvalidBlock

`heather check` and `heather build` both end like this.

With one loop in place of two it checks, and so it does with `full: 1024 <= len(items)` and `full: out.room`, without `omega`. It also checks if the last proof is a theorem of its own:

```heather
theorem enough(b: Buffer(u32, 1024)): 1000 <= len(b.items) {
    have h: 1024 <= len(b.items) := b.room;
    by omega
}
```

The line that panics takes back a batch after `publish` failed, so there is another error behind it that nobody sees. Taking it back fails too.

It came up with `matmul_32` of `bench/programs` on `Rows<32, 32, u32>`, a matrix with its size in the type ([design](../docs/library/matrices-design.md)).

## Done when

The program checks, and an error while a batch is published is reported and not a panic.

## Log

- 2026-12-24: The program checks. Fixed in affc4d56e.
