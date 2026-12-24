---
title: The reader takes a Buffer of u32 and one of BitVec(32) for two types
status: open
labels: [native,diagnostics]
area: heather-in-heather
milestone: [nc-reader]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::word;
import native::native;
import native::forms;
import std::data::list::buffer;

fn fill(to: List<u32>, n: u64, fits: n.toNat() <= len(to)) → List<u32> {
    let mut q := Buffer::mk(to, fits);
    for i in n { q := Buffer::set(n.toNat(), q, i.toNat(), i.resize(32), by omega); }
    q.items
}

fn fill::native → Native(fill) { by read }
```

    error: `read` can't make code for `v5.snd.items`: this is not there at run time (in `Buffer::set`, …)

It is there, of course. The implicit type of `Buffer::set` comes from `i.resize(32)` here, so it is `BitVec(32)`, and the buffer is a `Buffer(u32, …)`. Each of these three is accepted, and all mean the same:

- `Buffer::set<u32>(…)`
- `let v: u32 := i.resize(32);` and then `v` in the call
- `q[i] := i.resize(32);`

So the reader compares the two types as they are written, somewhere on the way from `Buffer::set<BitVec(32)>(…, q, …)` to `q.items`. With `put_at` on the list itself it works.

Seen in a table that carries a proof, where `q[i] := …` can't be used: `Parents::mk(Buffer::set(…), proof)`.

## Done when

`fill` is read as written. If the types really have to be the same, the message should name the two.
