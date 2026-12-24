---
title: The fast kernel takes over a declaration that it checked in another arena
status: open
labels: [kernel, modules, performance]
area: kernel
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Each module has an arena of its own, and every import is checked again in it. In a check of
all of x86 from an empty cache that is 376,649 terms and 104,855 blocks of data types, though
only 9,009 terms are different. It takes 8.4 of about 72 s of CPU time.

**The request:** let an arena hand out a token for a declaration that it accepted, and let another
arena in the same process take that declaration over without checking it again. Nothing new
is trusted: a declaration is still checked in every process that uses it, but once.
This is for whoever works on `crates/k1-arena`, so please say if it fits, or what would fit better.

## What it could look like

```rust
/// A declaration that an arena of this process accepted. Only the kernel makes one.
#[derive(Clone)]
pub struct Accepted(Arc<Fact>);

impl Arena {
    /// Decode, check and publish, as `decode_local` and `add_checked` do today.
    pub fn accept(&mut self, bytes: &[u8], slot: &mut dyn FnMut(u32) -> Result<u32>, fuel: u64) -> Result<(u16, Decl, Accepted)>;
    /// Publish the same declaration here. Fails if a constant in it isn't the one it was checked with.
    pub fn take_over(&mut self, fact: &Accepted, slot: &mut dyn FnMut(u32) -> Result<u32>) -> Result<(u16, Decl)>;
    /// Say that what is published at `id` is this declaration. Fails unless both are the same term.
    pub fn identify(&mut self, id: u32, fact: &Accepted) -> Result<()>;
}
```

A fact holds the bytes, and for each constant in them the fact of that constant. Each published
entry remembers its fact, if it has one. A block of data types has one fact for all its constants,
and each entry its place in the block.

`take_over` compares pointers: does the slot for each constant hold the fact that was there when
the declaration was checked? If one doesn't, the caller uses `accept`. So there are no hashes to
trust, no table for all threads and no lock in the kernel. The loader keeps the facts beside the
bytes of a module, in a `OnceLock` each, so two threads don't check the same one at the same time.

## Why this is sound

Whether the kernel accepts a declaration depends on its bytes and on the entries of the constants in
it, and through those on theirs. If the facts are the same, all of these are the same up to
their slot numbers. Three things need care:

- **Two constants must not be mixed up.** If the bytes name two constants with the same fact, they
  can be one slot in one arena and two in another. Two copies of a data type are different
  types. So the fact also records which constants in the bytes shared a slot, and
  `take_over` compares that.
- **An axiom isn't its definition.** A theorem comes in without its proof, and in a module that runs
  tactics written in Heather with it. Those are different bytes, so different facts.
- **Slots only go backwards.** `take_over` has to refuse a constant at its own slot or a later one,
  as `add` does.

## Why `identify` is needed

Two kinds of imports don't come from bytes. A declaration with default arguments is elaborated again
from its source, and the lemmas of `omega` (`#omega/0` and so on) are generated in each module. Without
a fact, nothing that mentions them can be shared either. That is half of all terms in x86 (180,663),
and those are the expensive ones: with the first version of my trial, which had no `identify`,
the time in the one round I ran didn't change.

## What it gains

A throwaway build kept one table for the process, from the bytes and the facts of the constants to a
number for the fact. All of std, x86 and native was checked from an empty cache. The times are inside
the kernel, in CPU seconds, as medians of six runs. This machine has no instruction counter and was busy.

| x86 | Checked in each module | Shared | Taken over without a look |
|---|---:|---:|---:|
| Checking terms | 6.97 | 0.20 | 0 |
| Finding the fact | 0.13 | 0.40 | 0.01 |
| Publishing a known term, with `recognize` | in the first row | 0.60 | 0.59 |
| Data types | 2.36 | 1.57 | 1.51 |
| **Together** | **9.5** | **2.8** | **2.1** |

So checking once costs 0.7 s more than trusting the cache, about 1% of the whole check. With
pointers instead of a table and whole byte strings it should be less. std: 0.83 -> 0.38. native: 4.0 -> 1.0.
In quieter rounds the total for x86 fell from 70.6 to 66.1 s and for native from 31.4 to 29.5 s. std didn't
change beyond the noise. The cache was the same, byte for byte.

What is left for data types is building the types of constructors and recursors, not checking them. They
could be built when somebody asks for them.

## Log

- 2026-12-24: each declaration now has a hash of all that the kernel goes by, with those of its constants in it
  (`crates/k1-modules/src/content.rs`), and every module's kernel is compared with it at the end. So a mistake in how
  something is taken over would be noticed there. It doesn't replace the facts: it is outside the kernel, and
  it comes after the module is checked.

## What it assumes from elsewhere

- **[[declarations-restart-for-imports]]** owns why the set of loaded imports can differ between two runs.
  Assumed here: only that a missing fact costs a check and never changes a result.
