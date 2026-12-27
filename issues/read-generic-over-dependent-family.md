---
title: by read can't specialize a generic function over a runtime-indexed type family without a wrapper
status: closed
labels: [native,read]
area: heather-in-heather
milestone: [nc-reader]
created: 2026-12-26
updated: 2026-12-26
---

`by read` and `register native` handle plain methods (`Native(Growing::take_in)`), methods with leading implicit value parameters (`Native(@Pages::mark)`), closed generic instantiations (`Native(block_take<Growing>)`, `Native(items_take<Growing>(Native::w8))`), and class operations (`Native(Growing.word)`).

What still requires thin forwarding wrappers (and `calls_* { Refl() }` equations when registered) is specializing a type-generic function over a **runtime-indexed type family** such as `Fixed(count)` or `Alone(count)`:

```heather
fn fixed_copy(count: u64, h: &mut Fixed(count), from, to, n: u64) {
    copy_words(&mut h, from, to, n);
}
```

Because `count: u64` is a runtime parameter rather than a closed constant, `copy_words<Fixed(count)>` is not a closed term: `by read` rejects non-closed `given` arguments (`crates/elab-v2-arena/src/tactics/read/native.rs`) and anonymous lambdas (`λ count => copy_words<Fixed(count)>`), and `register native` only matches a closed `given` prefix (`crates/elab-v2-arena/src/tactics/read/forms.rs`).

## Where it remains

- [lib/native/heap.hthr](../lib/native/heap.hthr): `room_give`, `fixed_copy`, `heap_push` (3 wrappers + `calls_*` rules; `room_take` is a non-trivial specialization that drops `Room::gather`).
- [lib/native/owning/fixed_code.hthr](../lib/native/owning/fixed_code.hthr): 16 `fixed_*` entry points (`fixed_block_{take,give}`, `fixed_{word,set_word}`, `fixed_{take,give,read,write}_{8,16,32}`).

## Done when

Either `by read` + `register native` can compile and link a routine parameterized by a runtime index (e.g. `count: u64`) instantiating a generic `<M>` at `Fixed(count)` without a forwarding wrapper, or we explicitly decide that thin dependent-family specialization wrappers are the intended idiom.

## Log

- 2026-12-26: Landed runtime-indexed dependent-family specialization in `by read` and `register native` (`074755980`):
  - `crates/elab-v2-arena/src/tactics/read/{native,forms,view}.rs`: strip leading `Lam` binders (`k >= 1`) in `Native(λ (x_0: T_0) … => head(given…))`, verify all `k` binders are used in `given` and closed within them, hash `(doms, given)` into unique routine names, support recursive `decreases` specializations (`unfolding`/`full_args`/`again`), fix `type_of_run` for non-global `Run::Call` heads, register `(binders, given, id)` sorted with concrete specializations first, and match `given` patterns at call sites via `fit` + `attempt` consistency checks.
  - Added integration tests in `crates/k1-cli/tests/native_read.rs` covering `Bounded(limit)` class ops, generics, multi-binder (`k = 2`), recursive `decreases`, `Fixed(count)`, dynamic/constant/expression indices, precedence, and negative controls.
  - Retired all 16 `fixed_*` forwarding wrappers in `lib/native/owning/fixed_code.hthr` and all 3 dependent-family wrappers + `calls_*` rules (`room_give`, `fixed_copy`, `heap_push`) in `lib/native/heap.hthr` (retaining `room_take`, which non-trivially drops `Room::gather`).
