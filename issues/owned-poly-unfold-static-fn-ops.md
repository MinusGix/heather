---
title: "owned: unfold plain non-recursive `fn` value arguments during polymorphic monomorphization"
status: closed
labels: [ownership,native,ergonomics,perf]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-14
updated: 2026-12-14
---

When instantiating a polymorphic `owned fn` over a typeclass with an operation
parameter (e.g. `segtree_poly_set<T: Monoid(op)>(op: T → T → T, ...)`), passing
a plain non-`owned` user `fn` such as:

```heather
fn u64_min(a, b: u64) → u64 {
    if a.unsigned_lt_bit(b) { a } else { b }
}
```

currently reflects `op(lv, rv)` as an external call to `u64_min` (with no
reflected body in `::program`), causing `auto_spec_total` / `compile-owned` to
fail unless the author explicitly marks `owned fn u64_min`. Even when marked
`owned fn`, if the helper is not small enough for leaf-inlining it remains a
spliced callee instead of unfolding directly into the specialized loop body.

## Wanted

During polymorphic reflection in `lib/lang/ownership/owned.hthr`:

1. When a concrete call head came from specializing a static function parameter
   (like `op` in `Monoid<T>(op)`) — or more generally, any small non-recursive,
   non-`owned` user `fn` called on reflectable arguments — automatically unfold
   the call via `unfold` and reflect its body inline inside the specialized IR.
2. If unfolding fails or the callee is recursive and non-`owned`, emit a clear
   diagnostic naming the callee (`u64_min` is not an `owned fn` and could not be
   inlined — mark it `owned fn`).

## Payoff

- Users can pass ordinary pure `fn` combinators (`u64_min`, `u64_max`, custom
  associative ops) to polymorphic `owned fn`s without ceremony.
- Eliminates callee overhead in monomorphized hot loops (e.g.
  `poly_segtree_min_set` matching hand-written `segtree_min_set` code size and
  instruction count).

## Resolution

Implemented in `lib/lang/ownership/owned.hthr` (`reflect_plain_or_user_call`,
`try_bind_plain_params`, `REnv.unfolding`):

- Pure, non-recursive, non-`owned` user `fn` calls (after builtins, `repr_call`,
  `owned fn`s, `io`, and `&mut` calls) are automatically unfolded inline:
  - Fast call-by-value path (`try_bind_plain_params`): peels `tactic::body`
    `λ`s in lockstep with `spine(h)`, reflecting each runtime argument once and
    binding its `LocalRef` in `REnv.lets` (avoiding argument duplication and
    `Call` emission in loops and nested combinators like `poly_combine3`).
  - Fallback `unfold(h)` path for dependent, `Bool`/opaque, static, constant
    `Nat`, or point-free plain functions.
- Recursion (`<gn>::body` `decreases` helpers, direct self-recursion, or
  unfolding stack re-entry) and body-less/opaque plain `fn`s fail with a clear
  diagnostic naming the callee (`is not an \`owned fn\` and could not be inlined
  ... — mark it \`owned fn\``).
- Verified in `lib/_tests/lang/ownership/owned_poly_tests.hthr` using a plain
  non-`owned` `fn u64_max` across `poly_combine3`, `poly_fold_list`, and
  `poly_prefix_sum` (confirming `placed`, `lowers`, `runs`, `count_calls = 0`,
  `program.len() = 2`, and the recursive plain `fn` diagnostic).

## Related

- `lib/lang/ownership/owned.hthr` (`reflect_call_or_fresh`, `open_params_spec`)
- `lib/native/data/poly_data_native.hthr` (`u64_min`, `poly_segtree_min_{set,query}`)
- [[owned-small-leaf-inlining-and-helper-placement]]
