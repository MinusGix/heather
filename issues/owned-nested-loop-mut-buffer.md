---
title: owned fn: mutating &mut List<T> inside an inner loop makes it read-only in the outer loop
status: closed
labels: [ownership,loops,reflector]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-04
updated: 2026-12-04
---

Found while stress-testing in-place insertion sort (`sort_u64`):

```heather
owned fn sort_u64(xs: &mut List<u64>, n: u64) {
    let mut i: u64 = 1;
    while i < n decreases (n - i).toNat() {
        let key = xs.nth(i.toNat()).unwrap_or(0);
        let mut j: u64 = i;
        while 0 < j decreases j.toNat() {
            let prev = xs.nth((j - 1).toNat()).unwrap_or(0);
            if prev <= key { break; }
            xs[j.toNat()] := prev;
            j := j - 1;
        }
        xs[j.toNat()] := key;
        i := i + 1;
    }
}
```

`heather check` refuses `sort_u64`:

> `owned fn sort_u64`: its loop, lifted as `sort_u64::run`, is refused by `owned`:
> ownership / aliasing check failed: cannot write `sort_u64#run#run(…).xs[…]`:
> `sort_u64#run#run(…).xs` is a read-only view (declare the parameter `&mut` to change it)

## Cause

Lifting the inner `while` loop (`sort_u64#run#run`) returns a state record
holding `{ xs, j }`. When the outer loop continues with `xs[j.toNat()] := key`,
the reflector/checker sees `.xs` projected from the inner loop's return record
and classifies it as a read-only `KView` (`checker_diag.hthr:527`) rather than
rebinding the outer `&mut` holder `xs` that the inner loop wrote back.

Distinct from [[owned-nested-loop-pass-words]] (which loses *outer words* not
carried by an inner loop during placement); this blocks any nested-loop
in-place algorithm (`sort`, matrix/graph updates, e-graph rebuild) at reflection
/ ownership check time.

## Done when

- `sort_u64` above passes `heather check` and `heather compile-owned --run`
  (zero axioms), preserving `&mut` mutability across lifted inner loops that
  mutate a buffer.
- Pinned by a test in `lib/_tests/lang/ownership/` and `crates/cli/tests/native_owned.rs`.

## Related
- [[owned-ergonomics-and-magick]]
- [[owned-nested-loop-pass-words]]

## Log

- 2026-12-04: Fixed: the reflector read only names with exactly one `#` as lifted loops (`is_lifted_loop_name`, lib/lang/ownership/owned.hthr), so a loop lifted inside another (`f#run#run`) was reflected as an ordinary owned-fn call answering a State record — the outer loop's `xs` was a read-only view, and placement had no slots for the record result. Any name with a `#` ending in a loop suffix is now a loop of the program, its `&mut` buffer written back to the outer holder. `sort_u64` checks, places, writes `[7,2,5]` → `[2,5,7]` on `bytes_level::run` (lib/_tests/lang/ownership/owned_nested_loops_tests.hthr), and `compile-owned --report --run` certifies it (zero axioms) and sorts natively (examples/owned-native/nested.hthr, crates/cli/tests/native_owned.rs).
