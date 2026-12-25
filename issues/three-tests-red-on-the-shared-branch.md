---
title: Three tests are red since the merges of 25 December
status: open
labels: [tests, library, tactics]
area: infrastructure
milestone: [none]
created: 2026-12-25
updated: 2026-12-25
---

On `claude/style-d71c8c` at 4ad3dceb7, without other commits:

| Test | Says |
| --- | --- |
| `scripts/test -p heather-k1-modules --test project std_facade_opaque_edits` | `SortedVec::gap_for::loop_eq` in `std::data::vec::sorted_vec` runs out of kernel steps (`Fuel`) |
| `scripts/test -p heather-k1-corpus --test full_data` | runs out of kernel steps too, and doesn't say in which declaration |
| `scripts/test -p heather-k1-cli --test equality two_proofs_in_bars_are_one` | "there is no `zero` in the class `Order`", in a proof with `by positivity` |

Which commits broke them wasn't looked at. `gap_for` was rewritten in d4c03b913 (`Index(xs)` in `SortedVec`), so the first may come from there, and `full_data` with it. All three were red at edd5682cd as well.
