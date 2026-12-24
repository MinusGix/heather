---
title: Each `omega` takes 300 ms if a few facts speak of a function that has an instance as argument
status: open
labels: [tactics,performance]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

The goal needs only `h`, and the other facts are about numbers it doesn't mention:

```heather
import std::word; import std::num; import std::num::facts; import std::data::list::list;
import std::finite::orders; import std::text::edit_distance;

theorem two(xs, ys: List<u8>, x: u8, a, b, j, m: ℕ, h: m < 5,
    p: a = xs.distance(take(ys, j)),
    q: b = append(xs, [x]).distance(take(ys, j))): m <= 5 { by omega }
```

`scripts/perf why` gives for the `omega` alone:

| Facts besides `h` | `List<ℕ>` | `List<u8>` | steps (`u8`) |
| --- | --- | --- | --- |
| none | 0.1 ms | 0.1 ms | 389 |
| `p` | 0.4 ms | 5 ms | 637 |
| `p` and `q` | 1.1 ms | 36 ms | 958 |
| three facts `a = d`, `b = e`, `c = f` between variables | 0.1 ms | 0.2 ms | 407 |

In a real proof there are six such facts, and each `omega` takes 250 to 400 ms: `EditRow::next_entry` and `next_between` in [edit_row_is.hthr](../lib/std/text/edit_row_is.hthr) have eight each, which is nearly
all the time of that file. The steps hardly grow, so the work isn't counted, and no limit on steps would stop it.

`distance` has the instance `Compare<u8>` as an argument. It is made of `Compare<ℕ>` with `Compare::along`, with proofs inside. The guess is that the tactic opens or compares these instances for each pair of terms.
That fits the difference between `ℕ` and `u8`, but I haven't looked into the tactic.

## Done when

The two columns are about the same, and the time doesn't grow with facts that share no number with the goal.
Related: [[omega-atoms-up-to-computation]].
