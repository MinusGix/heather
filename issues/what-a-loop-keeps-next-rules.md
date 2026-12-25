---
title: What a loop keeps: a bound with the start in it, and a count against the round
status: open
labels: [elaborator,proofs]
area: language
milestone: [none]
created: 2026-12-25
updated: 2026-12-25
---

Heather finds `x <= b` and `x < b` for a variable `x` of a loop and something that stays the same ([[what-a-loop-keeps-is-found]]). Read on 2026-12-25: all loops in `lib/native/text.hthr` and `lib/std/text/`, and those of Kruskal's algorithm. What is still tested or asked for only because of a proof has three shapes.

**1. A bound that is only reached by moving.** Built on 2026-12-25. `find_line` in `lib/std/text/regex/search.hthr` tests `i <= n` after the loop.

```heather
let mut i := from;
while i < n && xs[i] != 10 { i := i + 1; }
if from < i { xs[i - 1] } else { 0 }
```

`i <= n` isn't true at the start, since `from` can be larger. Each round keeps `i <= max(from, n)`, which is always true at the start. This checks now.

**`find_line` still has its test.** Without it the function checks, and so does all of `search.hthr` if `answer` gets `kept: i.toNat() <= max(from.toNat(), n.toNat())` in place of the test, 14 lines changed. But `bench/search/parts.hthr` has two theorems about the loop from any state `(row, i)`, and they would need the claim as a hypothesis. The session that works on the search decides, since it measures with that loop. Checking `find_line` takes 2.4 seconds then, and 0.2 now, more than half of it for the ordinary tries before the search ([[omega-reads-the-proofs-in-a-term]]).

**2. A count against the number of the round.** `count < m` in Kruskal's algorithm (twice).

```heather
let mut count: u64 = 0;
for i in n { if xs[i] != 0 { out[count] := xs[i]; count := count + 1; } }          // needs `count <= i`
```

The state of a `for` has only the variables, and `i` stands beside it: `(i, now)`. A claim about both needs a state that knows `i`, as `Loop::keeps` already gives `λ i now`.

**3. What a function says of its result.** `first_line` in `lib/native/text.hthr` tests `after.len() < rest.len()` for `rest.cut()`, "It always is. With the test there is no proof in the loop." This isn't about the loop. A result type with the proof in it says it, `→ Option<(line: Text, rest: Text, less: rest.len() < t.len())>`, or a theorem that `omega` looks up for a call of `cut`.

Two tests in the same file aren't needed today: `if both: 0 < rest.len() && 0 < more.len()` in `starts_with`, where the `while` tests `0 < more.len()`, and `if some: 0 < rest.len()` in `cut`, which repeats the test of its `while`. Without them the proofs beside them change.

`line_start` in `search.hthr` has `i <= stop` for `i = stop - 1`, which is wrong for `stop = 0`. All callers have `0 < stop`, so there the function can ask for it.

## Done when

`kruskal` has no `count < m`, with the machine code as good as now, and somebody has decided about `i <= n` in `find_line`.
