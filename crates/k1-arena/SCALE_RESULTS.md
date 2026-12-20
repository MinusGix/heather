# Lane IU release measurements

The baseline was `16f389999`. Both release binaries ran on the same cloud
computer with Rust 1.100.1. The unchanged `heather-k1-bench --scale-suite`
stopped on both builds at `prepare.c0` with a depth error in `k0_subst`.
These are individual `--scale-point` workers, using the same baseline-generated
wires on each build. Each time is the worker's median, with setup excluded.
RSS is the worker process high-water mark. System load varied between runs.

## Default arena replay

| Family | Wire declarations | Before ms | After ms | Before KiB | After KiB |
|---|---:|---:|---:|---:|---:|
| dag | 4096 | 26.57 | 26.83 | 5416 | 5308 |
| num | 1270 | 1195.46 | 342.41 | 42272 | 9632 |
| data | 757 | 311.28 | 145.71 | 6268 | 5960 |
| core | 520 | 211.06 | 52.97 | 8152 | 4816 |
| tactic | 433 | 104.11 | 33.36 | 13168 | 4980 |

Five further paired DAG workers gave medians of 36.54 and 33.94 ms.
All five files agreed on published counts between K1 and default, forced
flat and forced interned arena replay. The arena reported zero axioms.

The hot allocation happens during checking. For num, retaining the flat and
interned prefixes took 50,284 and 49,450 nodes respectively. In a separate
instrumented run the following counts include scratch nodes. Appends count
all successful new node insertions, even those subsequently rolled back.

| Family | Flat appends | Adaptive appends | Flat peak nodes | Adaptive peak nodes | Substitution hits |
|---|---:|---:|---:|---:|---:|
| dag | 372744 | 372744 | 61522 | 61522 | 0 |
| num | 11132789 | 348011 | 1587655 | 53690 | 56964 |
| data | 2458745 | 165144 | 129714 | 27617 | 12467 |
| core | 1651211 | 80507 | 171874 | 17797 | 3761 |
| tactic | 803039 | 60233 | 427582 | 17360 | 3863 |

The default replay path starts flat. A sort, Nat eliminator or J in the
wire enables exact operand interning for subsequent nodes. This heuristic
keeps the synthetic opaque application DAG flat. Explicit interning modes
and the retained arena API keep their original choices.

Exploratory single-run comparisons on interned wires gave 360 to 458 ms
for num with open judgments keyed by the whole context, and 142 to 205 ms
for data with shared weak-head results. Cross-call eliminator demand reuse
also varied, improving core in one trial but increasing tactic from 33 to
59 ms. These caches were dropped. A bounded direct-mapped substitution
cache gave five-run median improvements on num, data and tactic. It charges
the original rewrite cost and is discarded on every checker transaction.

## Tactics

| Worker | Sizes | Before ms | After ms |
|---|---|---|---|
| live.bool | 1 / 2 / 4 / 8 / 16 | 2.35 / 4.64 / 33.37 / 1015.87 / step limit | 1.59 / 4.60 / 27.00 / 0.44 / 2.93 |
| calc | 8 / 16 / 32 / 64 / 128 | 1.02 / 6.32 / depth / telescope / telescope | 0.56 / 1.53 / 6.66 / telescope / telescope |

The Boolean fixture imports only support, reflect_kit and bool_taut. Its
large equalities hold by conversion, so the kernel checks reflexivity.
Eight atoms went from 95,672 to 4,956 KiB. A separate live-host check
replayed the 5, 8 and 16 atom fixtures and a five-input conjunction with
its negation using the CDCL imports, all without axioms. Non-convertible
goals above four distinct inputs require cdcl_bool alongside bool_taut.
Search and certificate checking can still run out of fuel.

The surface worker creates a fresh hypothesis per edge and explicitly
expects the telescope limit at 64 and above. A direct release measurement
of Simp::calc using a fixed local reflexive order hypothesis took
0.154 / 0.288 / 0.632 ms then failed on depth at 64 and 128 before the
change. After balancing, the same five calls took 0.079 / 0.174 / 0.294 /
0.601 / 1.191 ms. Long paths replay through K1 wire. A separate test checks
128 distinct hypotheses and both error positions adjacent to the split.
