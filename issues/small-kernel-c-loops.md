---
title: The small kernel finishes the C graphs but runs out on 32 proof declarations
status: open
labels: [kernel,performance]
area: kernel
created: 2026-12-29
updated: 2026-12-30
---

The model and the imported bodies in [the C example](../examples/c/README.md)
replay completely in the reference kernel. Adding the statements that relate
them to existing functions changes that sharply.

```sh
cat >target/c_claims.hthr <<'H'
import examples::c::binary;
import examples::c::bound;
import examples::c::calls;
import examples::c::dot;
import examples::c::loaded;
import examples::c::machine;
import examples::c::reductions;
import examples::c::replacement;
import examples::c::search;
import examples::c::size;
import examples::c::statements;
import examples::c::wrapper;
import examples::c::zlib_graph;
import examples::c::zlib_llp64;
H
scripts/capped target/release/heather check --root . --cache target/k1-cache --wire-out target/c_claims.k1 target/c_claims.hthr
scripts/capped target/release/heather replay --arena --json target/c_claims.k1
CPU_SECONDS=1200 scripts/capped target/release/heather replay --json target/c_claims.k1
```

At `c4935e3b7` the arena checked 5,838 entries with zero axioms. At the default
100 million steps per declaration the small kernel left 32 unfinished and
21 dependent. The latter were checked but rely on something unfinished.
Relinking the same files, checking the encoding was byte-for-byte identical
and using the corresponding `linked.symbols` gave these counts.

| Origin | Unfinished | Dependent |
| --- | ---: | ---: |
| `std::data::lanes` | 8 | 7 |
| `bench::programs` | 4 | 3 |
| `examples::c` | 20 | 11 |

To see the difference, import just `examples::c::loaded`,
`examples::c::zlib_graph` and `examples::c::zlib_llp64`. All 4,269 entries
checked in both kernels.
For a shorter example that runs out, import just `examples::c::bound`.
The statement `Bound::small` is arithmetic on naturals and powers, without
executing any C code. Also look at `Bound::amount`, `Bound::exact` and
`Bound::saturates`. In the search, even `Search::branch`, a proof of one
instruction, runs out. The new wrapper and substitution proofs added
`clip`, `capped`, `at_u32_max`, `saturating_add` and `ahead` to the
unfinished list. Compare `mix_step`, which uses compositional rules
for expressions and finishes, with `Dot::accumulate`. No change of the C
semantics or of the testing allowance should be needed.

Repeat with the independent reader at `4a8657fc3`. Replace all imports
above with these four.

```heather
import examples::c::source::bench;
import examples::c::source::zlib;
import examples::c::source::rejections;
import examples::c::zlib_llp64;
```

The arena checked all 5,576 entries with zero axioms. The small kernel
left 18 unfinished and two dependent. One unfinished proof is
`BitVec::is_digit_iff`. The other 17 are `adjacent`, the seven comparisons
of parsed definitions with the imported graphs and the nine rejection
tests. Both dependent entries come from decimal parsing in the library.
These are proofs by conversion on closed inputs. They give a separate
test of sharing from the symbolic arithmetic in the loop proofs.

With the parser in `493ba2686`, include the two readings of the wrapper
and the five new rejection tests. Use the same commands with these imports.

```heather
import examples::c::source::bench;
import examples::c::source::zlib;
import examples::c::source::caller;
import examples::c::source::rejections;
import examples::c::zobject::limit;
```

The arena checked 5,610 entries, zero axioms. Small-kernel replay with
the same budget left 25 unfinished and the same two dependent. The seven
additional timeouts are `LP64::compressBound`, `LLP64::compressBound`,
`missing`, `arity`, `array_width`, `directive` and `attribute`. In contrast
the general proof relating statement and graph executions, imported
alone as `examples::c::flow::agreement`, replayed all 4,294 entries
in both kernels.

## Done when

Compare the conversion costs on the first unfinished goals. Determine how
much is arithmetic, unfolding a graph or repeated work in open conversions.
See [[small-kernel-doubles-its-work-with-each-bit]],
[[small-kernel-opens-structures-first]] and [[small-kernel-repeats-shared-terms]].
Use the same files and budget for measuring progress. The goal is complete
replay, with no extra axioms and no unfinished dependencies.
