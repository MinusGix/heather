# Solver source proofs

From the repository root, use the release CLI to regenerate and check each
proof in a temporary file. With `--check`, the scripts also require the
result to match the checked-in solver byte for byte.

```sh
python3 scripts/owned-pin/cc.py --check
python3 scripts/owned-pin/cutsat.py --check
python3 scripts/owned-pin/test_generate.py
```

Omit `--check` to update a solver after a source change. Use `--out PATH`
to inspect a separate candidate. The emitter uses `target/release/heather`
and `target/native-images` by default. It replaces the proof imports and
the section from `// Source agreement.` to `// End source agreement`.

## How the emitter chooses branches

`pin_discover(..., solver := True)` checks declaration types and lifted
loop fields, then reads the source tests before lowering erases their
polarity. A `SolverLayout` pairs these tests with the parameter labels
and reflected program. The emitter reads the tests in branch order.

| Code | Source test |
| --- | --- |
| `e`, `l` | Equality, unsigned less-than |
| `E`, `L` | The corresponding negated comparison, with arms swapped |
| `c` | A compound condition consuming a group of joins |
| `x` | An unrecognized source expression requiring explicit handling |

The source distinguishes a Boolean condition from a numeric choice
followed by a comparison with one. Both may lower to the same joins.
The emitter checks the complete comparison order and rejects missing,
ambiguous and unused joins. The layout generator opens result constructors
and follows inlined leaf functions that have no separate program label.
The leading operand of a short-circuit condition can contain an inlined
test of its own. Later operands belong to the short-circuit group.

A compound source test can also lower directly to nested returns or
a pair of assignments. The emitter follows adjacent comparisons that
share an identical failure value. It records which arm continues at
each test. Paired assignments must forward both projections in order
and agree on both failure values, including a mutated buffer. Ordinary
nested conditionals retain their separate tests even when the same
values appear in their arms.

The emitter accepts a single conjunction per such chain. It rejects
ambiguous destinations or unmatched source tests. Both solvers use
this pass. CutSat still supplies two dependent loop branches and one
call-evidence override for a large proof.

These choices guide proof construction. The evaluator and Python are
untrusted. The kernel checks the resulting Heather proof against the
source call and the actual reflected program with axioms denied.
