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
ambiguous and unused joins. CutSat's small `rules` table accounts for
inlined sign tests and result projections. Each entry specifies the
expected source order and the order to match against the IR. If either
changes, inspect the affected declaration and its lifted body.

These choices guide proof construction. The evaluator and Python are
untrusted. The kernel checks the resulting Heather proof against the
source call and the actual reflected program with axioms denied.
