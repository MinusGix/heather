# Tactic cores in K1

> The port coverage below records the pre-cutover audit. See
> `legacy-final-2026-12:crates/k1-corpus/tests/full_tactic.rs` for the
> original mappings. Current tests check the promoted sources directly.

Ten files from `lib/std/tactic/` at `2fe24d64e` (10/117, 8.55%). The SAT path
goes from CNF through two watches, first-UIP analysis and backjumping to a
model or an LRAT log. `cd_refuted` requires checker acceptance. Its result
quantifies over **every valuation**, independently of search and fuel.
The Boolean path enumerates valuations, returns a falsifying witness on
failure, and proves the equation for the supplied atom environment on success.

`by bv_decide` is in [bv_decide.hthr](bv_decide.hthr) and [bv](bv), which came later and
aren't counted below. See the [design](../../../docs/tactics/bv-decide-design.md).

Check this entrypoint from the repository root with
`heather check --root lib --deny-axioms lib/std/tactic.hthr`.
The import of `std::data::support` supplies core Boolean, option and pair
types, numeric comparisons and the canonical data list.

## Coverage

Physical lines include comments and blanks. Declarations count source
functions, data types and theorems once, excluding imports, registrations,
constructors and generated kernel slots. The theorem column is a subset.
Coverage counts legacy declarations with a distinct K1 counterpart of the
same category. The archived audit read each legacy file, applied the explicit rename
map in `tests/full_tactic.rs`, and consumed matching parsed declarations.
Helpers cannot increase the percentage. This measures source coverage.
It does not establish equivalence to the legacy host or tactic syntax.

| File | Legacy LOC | Ported LOC | Decls | Thms | Mapped | Coverage |
|---|---:|---:|---:|---:|---:|---:|
| bool_taut.hthr | 304 | 282 | 42 | 8 | 32/32 | 100% |
| cdcl.hthr | 184 | 196 | 24 | 3 | 18/18 | 100% |
| cdcl_bool.hthr | 49 | 50 | 7 | 1 | 7/7 | 100% |
| cdcl_uip.hthr | 114 | 109 | 17 | 2 | 15/15 | 100% |
| cdcl_watch.hthr | 118 | 112 | 22 | 3 | 17/17 | 100% |
| lrat.hthr | 543 | 594 | 107 | 51 | 75/75 | 100% |
| proof_context.hthr | 166 | 178 | 22 | 4 | 14/14 | 100% |
| quotation.hthr | 294 | 283 | 50 | 3 | 36/36 | 100% |
| reflect_kit.hthr | 203 | 193 | 40 | 6 | 29/29 | 100% |
| tactic_same.hthr | 98 | 110 | 17 | 9 | 11/11 | 100% |
| **Ports** | **2,073** | **2,107** | **348** | **90** | **254/254** | **100%** |

The project also includes `support.hthr` (150 lines, 41 declarations, 15
theorems), `requests.hthr` (63, 12, 0) and the entry module, now `lib/std/tactic.hthr`, (162, 28, 11).
Together the 13 local files have 2,482 lines, 429 declarations and 116
theorems, excluding shared imports. The tests reject axioms at source, export and replay
and scan for proof placeholders.

### Porting choices

- Persistent maps are functions with shadowing writes. Reads can traverse
  every update. The LRAT classifier folds a suffix, then incorporates the
  optional previously seen literal. The proofs cover both interfaces,
  segment addition, chunked inputs and trimming. `staged_refutation` derives
  a unit, keeps two rows and closes the contradiction.
- `Decider` takes its denotation as a parameter. Arena rejected the block
  with that sort-valued predicate stored as a field. `same_under` uses
  separate reply and transport lemmas to stay within module checking fuel.
- Reflection and quotation accept explicit snapshots, interned numeric
  names, references and host callbacks. Quotation separates refusal from
  mismatch and takes already prepared subpatterns. `Proposed` contains
  quoted syntax. The kernel checks the underlying soundness theorem and
  its symbolic application in `excluded_middle`. The benchmark does not
  submit generated syntax to a live goal.
- `Tac` has dependent replies over the proof-context request subset.
  Goals and local scope are explicit. The caller supplies checkpointed
  slot completion. `tactic_same` proves pointwise equivalence, trace
  preservation and bind decomposition over that signature.

## Release measurements before root unification

Linux x86-64, Xeon Platinum 8573C, 5 visible CPUs, rustc 1.100.1. One
warm-up and five measured runs, median per column. Each cold run starts
with an empty module cache in a fresh directory. It does not flush OS
file caches. Timers cover `build_file` only. Full K1 and arena verification
and registry reload run after each build outside the timer. The helper
links workspace release libraries without changing the corpus manifest.

| Operation | Median ms | Rebuilt | Bytes | Peak RSS |
|---|---:|---:|---:|---:|
| Cold build | 896.723380 | 13 | 527,248 `.k1s` + 113 `.k1r` | — |
| Warm build | 22.491911 | 0 | — | — |
| Opaque LRAT proof edit | 132.683718 | 1 | — | — |
| Independent `k1::wire::replay` | 577.114734 | — | 265,753 wire | 5,980 KiB |

The ordinary test and benchmark warm-up edit one theorem body in **each**
port successively. Every edit changes a proof hash, preserves the interface
and rebuilds exactly its owner. Timed edits change `lrat.reaches_true`.
Sizes sum cold segment files by extension. Each replay uses a fresh process
and the entire arena export. The replay timer excludes file I/O and process
startup. Peak RSS is Linux process `VmHWM`, including the input buffer.

### Decision workloads

Each row times one checked `Env::whnf` on a closed constant in the replayed
environment, with 100 million fuel. The harness checks the resulting Boolean
constructor after stopping the timer. Every row has its own warm-up and five
measured calls. False is the expected answer for the three rejection cases.

| Workload | Entry | Expected | Median ms |
|---|---|---|---:|
| Distributivity, 3 atoms | `distribute` | true | 1.169006 |
| XOR reassociation, 4 atoms | `parity` | true | 5.233038 |
| AND versus OR | `non_equivalent` | false | 0.149791 |
| Validate counterexample | `witness` | true | 0.335900 |
| Reify x XOR x = false | `reified_xor` | true | 6.971268 |
| Repeated capture, same node | `captured_twice` | true | 0.288158 |
| Repeated capture, distinct nodes | `different_captures` | false | 0.297363 |
| Three-clause RUP chain | `forward_chain` | true | 0.459397 |
| Repeated invalid hint | `wrong_hint` | false | 0.155003 |
| Move a dead watch | `moved_watch` | true | 1.686039 |
| Report fuel limit | `budget_exhausted` | true | 3.786596 |
| Search and validate model | `validated_sat` | true | 13.289670 |
| Search and check opposing units | `units` | true | 16.964847 |
| Learn and backjump | `learn_and_jump` | true | 487.312139 |

The learning case is the costliest. Its two binary clauses force opposite
values for the second variable after the first decision. A passing result
requires a validated model, exactly one jump and a false first variable.
These small inputs exercise control flow and certificates. They give no
throughput estimate for large SAT instances.

## Five blockers for the 117-file cutover

1. **Producer dispatch.** `elab-v2-arena/src/tactics.rs::tactic_name` and
   `Elab::tactic` enumerate built-ins. Expose a checked producer registration
   and invocation path so imported `bool_taut` and `grind` can run on a
   goal with arguments. A registry sidecar alone cannot execute a producer.
2. **Goal inspection.** `Elab::tactic_ctx` provides kernel domains and
   universe parameters. Implement the bounded `Snapshot`, `View`, `Spine`
   and inference requests in legacy `tactic.hthr` with stable shared node
   identities, local scope and explicit cut markers. Repeated captures and
   atom numbering depend on this contract.
3. **Dependent effects and rollback.** `apply_inner` has internal rollback.
   Expose scoped open/focus, hole assignment and mark/restore to a `Tac`
   interpreter. A failed `proof_context.apply_matching` candidate must
   leave no assignments for its successor, including after premise search.
4. **Quotation back into the arena.** `by_call` imports checked kernel
   proofs. Add a checked path for the legacy `Expr` language that resolves
   global references and local handles, elaborates blanks and implicit
   arguments, and checks the proposed term against the original goal.
   Exercise `reflect_close` and the staged LRAT builders through that path.
5. **Efficient bounded evaluation.** The reference evaluator spends hundreds
   of milliseconds on a two-clause jump here. The port uses structural
   literal decoding, functional maps and explicit truncated subtraction
   (arena rejected `s.depth - Succ(level)`). Provide a budgeted producer
   evaluator with shared state and efficient numeric and map operations.
   Keep independent certificate checking and test larger logs at the
   existing kernel limits.

## Reproduce from the repository root

```sh
scripts/test -p heather-k1-corpus --test full_tactic -- --test-threads=4
cargo clippy --no-deps --all-targets -p heather-k1-corpus -- -D warnings
scripts/test --release -p heather-k1-corpus --test full_tactic full_tactic_bench -- --ignored --exact --nocapture
```
