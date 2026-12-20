# Wave 8 · finite data, orders and parser progress

From `0128158e9`, 20 new `lib/std/` sources bring the Wave 7 count from
91 to **111**. Each port covers the slice below. The test checks the
original path, excludes basenames from Waves 1–7 and pins each port's
theorem count. Support, entry and termination contribute no new sources.

| Scope | Files | LOC | Source declarations | Theorems |
|---|---:|---:|---:|---:|
| Before merge including support | 22 | 453 | 127 | 84 |
| Additional termination file | 1 | 27 | 6 | 4 |
| Merged entry including new import | 23 | 481 | 133 | 88 |

Counts include only Heather files. Declarations exclude imports, generation
and registry directives. Theorems are a subset. The test elaborates in
discovery order with elab-v2-arena and independently replays each complete
wire stream. Entry has 211 declaration roots, 244 globals and 145071 bytes.
Termination shares support, contracts and repetition with entry. Its standalone stream
has 104 roots, 118 globals and 57372 bytes. Both passed with zero axioms,
zero `sorry` and zero `defer()`.

## Source map

Append `.hthr` to each path under `lib/std/`. Each port keeps the basename.

| Source | Checked slice |
|---|---|
| algebra/lattice | Boolean meet, idempotence, commutativity and associativity |
| algebra/order | Product preorder on pairs of naturals, reflexivity and transitivity |
| data/byte_trie | Three-way byte comparison on Nat codes, self comparison and endpoint cases |
| data/eytzinger | Child spacing and bounds, trailing ones recovery on low-bit-first paths |
| data/fin | Indexed finite values and proof by induction that the value is below the index |
| data/fintype | Cardinality and existential search over supplied enumerations, including Bool |
| data/list_words | Polymorphic update and length preservation, totalized by ignoring out-of-range writes |
| data/perm | Adjacent swap preserves every Nat occurrence count |
| data/sparse_set | Dense back-reference and active prefix checks with total Nat lookup functions |
| data/store_copy | Key field equality and injectivity of the free-slot store constructor |
| data/store_path | Generation-checked Nat slot writes and last-write-wins |
| data/view | Functional map update and deletion on Nat keys, including a miss law |
| data/wbtree | Cached size of polymorphic nodes and strict growth over the left subtree |
| num/bounded | Downward closure and increment below a fitting limit |
| num/sub_repr | Round trip and equality reflection with explicit inverse hypotheses |
| parser/contracts | Success consumption bounds, vacuous failure and weakening |
| parser/recursion | Strict cursor progress implies a decrease in remaining length |
| parser/repetition | Exact final offset and consumption bound for repeating a one-token success |
| relation/labelled_transition | Optional label traces, silent steps and visible events |
| relation/relation_props | Generic reflexivity and transitivity predicates with Nat order witnesses |

The Nat slices omit machine overflow. The parser slices model offsets and
reply shapes. They do not implement the full parser combinator library.
The generated `Key::ext` and `ByteCmp::decidable_eq` are both called.
Entry resolves `*` through the imported `Meet` instance and exercises
expression-position `simp()`, `omega()` and `calc`. The bounded proofs use
`by calc`, and child ordering uses `apply(next_larger)` with inferred index.

## Reproduction and release results

Run from the workspace root with Bash and Rust installed.

```sh
cargo test -p heather-k1-corpus --test wave8
cargo clippy --no-deps --all-targets -p heather-k1-corpus -- -D warnings
cargo test --release -p heather-k1-corpus --test wave8 wave8_bench -- --ignored --nocapture
```

The [Wave 9 release comparison](../wave9/README.md#release-measurements)
reports the before and after measurements at `44b9d678a` including disk
sizes and peak replay RSS. The merged build reloads warm with zero
rebuilds. After the timed rounds the driver edits the zero-iteration
proof in termination itself and checks proof hash, interface stability,
one rebuild and a subsequent clean reload.

The standalone Rust driver links the release workspace libraries. Build
times cover `build_file`. Compilation, copying, mutations, registry checks
and both project verifiers run outside the timer. The driver checks that
entry read the Meet class. Replacing the proof of `repeat_once` with
`Refl()` changes its proof hash and preserves the interface. The next
edit adds `register grind repeat_once;` alongside the original simp rule,
preserving the edited proof hash. Each edit rebuilds only repetition.

A fresh child reads the unedited entry wire and times only
`k1::wire::replay`. Linux VmHWM includes the process and input buffer.
The comparison reports the median peak.

## Friction for Wave 9

- Resolved at `1b21106d6`. The earlier `unexpected helper` failure no
  longer prevents caching the measured equation and decreasing loop.
  Both are now in the entry closure and also replayed in isolation.
- syntax-v2 represents generation with an axiom placeholder and a
  `Surface::Generate` marker. The AST check exempts only marked directives.
  Exported declarations and replayed globals have no exemption. The
  formatter normalizes `while n > 0 decreasing n` to `decreases n`.
- Direct `omega()` on the indexed Fin branches and the tree size
  expression reported unsupported arithmetic. Explicit Nat lemmas work.
  For free-store injectivity the local let proofs did not suffice for
  omega. Passing them as hypotheses to `equal_lengths` worked.
- The induction for repetition failed with the sum written as
  `begin + n`. Putting the induction variable first made the successor
  step reduce. A separate arithmetic lemma transfers the result to the
  parser contract's operand order.
- Rewriting inside nested slot writes left a residual goal. Explicit
  selection and constructor congruence proofs worked. Simplifying local
  variable equalities in equality reflection required a constant-headed
  left side, so the proof chains those equalities with `by calc`.
- This run covers elaboration, caching and kernel replay. Code generation
  was outside the measured path.
