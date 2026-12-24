# Review of the issue tracker, December 2026

On 2026-12-21 Heather moved to a new kernel and elaborator (K1), and commit `749bda19a` deleted the old toolchain and most of the old
library. This review went through every issue that was open then and made it true for the toolchain of today. The tag
`legacy-final-2026-12` has everything old.

"The code is gone" was no reason to close an issue. It was closed when the thing is done, or when nobody can meet the problem any
more. A loss has the label `lost-in-cutover`: `scripts/issue list --label lost-in-cutover` shows them all.

## Numbers

938 issues were open at the start.

| Decision | Issues |
| --- | --- |
| Closed: done | 178 |
| Closed: can't come up any more | 143 |
| Merged into another issue | 256 |
| Rewritten | 297 |
| Kept as it was | 64 |

The review also filed 58 new issues, most of them for losses that had none. 200 issues describe a loss, old and new ones together
(a merged one counts once, in its target).

**A second look at 40 closed issues.** After the first pass, 40 closed issues were drawn at random and read again in full, trying to show that closing was
wrong. 39 were right. One was flawed: `stdlib-surface-style-lint` was merged into `lint-roadmap`, and its two style rules had got lost on the way. They
are there now. Another mistake turned up outside the sample, because a reader was unsure: `uncurried-recursions-library-sweep` was closed as
done, and 378 places are left. It is open again. A script also compared each merged text with its target. None is missing.

## What to bring back first

At most fifteen, in the order in which they help. "Today" is what the checker said on 2026-12-24. The commands in 14 and 15 don't exist yet.
The sizes are estimates from reading the code. Small is a change in one place, medium touches several files, and large needs a plan with
several steps. Numbers 10, 12 and 13 are already being worked on.

**1. Every error in one run.** Medium. `crates/k1-modules/src/lib.rs`, `crates/elab-v2-arena/src/lib.rs`. [check-reports-every-error](../../issues/check-reports-every-error.md)

```heather
theorem a: 1 = 2 { Refl() }
theorem b: 1 = 3 { Refl() }
```

Done on 2026-12-24: both are reported, and every `?hole`. Before, it was only the first.

**2. Each arm knows its case.** Medium. `crates/syntax-v2/src/parser.rs`, `crates/elab-v2-arena/src/nominal.rs`. [match-arm-equation-k1](../../issues/match-arm-equation-k1.md), [match-eqbind-generalizes-passed-hypotheses](../../issues/match-eqbind-generalizes-passed-hypotheses.md)

```heather
theorem pick(c: Bool, P, Q: Sort, yes: c = true → P, no: c = false → Q): P ∨ Q {
    match h: c { true => Inl(yes(h)), false => Inr(no(h)) } }
```

Today: "unknown name `h`". 386 old files used it. The hypotheses should change with the case too, without `generalizing`, which the new library writes over 800 times.

**3. `omega` reads ordinary claims, and takes facts.** Small for `omega(h)`, medium for the rest. `crates/k1-omega`, `crates/elab-v2-arena/src/omega.rs`. [omega-closes-arbitrary-goal-by-contradiction](../../issues/omega-closes-arbitrary-goal-by-contradiction.md), [omega-div-mod-goal-cost](../../issues/omega-div-mod-goal-cost.md)

```heather
theorem o(a, b: Nat): a < b ∨ b <= a { by omega }
theorem d(n: Nat, h: n < 256): n / 16 < 16 { by omega }      // and by omega(h(a))
```

Today the first is "unsupported", and the second gets a counterexample that is false: `n / 16 = 16, n = 0`. `omega(h)`, which the audit counted 5,921 times in the old library, says "omega takes no arguments". A tactic that prints a false counterexample sends the reader looking for a mistake that isn't there.

**4. A function may call itself wherever it wants, and others too.** Medium. `crates/elab-v2-arena/src/{decreases,nominal}.rs`. [fn-recursion-means-the-function](../../issues/fn-recursion-means-the-function.md), [mutual-recursion-measure-synthesis](../../issues/mutual-recursion-measure-synthesis.md), [decreases-on-theorems](../../issues/decreases-on-theorems.md)

```heather
fn sum(n: Nat) → Nat { Succ(match n { Zero => 0, Succ(k) => sum(k) }) }
fn even(n: Nat) → Bool { match n { Zero => true, Succ(k) => odd(k) } }    // and odd calls even
```

Today: "unknown name `sum`", "unknown name `odd`". If the library has a function of that name, the call silently means that one.

Done on 2026-12-24: a function calls itself wherever the recursion ends, neighbours call each other, and theorems do both. The name never means another function.

**5. Compare values of your own type.** Medium. `crates/k1-derive`, `crates/elab-v2-arena/src/derive_wire.rs`. [decidable-equality-for-own-types](../../issues/decidable-equality-for-own-types.md)

```heather
inductive Color { Red, Green }    generate decidable_eq(Color);
fn same(a, b: Color) → Bool { if a = b { true } else { false } }
```

Done on 2026-12-24: `generate decidable_eq` makes an instance, for fields of any type that has one, and `by decide` uses it too.

**6. Join lists and strings with `++`.** Medium. The operators of the elaborator, `lib/std/num/operators.hthr`, `lib/std/data/list`, `lib/std/text`. [append-and-other-operators-k1](../../issues/append-and-other-operators-k1.md)

```heather
fn f(xs: List<Nat>) → List<Nat> { [1] ++ xs }
fn g(s: String) → String { "a" ++ s }
```

Today: "define Concat in scope to use ++".

**7. Leave a loop or a function early, and ranges.** Large. `crates/elab-v2-arena/src/{block,loops}.rs`, `lib/std/core/loop.hthr`. [pure-imperative-statements](../../issues/pure-imperative-statements.md)

```heather
for x in xs { if x = c { return Some(i); } i := i + 1; }
for i in 1..n { … xs[i] … }    xs[2..]
```

Today: "use a block tail expression instead of return". `let x := o?;` belongs to it ([question-mark-leaves-early](../../issues/question-mark-leaves-early.md)).

**8. Trees, maps and heaps that one can prove things with.** Large in all, for about three sessions side by side. `lib/std/data/{tree,map,hash,heap}`. [search-trees-and-maps-laws](../../issues/search-trees-and-maps-laws.md), [heaps-sequences-and-range-trees-laws](../../issues/heaps-sequences-and-range-trees-laws.md), [data-structures-stored-in-lists](../../issues/data-structures-stored-in-lists.md)

```heather
theorem t<V>(m: WBTree<Nat, V>, k: Nat, v: V):
    wb_lookup(wb_nat_order(), wb_insert(wb_nat_order(), m, k, v), k) = Some(v)
```

Today the functions are there and this isn't proved. Thread 148 of [parallel-work](parallel-work.md) waits for this list.

**9. Division, and real numbers with the algebra.** Medium each. The elaborator and `lib/std/algebra` for the first (built on `claude/design-division`), `lib/std/num/creal.hthr` and `lib/std/analysis/real` for the second. [k1-math-notation](../../issues/k1-math-notation.md), [real-completeness-interfaces](../../issues/real-completeness-interfaces.md)

```heather
fn half_of<K: OrderedField>(x: K) → K { x / 2 }
theorem t(x, y: CReal): x + y ≈ y + x { by ring }
```

Today: "`/` has no meaning on `K`", "`+` has no meaning on `CReal`". So no theorem of the calculus library applies to the reals. `exp`, `log`, `sin` and `cos` (thread 147) wait for it.

**10. Compiled functions that call others, and tables.** Large. Under way in the threads for machine code and object files. `lib/native/machine`, `lib/native/object`, `crates/k1-cli/src/build`. [x86-calls-stack-frames](../../issues/x86-calls-stack-frames.md), [owned-table-after-routine](../../issues/owned-table-after-routine.md), [elf64-structured-image](../../issues/elf64-structured-image.md)

```heather
fn fib(n: u64) → u64 decreases n.toNat() { if h: 1 < n { fib(n - 1) + fib(n - 2) } else { n } }
// heather build main.hthr --export fib --obj fib.o
```

Today: "cannot compile fib: it calls another function, or itself". A function that needs neither builds since 2026-12-24, and C can link the file. CRC-32, SHA-256, regular expressions and the lexer wait for tables of constants.

**11. Proofs that follow a function or a loop.** Large. `crates/elab-v2-arena/src/tactics`, `crates/elab-v2-arena/src/decreases.rs`. [induct-through-result-matches](../../issues/induct-through-result-matches.md), [cases-on-hypothesis-tactic](../../issues/cases-on-hypothesis-tactic.md), [loop-and-invariant-tactics](../../issues/loop-and-invariant-tactics.md)

```heather
let ⟨d, first, rest⟩ := cases h;          // h: parse(s) = Some(d)
theorem b(…, h: Inv(xs, i), g: i < len(xs)): Inv(update(xs, i, |x: Nat| 0), i + 1) { by ground }
```

Today one writes each case by hand, and `ground` stops as soon as a list is written to. `induct f(x)`, one goal for each way through `f`, is gone too. On six old proofs the loop tactics cut 426 lines to 102.

**12. A check that a buffer isn't used after it was given away.** Large. The [design](../language/ownership-k1-design.md) and a prototype are there. Later `lib/native/owning`. [ownership-checker](../../issues/ownership-checker.md)

```heather
let mut ys = xs;  ys[0] := 7;
(xs, ys)
```

Changing `ys` in place would change `xs` too. Today `by read` accepts this, and the machine stage answers `ok = false` with no name, line or reason.

**13. Errors, goals and types while you edit.** Large. Under way in the editor thread. `crates/k1-cli`, `crates/k1-modules`. [lsp-from-the-meta-layer](../../issues/lsp-from-the-meta-layer.md). It needs number 1.

**14. Two small commands.** Small and medium. `crates/k1-cli`, `crates/k1-modules`. [axioms-behind-a-theorem](../../issues/axioms-behind-a-theorem.md), [heather-eval](../../issues/heather-eval.md)

```text
heather check main.hthr --axioms uses     →  uses rests on: bad
heather eval main.hthr 'halves(10)'       →  Some(5)
```

Today `check` names the axioms of everything that is imported, not of one theorem, and `run` knows only numbers, `Bool`s and lists of numbers.

**15. Proofs that Lean and Rocq can check.** Medium to large, a new crate. [heather-proof-export](../../issues/heather-proof-export.md)

```text
heather export main.hthr --theorem sort_sorted --to lean
```

The old exporter did this for 3,833 of the 3,921 definitions and theorems of the library then. Today there is none. It is the strongest evidence for somebody who doesn't trust our kernels, and the next area on the roadmap.

### Bugs that shouldn't wait for the list

The first five are programs that check today and mean something else than they say.

| What happens | Issue |
| --- | --- |
| `match r { mk(h := x, w := y) => x }` gives the first field, which is `w`. The names are dropped. Repaired on 2026-12-24. | [named-and-partial-patterns](../../issues/named-and-partial-patterns.md) |
| `fn half(n) { … half(n - 2) … }` calls the library's `half`, not itself, wherever a call isn't seen as recursion. So `half(9) = 3` checks for a function that always gives 0. Repaired on 2026-12-24. | [fn-recursion-means-the-function](../../issues/fn-recursion-means-the-function.md) |
| `codata Stream<A> { … }` declares a finite type, so one can prove that no stream exists. Refused since 2026-12-24. | [codata-means-inductive](../../issues/codata-means-inductive.md) |
| `partial fn`, and even `nonsense fn`, means `fn`. `while c invariant (1 = 2)` isn't checked. | [forms-that-are-read-and-ignored](../../issues/forms-that-are-read-and-ignored.md) |
| `priv inst fn` is used by every file that imports the module. Repaired on 2026-12-24. | [private-instances-reach-importers](../../issues/private-instances-reach-importers.md) |
| After a change to the checker itself, the cache gives the old results, unless somebody remembered to change a key. | [module-interface-schema-hardening](../../issues/module-interface-schema-hardening.md) |
| The nightly check of master still builds the old program, so it can't finish. The last commit known to be green is from 2026-12-19. | [sentinel-seed-follows-master](../../issues/sentinel-seed-follows-master.md) |

The notation session is making the forms that are read and ignored into errors (rows 1, 3 and 4).

### The library, cut into folders

Several sessions can work side by side, one folder each. Only the marked ones wait for another.

| Folder | What comes back | Size | Waits for |
| --- | --- | --- | --- |
| `lib/std/data/vec`, `set`, then `hash` | seven structures keep a function instead of a list, so each step gets slower: ring buffer, bit set, hash tables ([issue](../../issues/data-structures-stored-in-lists.md)) | small, then large | |
| `lib/std/data/tree/wbtree`, `interval_tree` | what a lookup finds after an insert or a remove ([issue](../../issues/search-trees-and-maps-laws.md)) | medium | question 61 |
| `lib/std/data/map` | the same for the tries, and union, intersection, difference | medium | question 61 |
| `lib/std/data/tree/bit_tree`, `eytzinger`, `static_btree` | the search finds the right place | medium | |
| `lib/std/data/list/window` | laws of sliding windows ([issue](../../issues/heaps-sequences-and-range-trees-laws.md)) | small | |
| `lib/std/data/heap`, `graph` | the smallest entry comes out first, and Dijkstra's paths are shortest | medium | `list/window` |
| `lib/std/data/uf`, then `egraph` | undo, and explanations that are right ([issue](../../issues/undo-and-explanation-laws.md)) | medium, then large | |
| `lib/std/data/list/skew`, `heap/deque`, `vec/trail_array`, `tree/fenwick` | laws of the sequences and of sums over a range | medium | |
| `lib/std/data/store`, `vec/view` | one interface for containers ([issue](../../issues/view-class-and-syntax.md)) | medium | |
| `lib/std/data/bitvec` | bounds of `&` and `\|` as numbers, differences at any width ([issue](../../issues/bitvec-rotates-and-wide-ops.md)) | small | |
| `lib/std/num/creal`, `lib/std/analysis/real` | the reals in the algebra classes, then `exp`, `log`, `sin`, `cos` ([issue](../../issues/real-completeness-interfaces.md)) | medium, then large | division |
| `lib/std/analysis/closed_interval` | a continuous function has a supremum ([issue](../../issues/supremum-of-a-continuous-function.md)) | small | |
| `lib/std/float` | each operation is correctly rounded, then the errors of sums ([issue](../../issues/floating-point-formalization.md)) | medium, then medium | |
| `lib/std/text` | the UTF-8 check and the edit distance ([issue](../../issues/utf8-check-and-edit-distance.md)) | small to medium | |

`lib/std/sys/os/linux` should wait for a model of Linux on `lib/x86`, or the work is done twice.

## What was lost, by group

The most important group comes first, and the same inside each group.

**1. Messages and commands: seeing what is wrong**
- Only the first error of a run was shown, until 2026-12-24: [check-reports-every-error](../../issues/check-reports-every-error.md). No editor support: [lsp-from-the-meta-layer](../../issues/lsp-from-the-meta-layer.md). Warnings and `--fix`: [lint-roadmap](../../issues/lint-roadmap.md). Errors that a program can read: [json-diagnostics](../../issues/json-diagnostics.md).
- Evaluate an expression, check one theorem, or a line without a file: [heather-eval](../../issues/heather-eval.md), [check-one-declaration](../../issues/check-one-declaration.md), [check-a-snippet](../../issues/check-a-snippet.md). The axioms of one theorem: [axioms-behind-a-theorem](../../issues/axioms-behind-a-theorem.md). A limit that says it was reached: [limits-flag](../../issues/limits-flag.md).

**2. Writing programs and proofs**
- An arm knows its case, and hypotheses change with it: [match-arm-equation-k1](../../issues/match-arm-equation-k1.md), [match-eqbind-generalizes-passed-hypotheses](../../issues/match-eqbind-generalizes-passed-hypotheses.md).
- Recursion: [fn-recursion-means-the-function](../../issues/fn-recursion-means-the-function.md), [mutual-recursion-measure-synthesis](../../issues/mutual-recursion-measure-synthesis.md), [decreases-on-theorems](../../issues/decreases-on-theorems.md), [measures-found-again](../../issues/measures-found-again.md), [well-founded-order-combinators](../../issues/well-founded-order-combinators.md). Types: [nested-inductives-container-fields](../../issues/nested-inductives-container-fields.md), [indexed-families](../../issues/indexed-families.md), [unnamed-fields-and-big-records](../../issues/unnamed-fields-and-big-records.md).
- `return`, `break`, ranges and `e?`: [pure-imperative-statements](../../issues/pure-imperative-statements.md), [question-mark-leaves-early](../../issues/question-mark-leaves-early.md), [guarded-to-option-adapter](../../issues/guarded-to-option-adapter.md). Loop invariants: [loop-invariant-in-source-k1](../../issues/loop-invariant-in-source-k1.md).
- `++`, `/`, `↑`, suffixes and decimals: [append-and-other-operators-k1](../../issues/append-and-other-operators-k1.md), [k1-math-notation](../../issues/k1-math-notation.md), [casting-standard](../../issues/casting-standard.md), [decimals-suffixes-and-word-patterns](../../issues/decimals-suffixes-and-word-patterns.md). `==` on one's own types: [decidable-equality-for-own-types](../../issues/decidable-equality-for-own-types.md). Methods: [names-into-namespaces](../../issues/names-into-namespaces.md), [methods-on-the-vector-type](../../issues/methods-on-the-vector-type.md).
- Fields and arguments by name: [named-and-partial-patterns](../../issues/named-and-partial-patterns.md), [named-argument-checking-context-loss](../../issues/named-argument-checking-context-loss.md). Infinite values, and functions without an end: [codata-means-inductive](../../issues/codata-means-inductive.md), [partial-functions-coinductive](../../issues/partial-functions-coinductive.md).

**3. Tactics**
- `omega` on `∨ ∧ ↔`, on division and on whole numbers: [omega-closes-arbitrary-goal-by-contradiction](../../issues/omega-closes-arbitrary-goal-by-contradiction.md), [omega-div-mod-goal-cost](../../issues/omega-div-mod-goal-cost.md), [omega-dark-grey-shadows](../../issues/omega-dark-grey-shadows.md), [bv-omega-definition-summaries](../../issues/bv-omega-definition-summaries.md).
- `simp` with its own laws and with conditions, and `rw` everywhere: [simp-tactic](../../issues/simp-tactic.md), [rewrite-every-instance](../../issues/rewrite-every-instance.md). One tactic to try first: [grind-port](../../issues/grind-port.md).
- Induction along a function, cases on a call, loops: [induct-through-result-matches](../../issues/induct-through-result-matches.md), [cases-on-hypothesis-tactic](../../issues/cases-on-hypothesis-tactic.md), [loop-and-invariant-tactics](../../issues/loop-and-invariant-tactics.md). Inequalities: [ring-for-any-class](../../issues/ring-for-any-class.md), [k1-ring-opaque-atoms](../../issues/k1-ring-opaque-atoms.md), [norm-num-float-values](../../issues/norm-num-float-values.md), [mono-failure-under-upcast-cost](../../issues/mono-failure-under-upcast-cost.md).
- Lists and sets, cases without loss of generality, theorems that a function respects `≈`, a counterexample after a failure: [sets-tactic](../../issues/sets-tactic.md), [wlog-tactic](../../issues/wlog-tactic.md), [setoid-auto-lifting](../../issues/setoid-auto-lifting.md), [heather-disprove](../../issues/heather-disprove.md).
- Teaching a tactic a new type or law, and writing tactics in Heather: [automation-lemma-registries](../../issues/automation-lemma-registries.md), [host-elaboration-interface](../../issues/host-elaboration-interface.md), [generators-in-the-language](../../issues/generators-in-the-language.md).

**4. The library**
- What a lookup gives, and that heaps, queues and graphs are right: [search-trees-and-maps-laws](../../issues/search-trees-and-maps-laws.md), [heaps-sequences-and-range-trees-laws](../../issues/heaps-sequences-and-range-trees-laws.md), [finite-maps-and-multisets](../../issues/finite-maps-and-multisets.md), [undo-and-explanation-laws](../../issues/undo-and-explanation-laws.md). Storage: [data-structures-stored-in-lists](../../issues/data-structures-stored-in-lists.md).
- The reals: [real-completeness-interfaces](../../issues/real-completeness-interfaces.md), [real-functions-and-derivatives](../../issues/real-functions-and-derivatives.md), [interval-log-and-reduction](../../issues/interval-log-and-reduction.md). Floats: [floating-point-formalization](../../issues/floating-point-formalization.md), [float-error-sharper-model](../../issues/float-error-sharper-model.md), [float-kahan-bound](../../issues/float-kahan-bound.md). Words: [bitvec-rotates-and-wide-ops](../../issues/bitvec-rotates-and-wide-ops.md).
- The everyday names without an import: [std-prelude-facade](../../issues/std-prelude-facade.md).

**5. Compiled programs**
- Calls, object files with several routines, a program with a `main`: [x86-calls-stack-frames](../../issues/x86-calls-stack-frames.md), [elf64-structured-image](../../issues/elf64-structured-image.md), [static-linux-programs](../../issues/static-linux-programs.md), [linux-syscall-trace-model](../../issues/linux-syscall-trace-model.md), [io-program-whole-theorem](../../issues/io-program-whole-theorem.md).
- Ownership, records in buffers, buffers that grow: [ownership-checker](../../issues/ownership-checker.md), [owned-packed-records-followups](../../issues/owned-packed-records-followups.md), [arena-handles-push-and-new-vec](../../issues/arena-handles-push-and-new-vec.md), [rt-several-written-spans](../../issues/rt-several-written-spans.md).
- Tables, signed words, the optimizer: [owned-table-after-routine](../../issues/owned-table-after-routine.md), [x86-idiv-signed-division](../../issues/x86-idiv-signed-division.md), [bytes-level-passes](../../issues/bytes-level-passes.md), [optimizer-rules-as-theorems](../../issues/optimizer-rules-as-theorems.md), [function-ir-divide-rows-remaining](../../issues/function-ir-divide-rows-remaining.md).
- What was compiled and proved with it: [sha2-compress-native](../../issues/sha2-compress-native.md), [regex-dfa-compiler](../../issues/regex-dfa-compiler.md), [heather-lexer-evaluated](../../issues/heather-lexer-evaluated.md), [self-lexer-linked](../../issues/self-lexer-linked.md), [compiled-data-structures](../../issues/compiled-data-structures.md), [native-constant-time](../../issues/native-constant-time.md).

**6. Trust**
- [heather-proof-export](../../issues/heather-proof-export.md), [export-ndjson-third-party-kernels](../../issues/export-ndjson-third-party-kernels.md), [core-kernel-bootstrap](../../issues/core-kernel-bootstrap.md), [kernel-model](../../issues/kernel-model.md), [definitional-inversion-domain-model](../../issues/definitional-inversion-domain-model.md). Tests of what must be refused: [failing-blocks-in-language](../../issues/failing-blocks-in-language.md), [refusals-without-a-test](../../issues/refusals-without-a-test.md).

**7. Everything around it**
- The nightly check, and what to test for a change: [sentinel-seed-follows-master](../../issues/sentinel-seed-follows-master.md), [testing-architecture](../../issues/testing-architecture.md), [perf-tracking-consistent-environment](../../issues/perf-tracking-consistent-environment.md). The cache: [module-interface-schema-hardening](../../issues/module-interface-schema-hardening.md), [early-cutoff-registry-and-order-granularity](../../issues/early-cutoff-registry-and-order-granularity.md).
- The book, examples, the web: [k1-book-revision](../../issues/k1-book-revision.md), [k1-legacy-examples-and-web](../../issues/k1-legacy-examples-and-web.md), [showcases-check-again](../../issues/showcases-check-again.md), [wasm-build](../../issues/wasm-build.md), [web-tutorial-worlds](../../issues/web-tutorial-worlds.md), [releases-to-download](../../issues/releases-to-download.md).

## Questions for Minus

**60. Should the arms of a `match` change the hypotheses without being asked?**

```heather
theorem pred_lt(n: Nat, h: 0 < n): n - 1 < n { match n { Zero => by omega, Succ(k) => by omega } }
```

Today `h` still speaks of `n` in each arm, so the first one fails, and one writes `match n generalizing (h)`. *Recommended:* yes, for every hypothesis that mentions the value. `generalizing` stays as a word that does nothing new.

**61. Does a map carry the proof that it is well formed?** (a) Yes, as a field: the laws need no premise, and nobody can build a broken map. (b) No: each law asks for `WBCached(o, t)`. *Recommended:* (a). The old library did it, and the laws for users get short. It has to be decided before thread 148 starts, since all trees and tries follow it.

**62. How does one write tactics and generators in Heather, and when?** Quoted code is gone by your decision. *Recommended:* an ordinary function that returns `Tac` of a term, or of a list of declarations. A small tactic of this kind already runs, and the kernel checks what comes out, so nothing new has to be trusted. First `omega(h)` in Rust, since it is small and wanted everywhere. Then let such a function see the hypotheses and take parameters (thread 149), with `sets` or `mono` as the first real one.

**63. Does the old theory of the K0 kernel come back?** It was 23 files with 1,773 theorems (`k0_domain_*`, `k0_lr_*`), among them that `A → B = C → D` gives `A = C`. Files that need it are still in `lib/c0` with nothing to supply it. The plan for the move says not to carry such proofs along. *Recommended:* don't port it. Prove these facts for K1's own rules, with the old model as a pattern, and delete what stands on nothing.

**64. Export to Lean soon, before the rest of the area?** *Recommended:* yes, Lean first. K1 is closer to Lean than the old kernel was, and an outside check is worth most just after a new kernel.

**65. What are the old examples and showcases for?** None of the 33 programs in `docs/showcase` checks, nor do many in `examples/`. *Recommended:* delete those that nobody brings back within the notation work, keep a list of what each one showed, and let the test run check the rest.

**66. May a file say that something must be refused?**

```heather
failing "only when both sides compute" { theorem wrong: 1 = 2 { Refl() } }
```

The old library had 1,428 such places, and today refusals can only be tested in Rust. *Recommended:* yes, after errors no longer stop a check (number 1 of the list).

**67. What does a program without an end mean?** There are two designs: (a) a tree of results, `CoTree<B>(E)`, which you agreed to on 2026-10-31. (b) `Run<S>`, which shows the state at each step, from the design for files and the terminal. They answer different questions. *Recommended:* `Run` for a `while` without `decreases`, such as a server, and `CoTree` for a `partial fn` that calls itself and returns a value. Until then `partial fn` is an error.

**68. Is interaction trees still a focus?** It is the third area and most of its milestones are done. What is left (`main` with files and arguments, a theorem about a whole program) is now part G of the compiler. *Recommended:* make it "steady", move the open work to `nc-programs`, and put mathematics third.

**69. May these four small ideas be closed?** `value |> prepare |> finish`, `Result<T, enum EOF | Unexpected(Char)>`, `type WellFormed(d: D) = …` for a function that returns a type, and `instance Default<Nat> ⟨0⟩`. *Recommended:* yes. Each saves a few characters, and nothing in the library waits for one.

Smaller questions are in the issues with the label `ask-minus`.

## Compared with the audit

The branch `audit/lost-in-cutover` lists 216 findings. Its authors read the code and ran nothing. We looked at each and tried most claims
about the language and the tactics.

| Answer | Findings |
| --- | --- |
| There was an issue already, or this review had filed one | 121 |
| Partly: an issue got what was missing, or only a part of the finding is true | 55 |
| New issue | 19 |
| Meant to go, by a decision that is written down | 18 |
| Not true today | 3 |

**What matters most in it**

- *No hole in the kernels was found.* X-04 feared that two variables of different types could be taken for equal. Nine false theorems, 16 hand-made kernel files and 2,300 random pairs were all refused or judged rightly by both kernels. A test for it is on the branch of the kernel review.
- *The number of lost theorems overstates the loss.* "53 data structures have stubs instead of proofs": of 80 old public theorems drawn at random, 46 are gone. 26 are there, renamed or short to prove, 3 belonged to a much simpler structure now, and 5 were internal.
- *One finding is worse than it says.* X-07 reports a missing test for `priv`. In fact private instances and operators reach the files that import them.
- *Some things work that it calls lost.* Named goals (`?up := p;`), `^`, `∑` and `|x| <= e` for any class, `rw` in any goal, tactics written in Heather in a small way, `generate` for types with parameters.
- *Some losses it blames on the move were decided:* `split_all`, `meta fn`, `evidence`, quoted code.
- Many findings about refusals (X-06, X-09, X-11, X-12, X-14) turned out to be missing tests: what we tried is refused correctly ([refusals-without-a-test](../../issues/refusals-without-a-test.md)).

## Proposals for the queue

`work/queue.toml` wasn't touched.

- `function-ir` can move from the inbox to done: the new compiler has its own design, and `native-way-down` goes on from there.
- `native-way-down` and `native-object-files` are in no list. They fit "Native programming", at the top.
- The finished entries `owned-generics` and `shared-lowering` speak of code that was removed.
- "Proof experience" and "Mathematics" could follow the list above: errors first, then cases and recursion, then `omega`. Division and
  the reals come before the other mathematics.

## Notes for other sessions

- `docs/native/compiler-design.md` §9 says that the word `rule` doesn't exist in K1. The parser takes it, and nothing reads it.
- `docs/library/surface-plan.md` links the closed issue `list-literal-left-of-append`. Its successor is `append-and-other-operators-k1`.
- The roadmap has new milestones `nc-*` that follow parts A to H of the compiler design. The order of the areas is unchanged.

## New issues

| Issue | Title |
| --- | --- |
| [append-and-other-operators-k1](../../issues/append-and-other-operators-k1.md) | Give ++, ⊓ and ⊔ a meaning |
| [axioms-behind-a-theorem](../../issues/axioms-behind-a-theorem.md) | Which axioms does this theorem rest on? |
| [cache-lines-touched](../../issues/cache-lines-touched.md) | Prove how many cache lines a routine touches |
| [check-a-snippet](../../issues/check-a-snippet.md) | Check a line of Heather without making a file |
| [check-one-declaration](../../issues/check-one-declaration.md) | Check one theorem of a file |
| [check-reports-every-error](../../issues/check-reports-every-error.md) | heather check stops at the first error |
| [check-worker-threads](../../issues/check-worker-threads.md) | Say how many threads a check may use |
| [class-members-written-as-functions](../../issues/class-members-written-as-functions.md) | Write the operations of a class with fn |
| [codata-means-inductive](../../issues/codata-means-inductive.md) | codata is accepted and declares an inductive type |
| [coinductive-tree-types](../../issues/coinductive-tree-types.md) | Infinite trees as small as their results, and a tail that is the tail |
| [command-line-small-gaps](../../issues/command-line-small-gaps.md) | Small things the command line refuses |
| [compiled-data-structures](../../issues/compiled-data-structures.md) | Library data structures as proved machine code |
| [data-structures-stored-in-lists](../../issues/data-structures-stored-in-lists.md) | Give the ring buffer, bit set, hash tables and indexed heap their storage back |
| [decidable-equality-for-own-types](../../issues/decidable-equality-for-own-types.md) | Compare values of your own type with == after generate decidable_eq |
| [decide-uses-decide-instances](../../issues/decide-uses-decide-instances.md) | by decide finds the test that if finds |
| [decimals-suffixes-and-word-patterns](../../issues/decimals-suffixes-and-word-patterns.md) | Decimals, 7u8, and number patterns on words |
| [declarations-in-any-order](../../issues/declarations-in-any-order.md) | Use a declaration before it is written, and files that import each other |
| [decreases-on-theorems](../../issues/decreases-on-theorems.md) | Let a theorem call itself on something smaller, with `decreases` |
| [def-without-a-type](../../issues/def-without-a-type.md) | A constant whose type is found from its value |
| [difference-in-a-type-mismatch](../../issues/difference-in-a-type-mismatch.md) | Point out where two types differ, and why they should be equal |
| [docs-links-and-commands](../../issues/docs-links-and-commands.md) | Links and commands in the documents are not checked |
| [forms-that-are-read-and-ignored](../../issues/forms-that-are-read-and-ignored.md) | Forms that are accepted and mean nothing |
| [function-calls-itself-by-full-name](../../issues/function-calls-itself-by-full-name.md) | A function can't call itself by its full name or with a dot |
| [heaps-sequences-and-range-trees-laws](../../issues/heaps-sequences-and-range-trees-laws.md) | Heaps, queues and range trees with their laws |
| [heather-eval](../../issues/heather-eval.md) | Evaluate an expression and see its value |
| [heather-verify](../../issues/heather-verify.md) | heather verify: check a project again, trusting only the small kernel |
| [import-with-another-name](../../issues/import-with-another-name.md) | Import a module under a short name |
| [json-diagnostics](../../issues/json-diagnostics.md) | Errors that a program can read |
| [k1-expr-debug-limit](../../issues/k1-expr-debug-limit.md) | Printing a kernel term for debugging can fill the memory |
| [loop-and-invariant-tactics](../../issues/loop-and-invariant-tactics.md) | Prove that a step keeps an invariant, and that a loop does |
| [machine-code-speed-tools](../../issues/machine-code-speed-tools.md) | Measure how fast compiled code is, and see why |
| [measures-found-again](../../issues/measures-found-again.md) | Find why a recursion ends without `decreases` |
| [messages-that-dont-say-what-is-wrong](../../issues/messages-that-dont-say-what-is-wrong.md) | Messages that don't say what is wrong |
| [mrec-laws-up-to-taus](../../issues/mrec-laws-up-to-taus.md) | Laws of recursive interaction trees up to silent steps: rec_cong, mrec_iter and rewriting along ≈ |
| [named-and-partial-patterns](../../issues/named-and-partial-patterns.md) | Name the fields in a pattern, or leave some out |
| [one-arm-for-several-cases](../../issues/one-arm-for-several-cases.md) | One arm of a `match` for several cases, and an arm with a test |
| [partial-fn-means-fn](../../issues/partial-fn-means-fn.md) | partial fn is accepted and means fn, and six other words do nothing |
| [private-instances-reach-importers](../../issues/private-instances-reach-importers.md) | A private instance is used by files that import the module |
| [programs-that-build-code](../../issues/programs-that-build-code.md) | Let Heather programs build and inspect Heather code |
| [question-mark-leaves-early](../../issues/question-mark-leaves-early.md) | e? leaves the function with None or Err, and let x <- o works for Option |
| [record-update-proves-the-rest](../../issues/record-update-proves-the-rest.md) | Update a struct and prove its laws once for all fields |
| [refusals-without-a-test](../../issues/refusals-without-a-test.md) | Refusals that only the old test suite checked |
| [releases-to-download](../../issues/releases-to-download.md) | Releases that can be downloaded |
| [search-trees-and-maps-laws](../../issues/search-trees-and-maps-laws.md) | Search trees, tries and hash tables with their lookup laws |
| [self-on-a-later-parameter](../../issues/self-on-a-later-parameter.md) | `self` on a later parameter is ignored, and `x.f(a)` calls something else |
| [sets-tactic](../../issues/sets-tactic.md) | sets: prove which elements a list or set has |
| [showcases-check-again](../../issues/showcases-check-again.md) | The showcase files check again |
| [small-kernel-names-what-it-skips](../../issues/small-kernel-names-what-it-skips.md) | Name the declarations that the small kernel cannot finish |
| [statement-ifs-in-a-row-run-out-of-fuel](../../issues/statement-ifs-in-a-row-run-out-of-fuel.md) | A dozen `if` statements in a row run out of steps |
| [static-linux-programs](../../issues/static-linux-programs.md) | Build a Heather program with a main into a file that runs on Linux |
| [suite-and-ci-miss-files](../../issues/suite-and-ci-miss-files.md) | Changes that the test run and CI don't look at |
| [supremum-of-a-continuous-function](../../issues/supremum-of-a-continuous-function.md) | A continuous function on [a, b] is bounded and has a supremum |
| [test-a-recursive-statement](../../issues/test-a-recursive-statement.md) | Make a test for a statement that is defined by recursion |
| [tests-that-lose-their-fact](../../issues/tests-that-lose-their-fact.md) | An if without a name hides its test, and one on a Bool breaks decreases |
| [undo-and-explanation-laws](../../issues/undo-and-explanation-laws.md) | Undo, explanations and stale keys proved right |
| [unnamed-fields-and-big-records](../../issues/unnamed-fields-and-big-records.md) | Constructor fields without names, records with more than 64 fields, `Point(1, 2)` |
| [utf8-check-and-edit-distance](../../issues/utf8-check-and-edit-distance.md) | Bring back the proved UTF-8 check and edit distance |
| [wlog-tactic](../../issues/wlog-tactic.md) | wlog: prove a symmetric claim for one order only |

## Every loss, by area

- **language** (63): [append-and-other-operators-k1](../../issues/append-and-other-operators-k1.md), [casting-standard](../../issues/casting-standard.md), [class-members-written-as-functions](../../issues/class-members-written-as-functions.md), [codata-means-inductive](../../issues/codata-means-inductive.md), [collection-literal-spread](../../issues/collection-literal-spread.md), [decidable-equality-for-own-types](../../issues/decidable-equality-for-own-types.md), [decimals-suffixes-and-word-patterns](../../issues/decimals-suffixes-and-word-patterns.md), [declarations-in-any-order](../../issues/declarations-in-any-order.md), [decreases-on-theorems](../../issues/decreases-on-theorems.md), [def-without-a-type](../../issues/def-without-a-type.md), [definition-branch-equations](../../issues/definition-branch-equations.md), [diagnostic-source-syntax-highlighting](../../issues/diagnostic-source-syntax-highlighting.md), [difference-in-a-type-mismatch](../../issues/difference-in-a-type-mismatch.md), [effects-uniqueness-surface](../../issues/effects-uniqueness-surface.md), [fn-recursion-means-the-function](../../issues/fn-recursion-means-the-function.md), [forms-that-are-read-and-ignored](../../issues/forms-that-are-read-and-ignored.md), [function-calls-itself-by-full-name](../../issues/function-calls-itself-by-full-name.md), [guarded-to-option-adapter](../../issues/guarded-to-option-adapter.md), [have-destructuring](../../issues/have-destructuring.md), [implicit-logical-assumptions](../../issues/implicit-logical-assumptions.md), [import-with-another-name](../../issues/import-with-another-name.md), [indexed-families](../../issues/indexed-families.md), [inner-column-diagnostic-span](../../issues/inner-column-diagnostic-span.md), [k1-math-notation](../../issues/k1-math-notation.md), [k1-open-goals](../../issues/k1-open-goals.md), [lint-roadmap](../../issues/lint-roadmap.md), [loop-invariant-in-source-k1](../../issues/loop-invariant-in-source-k1.md), [lsp-from-the-meta-layer](../../issues/lsp-from-the-meta-layer.md), [match-arm-equation-k1](../../issues/match-arm-equation-k1.md), [match-eqbind-generalizes-passed-hypotheses](../../issues/match-eqbind-generalizes-passed-hypotheses.md), [measures-found-again](../../issues/measures-found-again.md), [merged-constraint-class-identity](../../issues/merged-constraint-class-identity.md), [methods-on-the-vector-type](../../issues/methods-on-the-vector-type.md), [mutual-recursion-measure-synthesis](../../issues/mutual-recursion-measure-synthesis.md), [named-and-partial-patterns](../../issues/named-and-partial-patterns.md), [named-argument-checking-context-loss](../../issues/named-argument-checking-context-loss.md), [names-into-namespaces](../../issues/names-into-namespaces.md), [nested-inductives-container-fields](../../issues/nested-inductives-container-fields.md), [one-algebra-hierarchy](../../issues/one-algebra-hierarchy.md), [one-spelling-pass](../../issues/one-spelling-pass.md), [operation-indexed-classes](../../issues/operation-indexed-classes.md), [partial-fn-means-fn](../../issues/partial-fn-means-fn.md), [partial-functions-coinductive](../../issues/partial-functions-coinductive.md), [positivity-evidence](../../issues/positivity-evidence.md), [private-instances-reach-importers](../../issues/private-instances-reach-importers.md), [programs-that-build-code](../../issues/programs-that-build-code.md), [proof-worlds](../../issues/proof-worlds.md), [proofs-from-the-context](../../issues/proofs-from-the-context.md), [pure-imperative-statements](../../issues/pure-imperative-statements.md), [question-mark-leaves-early](../../issues/question-mark-leaves-early.md), [record-update-indexed-records](../../issues/record-update-indexed-records.md), [record-update-proves-the-rest](../../issues/record-update-proves-the-rest.md), [recursion-meaning-check](../../issues/recursion-meaning-check.md), [self-on-a-later-parameter](../../issues/self-on-a-later-parameter.md), [std-prelude-facade](../../issues/std-prelude-facade.md), [stdlib-doc-comment-audit](../../issues/stdlib-doc-comment-audit.md), [strict-conditions](../../issues/strict-conditions.md), [test-a-recursive-statement](../../issues/test-a-recursive-statement.md), [type-owned-namespaces](../../issues/type-owned-namespaces.md), [unnamed-fields-and-big-records](../../issues/unnamed-fields-and-big-records.md), [view-class-and-syntax](../../issues/view-class-and-syntax.md), [web-tutorial-worlds](../../issues/web-tutorial-worlds.md), [when-proof-conditional-option](../../issues/when-proof-conditional-option.md)
- **heather-in-heather** (52): [arena-handles-push-and-new-vec](../../issues/arena-handles-push-and-new-vec.md), [arm64-hol-observation-replay](../../issues/arm64-hol-observation-replay.md), [bitvec-rotates-and-wide-ops](../../issues/bitvec-rotates-and-wide-ops.md), [bytes-level-branchless-select](../../issues/bytes-level-branchless-select.md), [bytes-level-copy-and-halfwords](../../issues/bytes-level-copy-and-halfwords.md), [bytes-level-language](../../issues/bytes-level-language.md), [bytes-level-out-of-room](../../issues/bytes-level-out-of-room.md), [bytes-level-passes](../../issues/bytes-level-passes.md), [cache-lines-touched](../../issues/cache-lines-touched.md), [compile-typeclass-design](../../issues/compile-typeclass-design.md), [compiled-data-structures](../../issues/compiled-data-structures.md), [datarepr-separation](../../issues/datarepr-separation.md), [elf64-structured-image](../../issues/elf64-structured-image.md), [facts-on-demand](../../issues/facts-on-demand.md), [foreign-binary-contracts](../../issues/foreign-binary-contracts.md), [function-ir-divide-rows-remaining](../../issues/function-ir-divide-rows-remaining.md), [function-ir-values-in-kept-registers](../../issues/function-ir-values-in-kept-registers.md), [generators-in-the-language](../../issues/generators-in-the-language.md), [heather-lexer-evaluated](../../issues/heather-lexer-evaluated.md), [io-program-whole-theorem](../../issues/io-program-whole-theorem.md), [isa-checked-peephole-rules](../../issues/isa-checked-peephole-rules.md), [kernel-model](../../issues/kernel-model.md), [layout-first-order-description](../../issues/layout-first-order-description.md), [lexical-grammar-as-data](../../issues/lexical-grammar-as-data.md), [linux-syscall-trace-model](../../issues/linux-syscall-trace-model.md), [machine-code-speed-tools](../../issues/machine-code-speed-tools.md), [native-constant-time](../../issues/native-constant-time.md), [native-differential-harness](../../issues/native-differential-harness.md), [native-proven-formatting-api](../../issues/native-proven-formatting-api.md), [optimizer-rules-as-theorems](../../issues/optimizer-rules-as-theorems.md), [owned-behavioral-proof-ergonomics](../../issues/owned-behavioral-proof-ergonomics.md), [owned-div-rem-and-stack-arrays](../../issues/owned-div-rem-and-stack-arrays.md), [owned-packed-records-followups](../../issues/owned-packed-records-followups.md), [owned-table-after-routine](../../issues/owned-table-after-routine.md), [ownership-checker](../../issues/ownership-checker.md), [ownership-soundness-oracle](../../issues/ownership-soundness-oracle.md), [regex-dfa-compiler](../../issues/regex-dfa-compiler.md), [return-tuple-follow-ups](../../issues/return-tuple-follow-ups.md), [rotate-idiom-pass](../../issues/rotate-idiom-pass.md), [rt-several-written-spans](../../issues/rt-several-written-spans.md), [runtime-erased-field-answers](../../issues/runtime-erased-field-answers.md), [self-lexer-linked](../../issues/self-lexer-linked.md), [sequence-parser-source](../../issues/sequence-parser-source.md), [sha2-compress-native](../../issues/sha2-compress-native.md), [sha2-specification](../../issues/sha2-specification.md), [static-linux-programs](../../issues/static-linux-programs.md), [string-char-spec-types](../../issues/string-char-spec-types.md), [utf8-check-and-edit-distance](../../issues/utf8-check-and-edit-distance.md), [verified-lowering-instruction-coverage](../../issues/verified-lowering-instruction-coverage.md), [x86-calls-stack-frames](../../issues/x86-calls-stack-frames.md), [x86-idiv-signed-division](../../issues/x86-idiv-signed-division.md), [x86-narrow-and-rotate-forms](../../issues/x86-narrow-and-rotate-forms.md)
- **infrastructure** (29): [axioms-behind-a-theorem](../../issues/axioms-behind-a-theorem.md), [check-a-snippet](../../issues/check-a-snippet.md), [check-one-declaration](../../issues/check-one-declaration.md), [check-reports-every-error](../../issues/check-reports-every-error.md), [check-worker-threads](../../issues/check-worker-threads.md), [cli-frontend-redesign](../../issues/cli-frontend-redesign.md), [command-line-small-gaps](../../issues/command-line-small-gaps.md), [declaration-slice-replay](../../issues/declaration-slice-replay.md), [docs-links-and-commands](../../issues/docs-links-and-commands.md), [early-cutoff-registry-and-order-granularity](../../issues/early-cutoff-registry-and-order-granularity.md), [failing-blocks-in-language](../../issues/failing-blocks-in-language.md), [heather-eval](../../issues/heather-eval.md), [heather-verify](../../issues/heather-verify.md), [json-diagnostics](../../issues/json-diagnostics.md), [k1-book-revision](../../issues/k1-book-revision.md), [k1-legacy-examples-and-web](../../issues/k1-legacy-examples-and-web.md), [k1-legacy-scripts](../../issues/k1-legacy-scripts.md), [limits-flag](../../issues/limits-flag.md), [module-interface-schema-hardening](../../issues/module-interface-schema-hardening.md), [perf-tracking-consistent-environment](../../issues/perf-tracking-consistent-environment.md), [refusals-without-a-test](../../issues/refusals-without-a-test.md), [releases-to-download](../../issues/releases-to-download.md), [semantic-cache-lifecycle](../../issues/semantic-cache-lifecycle.md), [sentinel-seed-follows-master](../../issues/sentinel-seed-follows-master.md), [showcases-check-again](../../issues/showcases-check-again.md), [suite-and-ci-miss-files](../../issues/suite-and-ci-miss-files.md), [testing-architecture](../../issues/testing-architecture.md), [tree-sitter-grammar-drift](../../issues/tree-sitter-grammar-drift.md), [wasm-build](../../issues/wasm-build.md)
- **mathematics** (24): [apartness-structures](../../issues/apartness-structures.md), [carrier-respects-as-rewrite-evidence](../../issues/carrier-respects-as-rewrite-evidence.md), [data-structures-stored-in-lists](../../issues/data-structures-stored-in-lists.md), [definitional-inversion-domain-model](../../issues/definitional-inversion-domain-model.md), [exp-box-narrowing](../../issues/exp-box-narrowing.md), [finite-maps-and-multisets](../../issues/finite-maps-and-multisets.md), [float-conformance-vectors](../../issues/float-conformance-vectors.md), [float-double-rounding](../../issues/float-double-rounding.md), [float-error-sharper-model](../../issues/float-error-sharper-model.md), [float-kahan-bound](../../issues/float-kahan-bound.md), [float-stochastic-rounding](../../issues/float-stochastic-rounding.md), [float-veltkamp-subnormal](../../issues/float-veltkamp-subnormal.md), [floating-point-formalization](../../issues/floating-point-formalization.md), [formal-power-series](../../issues/formal-power-series.md), [heaps-sequences-and-range-trees-laws](../../issues/heaps-sequences-and-range-trees-laws.md), [held-endpoint-decider](../../issues/held-endpoint-decider.md), [interval-evaluation-budget](../../issues/interval-evaluation-budget.md), [interval-log-and-reduction](../../issues/interval-log-and-reduction.md), [real-completeness-interfaces](../../issues/real-completeness-interfaces.md), [real-functions-and-derivatives](../../issues/real-functions-and-derivatives.md), [search-trees-and-maps-laws](../../issues/search-trees-and-maps-laws.md), [supremum-of-a-continuous-function](../../issues/supremum-of-a-continuous-function.md), [undo-and-explanation-laws](../../issues/undo-and-explanation-laws.md), [well-founded-order-combinators](../../issues/well-founded-order-combinators.md)
- **tactics** (24): [automation-lemma-registries](../../issues/automation-lemma-registries.md), [bv-omega-definition-summaries](../../issues/bv-omega-definition-summaries.md), [cases-on-hypothesis-tactic](../../issues/cases-on-hypothesis-tactic.md), [cast-carrier-reader](../../issues/cast-carrier-reader.md), [decide-uses-decide-instances](../../issues/decide-uses-decide-instances.md), [eutt-tactics](../../issues/eutt-tactics.md), [grind-port](../../issues/grind-port.md), [heather-disprove](../../issues/heather-disprove.md), [host-elaboration-interface](../../issues/host-elaboration-interface.md), [induct-through-result-matches](../../issues/induct-through-result-matches.md), [k1-ring-opaque-atoms](../../issues/k1-ring-opaque-atoms.md), [loop-and-invariant-tactics](../../issues/loop-and-invariant-tactics.md), [mono-failure-under-upcast-cost](../../issues/mono-failure-under-upcast-cost.md), [norm-num-float-values](../../issues/norm-num-float-values.md), [omega-closes-arbitrary-goal-by-contradiction](../../issues/omega-closes-arbitrary-goal-by-contradiction.md), [omega-dark-grey-shadows](../../issues/omega-dark-grey-shadows.md), [omega-div-mod-goal-cost](../../issues/omega-div-mod-goal-cost.md), [omega-property-testing](../../issues/omega-property-testing.md), [rewrite-every-instance](../../issues/rewrite-every-instance.md), [ring-for-any-class](../../issues/ring-for-any-class.md), [setoid-auto-lifting](../../issues/setoid-auto-lifting.md), [sets-tactic](../../issues/sets-tactic.md), [simp-tactic](../../issues/simp-tactic.md), [wlog-tactic](../../issues/wlog-tactic.md)
- **kernel** (4): [coinductive-tree-types](../../issues/coinductive-tree-types.md), [core-kernel-bootstrap](../../issues/core-kernel-bootstrap.md), [k1-expr-debug-limit](../../issues/k1-expr-debug-limit.md), [kernel-soundness-review](../../issues/kernel-soundness-review.md)
- **interaction-trees** (2): [codata-up-to-friends-round-2](../../issues/codata-up-to-friends-round-2.md), [mrec-laws-up-to-taus](../../issues/mrec-laws-up-to-taus.md)
- **heather-in-lean-coq** (2): [export-ndjson-third-party-kernels](../../issues/export-ndjson-third-party-kernels.md), [heather-proof-export](../../issues/heather-proof-export.md)

## Every issue that was open at the start

**M** means that it needs a decision by Minus, and **L** that it describes a loss.

| Issue | Decision | Reason | Evidence |
| --- | --- | --- | --- |
| [agent-skills-pack](../../issues/agent-skills-pack.md) | rewrite | Still wanted; the tactics and commands it lists have changed |  |
| [ai-facing-tooling](../../issues/ai-facing-tooling.md) | rewrite | The direction stands; now five messages of today and what each should say. |  |
| [analysis-vertical-slice](../../issues/analysis-vertical-slice.md) | keep | Never written and still wanted; the text doesn't depend on deleted code. |  |
| [annotated-let-eq-inside-lambda-parens](../../issues/annotated-let-eq-inside-lambda-parens.md) | close: done | An `=` in the type of a `let` or `have` inside a lambda in parentheses is read as an equation. | Tried on 2026-12-24 with the current checker: the example checks. Parser: crates/syntax-v2/src/parser.rs |
| [apartness-structures](../../issues/apartness-structures.md) | rewrite **L** | The generic apartness theory of ordered_field.hthr was lost. |  |
| [area-notes-and-roadmap-map](../../issues/area-notes-and-roadmap-map.md) | close: can't come up | The notes in work/ and the queue took this place: Minus's priorities, the state of each piece of work, and what to do next. The roadmap says where each area stands | work/queue.toml, work/README.md, scripts/issue queue; docs/roadmap.md 'Where it stands' |
| [arena-handles-push-and-new-vec](../../issues/arena-handles-push-and-new-vec.md) | rewrite **L** | The arena and its growing vectors are gone from compiled code; growth is step 6 of the ownership design |  |
| [arena-runtime-generation](../../issues/arena-runtime-generation.md) | merge into [arena-handles-push-and-new-vec](../../issues/arena-handles-push-and-new-vec.md) | The count in a handle is a line of the target |  |
| [argument-type-reduction-after-partial-inference](../../issues/argument-type-reduction-after-partial-inference.md) | close: done | Its shape checks today | Program checked 2026-12-24: `si(h)` with `h: look(Some(k)) = Some(v)`, where the left value is found only after unfolding `look` and the right one is visible |
| [arith-default-reelaborates-atoms](../../issues/arith-default-reelaborates-atoms.md) | close: done | Atoms are kernel terms now, so a default can't start again inside omega's own search. | crates/k1-omega/src/solver.rs and crates/k1-omega/src/replay.rs work on kernel terms and never elaborate source |
| [arithmetic-definition-opaque-at-open-arguments](../../issues/arithmetic-definition-opaque-at-open-arguments.md) | close: done | omega opens a one-line definition at unknown arguments; the other two parts were about the old kernel's comparison. | crates/k1-omega/src/lib.rs; I ran: fn dist(a, b: Nat) → Nat { (b + 4 - a) % 4 } theorem t(a, b: Nat): dist(a, b) < 4 { by omega } and it checks |
| [arm64-hol-observation-replay](../../issues/arm64-hol-observation-replay.md) | rewrite **L** | The ARM model no longer loads and was never compared with a processor |  |
| [asm-landing-both-ways](../../issues/asm-landing-both-ways.md) | close: done | The new layout has one theorem for jumps forward and back | lib/native/machine/place.hthr (place_joined) and lib/native/machine/laid.hthr (laid_runs) |
| [asymptotic-relations](../../issues/asymptotic-relations.md) | rewrite | Never written and still wanted; names and paths updated. |  |
| [automation-lemma-registries](../../issues/automation-lemma-registries.md) | rewrite **L** | Works for omega, rw and grind; simp's is ignored, unknown words pass, mono and norm_num have none. |  |
| [backend-target-interface](../../issues/backend-target-interface.md) | rewrite | Same need, for the way down in lib/native |  |
| [big-operator-semantics](../../issues/big-operator-semantics.md) | rewrite | Finite folds exist, the notation is k1-math-notation; the open design questions stay here |  |
| [binary-encoding-trait](../../issues/binary-encoding-trait.md) | merge into [codec-round-trips](../../issues/codec-round-trips.md) | The contract for writing records as bytes is the same need |  |
| [bind-in-non-tail-match-arms](../../issues/bind-in-non-tail-match-arms.md) | rewrite | Still refused; shown with an example and the form that works |  |
| [bitvec-proof-normal-form-without-twice](../../issues/bitvec-proof-normal-form-without-twice.md) | close: done | toNat is written ih + ih, and omega has no special case for a doubling function | lib/std/data/bitvec/core.hthr, toNat; lib/std/data/bitvec/nat.hthr |
| [bitvec-rotates-and-wide-ops](../../issues/bitvec-rotates-and-wide-ops.md) | rewrite **L** | Rotates, swap and counts exist; laws for changing width, wide products and carries are missing |  |
| [bitvec-width-generic-decision](../../issues/bitvec-width-generic-decision.md) | rewrite | Open widths are still refused; now in today's names and with a small example. |  |
| [bitvector-fold-eagerness-at-demand-driven-consumers](../../issues/bitvector-fold-eagerness-at-demand-driven-consumers.md) | close: can't come up | Decided for the new kernel: all bits of a word are worked out together, with the reason and the risk written down | docs/kernel/k1-fast-kernel-design.md §5, "What changed for words" |
| [bitvector-literal-entry-cost](../../issues/bitvector-literal-entry-cost.md) | rewrite | The kernel is fast on word literals now, but by ground counts up to them and overflows the stack |  |
| [bookkeeping-auto-merge](../../issues/bookkeeping-auto-merge.md) | close: can't come up | The coordinating session tests and merges branches, issue changes included, so a separate path without review isn't wanted | Minus's way of working since 2026-12-23: one coordinating session merges tested branches; docs/agent-policy.md no longer has the section on bookkeeping |
| [borel-laplace-summation](../../issues/borel-laplace-summation.md) | rewrite | Never written and still wanted; names and paths updated. |  |
| [build-children-replay-their-imports](../../issues/build-children-replay-their-imports.md) | close: done | One process checks the whole library, and imports are loaded once and by need | crates/k1-modules/src/schedule.rs (threads, no child processes); scripts/test checks lib/std, lib/native, lib/k1 and lib/x86 in one run; perf/history.jsonl: std cold 30 s of CPU on many cores, 17 s on one |
| [build-planner-tactic-cycle](../../issues/build-planner-tactic-cycle.md) | close: can't come up | Modules that import each other are refused, and there is no separate planner | crates/k1-modules/src/files.rs reports import cycle: a -> b -> a (tried); crates/k1-modules/src/schedule.rs orders the modules |
| [bundled-library-cold-check-past-the-rail](../../issues/bundled-library-cold-check-past-the-rail.md) | close: done | Its proof is deleted; what was left, seeing one declaration's growth, is built | perf/README.md: scripts/perf diff shows which modules and declarations moved since master, scripts/perf why explains one. That nobody is told by itself is perf-tracking-consistent-environment |
| [bv-decide-goal-shapes](../../issues/bv-decide-goal-shapes.md) | rewrite | Signed words work today; products, Nat times and records of words are still refused. |  |
| [bv-decide-literal-cost](../../issues/bv-decide-literal-cost.md) | rewrite | The numbers were of two checkers; now the limit of today and the ideas that are left. |  |
| [bv-decide-multiplication-split](../../issues/bv-decide-multiplication-split.md) | merge into [bv-decide-goal-shapes](../../issues/bv-decide-goal-shapes.md) | Same need: algebra first, bits after. ring works on words now, which was the missing piece. |  |
| [bv-decide-small-kernel-replay](../../issues/bv-decide-small-kernel-replay.md) | keep | True today: the small kernel has no packed words and stops at its nesting limit. |  |
| [bv-omega-check-cost](../../issues/bv-omega-check-cost.md) | merge into [omega-performance-telemetry](../../issues/omega-performance-telemetry.md) | bv_omega and its probe files are gone; its lessons and cases go into the cost issue. |  |
| [bv-omega-definition-summaries](../../issues/bv-omega-definition-summaries.md) | rewrite **L** | omega doesn't open functions on words and prints a false counterexample; bv_omega did. |  |
| [bv-omega-word-arithmetic-modulo](../../issues/bv-omega-word-arithmetic-modulo.md) | merge into [bv-omega-definition-summaries](../../issues/bv-omega-definition-summaries.md) | Same tactic, same kind of goal: masks and subtractions that borrow. |  |
| [bytes-level-branchless-select](../../issues/bytes-level-branchless-select.md) | rewrite **L** | An if always becomes a jump today; the old compiler could use setb and cmov |  |
| [bytes-level-copy-and-halfwords](../../issues/bytes-level-copy-and-halfwords.md) | rewrite **L** | Bytes can only be read and written one at a time today; the old compiler joined them |  |
| [bytes-level-join-leaves](../../issues/bytes-level-join-leaves.md) | close: done | Code can jump to any label around it, so what follows a branch is there once | lib/native/code.hthr, block and jump; docs/native/compiler-design.md §6. return and break in the source are in pure-imperative-statements |
| [bytes-level-language](../../issues/bytes-level-language.md) | rewrite **L** | The design wants the same for allocators and tagged pointers; the old language for it is gone |  |
| [bytes-level-lowering](../../issues/bytes-level-lowering.md) | close: done | Loads and stores of a buffer are compiled by one theorem for every program; calls are another issue | lib/native/machine/compiled.hthr, compiled_right; lib/native/examples/machine.hthr, memcpy_compiles; calls: x86-calls-stack-frames |
| [bytes-level-lowering-recursion](../../issues/bytes-level-lowering-recursion.md) | merge into [bytes-level-out-of-room](../../issues/bytes-level-out-of-room.md) | The same need: room by the depth of the calls |  |
| [bytes-level-out-of-room](../../issues/bytes-level-out-of-room.md) | rewrite **L** | Recursion isn't compiled today; the need for a stated stack and a clean stop is the same |  |
| [bytes-level-passes](../../issues/bytes-level-passes.md) | rewrite **L** | The optimizer isn't built; what the old one found, and what it missed, is the test list for the new one |  |
| [bytes-level-translation](../../issues/bytes-level-translation.md) | close: can't come up | It translated programs from one old intermediate language to the other; there is one language now | docs/native/compiler-design.md §2 and §18: two intermediate languages are left behind |
| [c-backend-multiplication-and-memory](../../issues/c-backend-multiplication-and-memory.md) | merge into [no-c-in-the-build](../../issues/no-c-in-the-build.md) | Both limits are the C backend's, which goes away |  |
| [c0-high-hoare-vcgen-tactic](../../issues/c0-high-hoare-vcgen-tactic.md) | merge into [core-kernel-bootstrap](../../issues/core-kernel-bootstrap.md) | The language C0 and its logic are gone; whether they come back is decided there |  |
| [cache-verdicts-omit-check-settings](../../issues/cache-verdicts-omit-check-settings.md) | merge into [module-interface-schema-hardening](../../issues/module-interface-schema-hardening.md) | The settings it names are gone; the rule is in the target |  |
| [call-contract-tracks](../../issues/call-contract-tracks.md) | merge into [bytes-level-out-of-room](../../issues/bytes-level-out-of-room.md) | Its claim, the right answer or the one stop, is the theorem wanted there |  |
| [call-contract-whole-program](../../issues/call-contract-whole-program.md) | merge into [static-linux-programs](../../issues/static-linux-programs.md) | The theorem about a whole program is part of that issue |  |
| [call-system-diagrams](../../issues/call-system-diagrams.md) | rewrite | Call systems and labelled diagrams were ported; the diagram that joins them is still missing |  |
| [carrier-division-through-class](../../issues/carrier-division-through-class.md) | merge into [k1-math-notation](../../issues/k1-math-notation.md) | The one division over a field replaces the copies at each number type. |  |
| [carrier-parametricity](../../issues/carrier-parametricity.md) | merge into [certified-parametricity](../../issues/certified-parametricity.md) | Its first customer; use 1 and 2 of the new text. |  |
| [carrier-respects-as-rewrite-evidence](../../issues/carrier-respects-as-rewrite-evidence.md) | rewrite **L** | rw along ≈ came back for a class K, but not for the rationals. |  |
| [case-algebra-definitions](../../issues/case-algebra-definitions.md) | rewrite | Only an idea; says what can be written by hand today |  |
| [case-split-reaches-arguments-of-stuck-calls](../../issues/case-split-reaches-arguments-of-stuck-calls.md) | close: done | ground reaches a call that is an argument of another call. | crates/elab-v2-arena/src/tactics/ground.rs; I ran the issue's pick example (k <= pick(n, a, a) ⊢ k <= a) with by ground(pick) and it checks |
| [cases-on-hypothesis-tactic](../../issues/cases-on-hypothesis-tactic.md) | rewrite **L** | cases h and invert h are gone; ground covers the simple half and fails on recursive pipelines. |  |
| [cast-carrier-reader](../../issues/cast-carrier-reader.md) | rewrite **L** | The cast tactics are gone; the need waits for the arrow of casting-standard. |  |
| [cast-from-at-class-carrier](../../issues/cast-from-at-class-carrier.md) | merge into [cast-carrier-reader](../../issues/cast-carrier-reader.md) | Same tactic, for a class; it is point 2 of the new text. |  |
| [casting-standard](../../issues/casting-standard.md) | rewrite **L** | ↑ is gone, and the design that Minus decided still stands |  |
| [certificates-as-terms](../../issues/certificates-as-terms.md) | close: done | No tactic prints source and reads it again: omega, ring, linarith, grind and rw all build kernel terms. | crates/k1-omega/src/replay.rs, crates/k1-tactics/src/live.rs; a search for a call of the source parser in both crates and in crates/elab-v2-arena/src finds only number literals |
| [certified-expansions](../../issues/certified-expansions.md) | rewrite | Never written and still wanted; names and paths updated. |  |
| [certified-parametricity](../../issues/certified-parametricity.md) | rewrite | K1 has no code observation, so the old reason changed; the need is alive, first for effects. |  |
| [certifying-arithmetic-proof-automation](../../issues/certifying-arithmetic-proof-automation.md) | close: done | Its first customer, the carry theorem, is in the library and short; omega, bv_decide and ground do such steps. | lib/std/data/bitvec/bits.hthr (toNat_add_bits, carry_digit, carry_weight_step by omega); lib/std/tactic/bv_decide.hthr |
| [chained-dot-ambiguity-reported-as-unbound](../../issues/chained-dot-ambiguity-reported-as-unbound.md) | close: done | A name that two modules have is reported as ambiguous, also as the receiver of a further call. | Tried on 2026-12-24 with the current checker: with two modules that both define `Bx::touches`, the message names both. Names section of crates/k1-modules/README.md |
| [chatgpt-codex-syntax-highlighting](../../issues/chatgpt-codex-syntax-highlighting.md) | rewrite | Still a question worth an hour; its links pointed to merged issues |  |
| [class-alias-roles](../../issues/class-alias-roles.md) | merge into [operation-indexed-classes](../../issues/operation-indexed-classes.md) | The same question, how to tell two structures of one kind apart. |  |
| [class-bounds-copy-the-file](../../issues/class-bounds-copy-the-file.md) | keep | still true: `expand_bounds` calls `to_mut` |  |
| [class-carrier-as-term](../../issues/class-carrier-as-term.md) | close: done | A class field can name the type it is about, also inside a term. | Tried on 2026-12-24 with the current checker: a class with such a field and a generic use of it checks. crates/elab-v2-arena/src/bounds.rs |
| [class-carrier-division-gaps](../../issues/class-carrier-division-gaps.md) | merge into [positivity-evidence](../../issues/positivity-evidence.md) | Division for classes is k1-math-notation; finding the sign of a divisor is part of the target |  |
| [class-default-operators](../../issues/class-default-operators.md) | close: done | A class gives its fields symbols, as in `add as +`, and every bound on the class has them. | lib/std/algebra/ring/classes.hthr, class Add; docs/language/class-notation-design.md. Symbols that no class can take yet, such as `⊓`, are in [[append-and-other-operators-k1]] |
| [class-inherited-field-implementations](../../issues/class-inherited-field-implementations.md) | rewrite | the need is alive: a child class can not give a field of its parent |  |
| [class-ops-prop-vs-bool](../../issues/class-ops-prop-vs-bool.md) | rewrite | Settled: relations are propositions with a test beside them. What is left is filter and the like |  |
| [class-theorems-implicit-points](../../issues/class-theorems-implicit-points.md) | close: done | The points of the order and ring laws are implicit, so a proof is `K.lt_trans(h, g)`. | lib/std/algebra/ordered_ring.hthr; Tried on 2026-12-24 with the current checker: the call checks without points |
| [cli-frontend-redesign](../../issues/cli-frontend-redesign.md) | rewrite **L** | Most of the redesign went with the old command; what is still missing |  |
| [closed-interval-compact-sublocale](../../issues/closed-interval-compact-sublocale.md) | rewrite | Never written and still wanted; names and paths updated. |  |
| [cloud-bench-bands-out-of-range](../../issues/cloud-bench-bands-out-of-range.md) | close: can't come up | There are no stored bands to settle | perf/README.md, What is measured and Seconds or instructions: slopes count steps, which don't depend on the machine; crates/k1-bench/src/lib.rs |
| [codata-run-refused-by-kernel](../../issues/codata-run-refused-by-kernel.md) | close: done | Both programs of the issue check | Run on 2026-12-24 with the checker of 469b9d7ac: the example of the issue, and look(n, run(b, s)) = look(n, run(b, s)) by Refl(). Coinductive types are in crates/k1/src/nominal.rs |
| [codata-up-to-friends-round-2](../../issues/codata-up-to-friends-round-2.md) | rewrite **L** | Corecursive functions with constructors and self-calls are gone; stated for coinductive and corec |  |
| [code-payload-sharing](../../issues/code-payload-sharing.md) | close: can't come up | K1 has no quoted code inside terms | docs/kernel/k1-spec.md §2. Metaprograms are issues/generators-in-the-language.md |
| [code-variable-analysis-api](../../issues/code-variable-analysis-api.md) | merge into [generators-in-the-language](../../issues/generators-in-the-language.md) | K1 has no code layers; the lesson is for whatever takes code apart next |  |
| [codec-round-trips](../../issues/codec-round-trips.md) | rewrite | Each format still proves its own round trip; two issues on binary records become part of it |  |
| [coitree-rec-program-bridge](../../issues/coitree-rec-program-bridge.md) | rewrite | Still unproved; paths and names brought up to today |  |
| [collection-literal-class-per-step-cost](../../issues/collection-literal-class-per-step-cost.md) | close: can't come up | The prelude class is gone, and there is no prelude that every file pays for | crates/k1-corpus/tests/growth.tsv has "list literal" with linear cost |
| [collection-literal-fixits](../../issues/collection-literal-fixits.md) | merge into [lint-roadmap](../../issues/lint-roadmap.md) | A fix for `Cons(1, Cons(2, Nil))` is in its table. |  |
| [collection-literal-resolution-per-literal](../../issues/collection-literal-resolution-per-literal.md) | merge into [collection-literal-spread](../../issues/collection-literal-spread.md) | A list literal needs no class today; the lesson about cost is kept there. |  |
| [collection-literal-spread](../../issues/collection-literal-spread.md) | rewrite **L** | tail spread in expressions works; list patterns and literals at other types are gone |  |
| [compile-typeclass-design](../../issues/compile-typeclass-design.md) | rewrite **L** | Calls find a registered Native(f) today; a value with the bytes, generic code and versions are missing |  |
| [compile-x86-address-space-margin](../../issues/compile-x86-address-space-margin.md) | close: can't come up | The command is gone, and the new compiler's checks stay far below the limit | Checking the examples of lib/native/machine under scripts/capped mapped 2.9 GiB of the 8 when the time limit ended it; docs/native/compiler-design.md §12 has the limit that matters now |
| [congruence-by-anti-unification](../../issues/congruence-by-anti-unification.md) | close: done | The function no longer has to be written: rw(h), grind and ground find it. | crates/k1-tactics/src/rw.rs; I ran: f(a) = f(b) { by rw(h) } and f(a, c) = f(b, d) { by grind } from a = b, c = d, both check |
| [constraint-index-binder-introduction](../../issues/constraint-index-binder-introduction.md) | merge into [operation-indexed-classes](../../issues/operation-indexed-classes.md) | A symbol for the operation a class takes is a detail of that |  |
| [constructor-conditions](../../issues/constructor-conditions.md) | rewrite | Open research idea; small corrections for K1 |  |
| [constructor-equations-in-context](../../issues/constructor-equations-in-context.md) | close: done | ground closes a clash and uses Some(x) = Some(c) as x = c without being told. | crates/elab-v2-arena/src/tactics/ground.rs; I ran: Some(x) = Some(c), P(x) ⊢ P(c) and None = Some(c) ⊢ any goal, both by ground() |
| [constructor-hidden-by-function](../../issues/constructor-hidden-by-function.md) | keep | still true; it had no area |  |
| [constructor-pattern-depends-on-loaded-modules](../../issues/constructor-pattern-depends-on-loaded-modules.md) | keep | about today's elaborator |  |
| [constructors-shadow-functions](../../issues/constructors-shadow-functions.md) | keep | still true, tried again |  |
| [consumer-proof-resources](../../issues/consumer-proof-resources.md) | merge into [grind-port](../../issues/grind-port.md) | The proofs and tactics it measured are gone; the shape that blew up is kept as a case. |  |
| [context-program-denotational-equivalence](../../issues/context-program-denotational-equivalence.md) | close: can't come up | Repeated constructors as programs are gone: a number is a count and a rest, and two of them compare directly | crates/k1-arena/src/nat.rs, docs/kernel/k1-fast-kernel-design.md §4 |
| [contract-put-of-a-piece-injected](../../issues/contract-put-of-a-piece-injected.md) | close: can't come up | A lemma of the deleted bytes level over the old x86 contract | docs/language/ownership-k1-design.md §8: placement is dropped; docs/native/compiler-design.md §18 |
| [conversion-callee-unfolded-before-the-meet](../../issues/conversion-callee-unfolded-before-the-meet.md) | close: done | Definitions unfold one at a time, the newest first, so the two sides meet at a shared call; four reads of two calls each compare at once | crates/k1-arena/src/calls.rs, docs/kernel/k1-fast-kernel-design.md §7; run on 2026-12-24 |
| [conversion-closed-pairs-across-gates](../../issues/conversion-closed-pairs-across-gates.md) | close: can't come up | The large types were encodings; a declared type is a name now and compares by it | docs/kernel/k1-spec.md §3, docs/kernel/k1-fast-kernel-design.md §7 |
| [conversion-fuel-failure-says-where](../../issues/conversion-fuel-failure-says-where.md) | rewrite | The message names the limit now, but still not where the steps went |  |
| [conversion-neutral-dag-syntax-memo](../../issues/conversion-neutral-dag-syntax-memo.md) | close: done | The same program, two separate copies of 10 to 320 stuck matches that share their argument, checks in flat time | Run on 2026-12-24; docs/kernel/k1-fast-kernel-design.md §6 and §7 |
| [conversion-proof-compared-at-computed-type](../../issues/conversion-proof-compared-at-computed-type.md) | close: done | Two unknown proofs of a proposition that takes 1,000 steps to compute compare at once under a call | crates/k1-arena/src/calls.rs, docs/kernel/k1-fast-kernel-design.md §7; run on 2026-12-24 |
| [conversion-respelled-world-compares-reflection](../../issues/conversion-respelled-world-compares-reflection.md) | close: done | Arguments are compared before unfolding: a list literal of 40 to 640 numbers beside a respelled argument costs the same | crates/k1-arena/src/calls.rs, docs/kernel/k1-fast-kernel-design.md §7; run on 2026-12-24 |
| [conversion-walk-over-two-environments](../../issues/conversion-walk-over-two-environments.md) | close: can't come up | The walk over syntax is gone; the kernel compares values with shared, delayed arguments | docs/kernel/k1-fast-kernel-design.md §6 and §7. Shared matches and struct updates of growing size cost the same (run on 2026-12-24) |
| [convoyed-window-vs-written-motive](../../issues/convoyed-window-vs-written-motive.md) | close: done | Cannot happen in this form: recursion on a deeper part goes through patterns | Program checked 2026-12-24: `Succ(Succ(l)) => half(l) + 1` checks; a second `match` on `k` is refused, which fn-recursion-means-the-function owns |
| [core-kernel-bootstrap](../../issues/core-kernel-bootstrap.md) | rewrite **M** **L** | Most proofs of K0.5 and the export to K0 are gone; says what is missing and what to decide first |  |
| [corec-match-on-index-term-inline-sig](../../issues/corec-match-on-index-term-inline-sig.md) | merge into [codata-up-to-friends-round-2](../../issues/codata-up-to-friends-round-2.md) | One case of corecursive functions, which are all gone |  |
| [cost-aware-semantics](../../issues/cost-aware-semantics.md) | rewrite | Still an open question; shortened and tied to today's machine views |  |
| [cov-window-term-size](../../issues/cov-window-term-size.md) | close: can't come up | There is no window of past values any more | crates/elab-v2-arena/README.md: recursion uses the kernel recursor. Patterns 20 deep take the same time as patterns 5 deep (measured 2026-12-24) |
| [cs-grind-ends-into](../../issues/cs-grind-ends-into.md) | close: done | The example passes with by ground(). | crates/elab-v2-arena/src/tactics/ground.rs; I ran the issue's ends_into (two ors, u64 and Nat) with by ground() and it checks |
| [dataflow-checked-fixpoints](../../issues/dataflow-checked-fixpoints.md) | rewrite | The new optimizer forgets facts at a loop head; the region framework is gone |  |
| [datarepr-guarded-images](../../issues/datarepr-guarded-images.md) | merge into [datarepr-separation](../../issues/datarepr-separation.md) | Constructors with a condition are in the target |  |
| [datarepr-separation](../../issues/datarepr-separation.md) | rewrite **L** | Representations chosen by the user existed (datarepr) and don't today; what Minus settled is kept |  |
| [datarepr-value-parameter-telescope](../../issues/datarepr-value-parameter-telescope.md) | merge into [datarepr-separation](../../issues/datarepr-separation.md) | One representation for a family is in the target |  |
| [datatype-container-algebras](../../issues/datatype-container-algebras.md) | rewrite | Lists and trees are done and check today; the general theory was never written |  |
| [decidable-if-through-defined-branch](../../issues/decidable-if-through-defined-branch.md) | merge into [match-arm-equation-k1](../../issues/match-arm-equation-k1.md) | The bound of `max` by `if h: a <= b` is its third example |  |
| [decidable-relations-and-comparison](../../issues/decidable-relations-and-comparison.md) | rewrite | Four classes still answer one question; example with lists added |  |
| [decide-at-dependent-function-carrier](../../issues/decide-at-dependent-function-carrier.md) | close: done | The theorem of its "done when" checks | Program checked 2026-12-24: `theorem t(): ∀ b: Bool, (b \|\| !b) = true { by decide }` |
| [decl-attempt-lifecycle](../../issues/decl-attempt-lifecycle.md) | close: can't come up | The attempt state with its hand-kept resets doesn't exist | crates/elab-v2-arena/src/solve.rs, Arena: the arena is reset for each declaration; a restart copies the Module as it was between two declarations (crates/k1-modules/README.md, Incremental builds) |
| [declaration-slice-replay](../../issues/declaration-slice-replay.md) | rewrite **L** | Every edit checks the whole file again; the old one replayed what hadn't changed |  |
| [declarations-restart-for-imports](../../issues/declarations-restart-for-imports.md) | keep | Written for today, measured on 2026-12-23 |  |
| [decorated-relation-symbols](../../issues/decorated-relation-symbols.md) | merge into [notation-extensibility](../../issues/notation-extensibility.md) | Symbols with a small mark are a row of its table |  |
| [decreases-call-inside-function-argument](../../issues/decreases-call-inside-function-argument.md) | keep | Still true, with an example of today |  |
| [decreases-generalizes-fixed-parameters](../../issues/decreases-generalizes-fixed-parameters.md) | close: done | Recursion by `decreases` has one equation, and proofs use only that | Program checked 2026-12-24: `up(xs, n, i, acc)` with fixed `xs` and `n`: `rw(up_eq(xs, n, i, acc)); Condition::taken(h)` proves its step. There is no `ext` or `rec` that quantifies the fixed ones; crates/elab-v2-arena/src/decreases.rs |
| [decreases-no-companions-ending-arm-store](../../issues/decreases-no-companions-ending-arm-store.md) | close: done | The function gets its equation now | Program checked 2026-12-24: `late(t: &mut Tally, i: Nat) → Nat decreases 8 - i` with the store in the ending branch; `late_eq(t, i)` states the body with `t with { total = i }` |
| [default-inhabited-nonempty](../../issues/default-inhabited-nonempty.md) | keep | Only Default exists, in lib/std/algebra/algebra.hthr; the two other steps are still wanted |  |
| [default-kernel-failure-reported-at-declaration](../../issues/default-kernel-failure-reported-at-declaration.md) | merge into [messages-that-dont-say-what-is-wrong](../../issues/messages-that-dont-say-what-is-wrong.md) | It has a row there. |  |
| [defaulted-parameter-recursion-and-overapplication](../../issues/defaulted-parameter-recursion-and-overapplication.md) | close: done | A recursive call can name or leave out the defaulted argument | Program checked 2026-12-24: `f(rest, k := k)`, `f(rest)`, `f(xs)(3)`. `f(xs, 3)` is refused with a type error at the 3 |
| [deferred-gate-transitive-rollback](../../issues/deferred-gate-transitive-rollback.md) | close: can't come up | No declaration is committed before its proof's verdict and then taken back | crates/k1-modules/README.md, Several threads on one module: threads agree at the end, or one thread checks the module again. Nothing is published before that |
| [definition-branch-equations](../../issues/definition-branch-equations.md) | rewrite **L** | f::True and the others are gone; today the branch is written out |  |
| [definitional-inversion-domain-model](../../issues/definitional-inversion-domain-model.md) | rewrite **L** | It was finished for K0 in Heather and is gone; restated with what is still here |  |
| [demand-instance-transparent-head](../../issues/demand-instance-transparent-head.md) | close: done | Tried: if 0 < n finds its decision, evaluates, and the second run is a hit | fn f(n: Nat) -> Nat { if 0 < n { 1 } else { 0 } } with f(3) = 1 by Refl() checks with std::core and std::num; crates/k1-modules/src/lazy.rs loads instances by need |
| [demand-replay-retries](../../issues/demand-replay-retries.md) | merge into [declaration-slice-replay](../../issues/declaration-slice-replay.md) | Its driver is gone; what it measured is kept in the target |  |
| [dependency-policy](../../issues/dependency-policy.md) | rewrite | The rule stands; the facts were about the old crates |  |
| [dependency-requests](../../issues/dependency-requests.md) | close: can't come up | degraded-by and slowed-by were dropped on 2026-12-23. A blocked issue names the other one in blocked-by, which the tracker reads and checks | docs/agent-policy.md section 2; scripts/issue check reports an unknown name in blocked-by, scripts/issue show lists both directions |
| [dependent-field-injectivity](../../issues/dependent-field-injectivity.md) | merge into [grind-port](../../issues/grind-port.md) | The fields of equal constructors, for a field whose type depends on another |  |
| [dependent-relational-transport](../../issues/dependent-relational-transport.md) | merge into [relational-transfer-core](../../issues/relational-transfer-core.md) | Types that depend on a value are one item of the target |  |
| [derive-binary-encoding](../../issues/derive-binary-encoding.md) | merge into [codec-round-trips](../../issues/codec-round-trips.md) | Generating a record's codec from its fields is one item of the target |  |
| [derive-fintype-for-enums](../../issues/derive-fintype-for-enums.md) | rewrite | Still by hand; restated for K1's class and generators. |  |
| [diagnostic-numeral-parameterized-carriers](../../issues/diagnostic-numeral-parameterized-carriers.md) | close: done | A number at a word type is printed as a number. | Tried on 2026-12-24 with the current checker: for `x: u8` the goal says `x == 3`. crates/elab-v2-arena/src/print.rs |
| [diagnostic-source-syntax-highlighting](../../issues/diagnostic-source-syntax-highlighting.md) | rewrite **L** | Errors have no colour at all today; the old ones had some |  |
| [differential-structures](../../issues/differential-structures.md) | rewrite | Never written and still wanted; names and paths updated. |  |
| [discarded-bind-result-lint](../../issues/discarded-bind-result-lint.md) | merge into [lint-roadmap](../../issues/lint-roadmap.md) | An answer thrown away is in its table. |  |
| [display-literal-pair-projection](../../issues/display-literal-pair-projection.md) | close: done | A field of a written pair is printed, and reads back. | Tried on 2026-12-24 with the current checker: the goal says `((s, u): Pair<Nat, Nat>).fst`. The way that codata had indices is gone. crates/elab-v2-arena/src/print.rs |
| [display-targs-under-binder-ellipsis](../../issues/display-targs-under-binder-ellipsis.md) | close: done | A type under a binder is printed in full. | Tried on 2026-12-24 with the current checker: the goal prints `(a: A) -> Both<P(a), R>`. crates/elab-v2-arena/src/print.rs |
| [early-cutoff-registry-and-order-granularity](../../issues/early-cutoff-registry-and-order-granularity.md) | rewrite **L** | Tried: one new theorem in a module rechecks everything that imports it |  |
| [effect-independence](../../issues/effect-independence.md) | rewrite | Never built; still wanted by the optimizer, now stated for today's library |  |
| [effect-interfaces-over-carriers](../../issues/effect-interfaces-over-carriers.md) | merge into [effects-uniqueness-surface](../../issues/effects-uniqueness-surface.md) | The agreed design has interfaces as classes; the library of them is step 1 of the target |  |
| [effects-uniqueness-surface](../../issues/effects-uniqueness-surface.md) | rewrite **L** | Compiled programs that read and print existed; today the agreed design is only a sketch |  |
| [egraph-scaling-structures](../../issues/egraph-scaling-structures.md) | merge into [grind-port](../../issues/grind-port.md) | An engine detail of the same tactic; the graph library isn't used by any tactic now. |  |
| [egraph-setoid-path-algebra](../../issues/egraph-setoid-path-algebra.md) | rewrite | Neither ground nor grind joins values along ≈; restated with an example. |  |
| [elab-emits-normal-form-of-matched-type-argument](../../issues/elab-emits-normal-form-of-matched-type-argument.md) | close: can't come up | Terms keep the types as written; the growth it measured is gone | crates/elab-v2-arena/src/nominal.rs. Measured 2026-12-24: 1 to 6 layers of the combinator of the issue take 0.3 to 0.6 s with no growth per layer |
| [elab-unifier-completeness](../../issues/elab-unifier-completeness.md) | close: done | Its three parts are built | crates/elab-v2-arena/README.md: equations that cannot be solved yet are kept and tried again, pattern solutions with an occurs check, and levels are inferred. `idd(3)` and `idd(Nat)` check in one file |
| [elab-whnf-copies-straight-continuations](../../issues/elab-whnf-copies-straight-continuations.md) | close: can't come up | The copying reducer isn't in the new elaborator, and straight code costs in proportion to its length | docs/native/compiler-design.md §11: 0.79, 1.56 and 3.11 million steps for 32, 64 and 128 instructions |
| [elab-whnf-stuck-on-children-binder](../../issues/elab-whnf-stuck-on-children-binder.md) | close: can't come up | Recursion has no hidden binder of children any more | docs/kernel/k1-spec.md: recursors compute on constructors; induction hypotheses are ordinary names written `with (ih)` |
| [elabcode-abstraction-layer](../../issues/elabcode-abstraction-layer.md) | merge into [host-elaboration-interface](../../issues/host-elaboration-interface.md) | Same aim: tactics work on a simple view of a term. K1's Expr with handles is that view. |  |
| [elaboration-cost-overview-2026-11-18](../../issues/elaboration-cost-overview-2026-11-18.md) | close: done | Its aim, benchmarks that show which part to improve, exists for the new checker | crates/k1-bench/src/lib.rs has a program per construct with its slope; perf/README.md, What is measured; perf/history.jsonl: std cold takes 30 s of CPU where the old library took 1,667 |
| [elaborator-canonical-type-spelling](../../issues/elaborator-canonical-type-spelling.md) | close: can't come up | A type has one spelling now: a constant applied to its arguments | docs/kernel/k1-spec.md: inductive types are constants, so the three spellings cannot meet; how types are printed is crates/elab-v2-arena/src/plainer.rs |
| [elaborator-edit-recompiles-shared-vec-unit](../../issues/elaborator-edit-recompiles-shared-vec-unit.md) | merge into [kernel-edit-rebuild-cost](../../issues/kernel-edit-rebuild-cost.md) | The same cost in the other crate; its cause is explained in the target |  |
| [elaborator-glued-evaluation](../../issues/elaborator-glued-evaluation.md) | close: can't come up | The new elaborator has no second evaluator to unite with | crates/elab-v2-arena/README.md: one head reduction, with a limit, on arena terms, and closed values go to the kernel (crates/elab-v2-arena/src/ask.rs) |
| [elaborator-literal-tuple-against-conjunction-cost](../../issues/elaborator-literal-tuple-against-conjunction-cost.md) | close: done | A tuple of 200 proofs against 200 joined claims checks at once; the slow path is gone. | I ran theorem t(a0, …, a199: Nat): a0 = a0 ∧ … ∧ a199 = a199 { ⟨Refl(), …, Refl()⟩ } with crates/k1-cli: it checks in a small part of a second |
| [element-of-element-bound-k1](../../issues/element-of-element-bound-k1.md) | keep | Tried again: same message |  |
| [elf-touched-runs-exact](../../issues/elf-touched-runs-exact.md) | merge into [linux-syscall-trace-model](../../issues/linux-syscall-trace-model.md) | Part of the theorem about a process, for the old model |  |
| [elf64-structured-image](../../issues/elf64-structured-image.md) | rewrite **L** | Object files exist since 2026-12-24; what they lack: several routines, tables, Rust |  |
| [elf64-typed-flags](../../issues/elf64-typed-flags.md) | merge into [elf64-structured-image](../../issues/elf64-structured-image.md) | Part of the same file format, and in the new text |  |
| [emission-walker-residual-sites](../../issues/emission-walker-residual-sites.md) | close: can't come up | There is no walk that respells types before they are written | crates/elab-v2-arena/src/nominal.rs builds kernel terms directly; named inductive types need no respelling (docs/kernel/k1-spec.md) |
| [emit-ty-rewalks-normalized-type](../../issues/emit-ty-rewalks-normalized-type.md) | close: can't come up | There is no walk that respells types before they are written | crates/elab-v2-arena/src/nominal.rs builds kernel terms directly; constructors nested 200 deep take the same time as 25 (2026-12-24) |
| [emitted-code-claims-without-positions](../../issues/emitted-code-claims-without-positions.md) | close: can't come up | Its wish came true in another form: a claim is about the flow of blocks, and one theorem places them all | docs/native/compiler-design.md §10: lib/native/machine/flow.hthr, Ends; lib/native/machine/laid.hthr, laid_runs |
| [empty-inductive-displays-as-false](../../issues/empty-inductive-displays-as-false.md) | close: done | A type of one's own without constructors is printed by its own name. | Tried on 2026-12-24 with the current checker: with `inductive Never {}`, the goal says `Never`. crates/elab-v2-arena/src/print.rs |
| [enabling-area-directions](../../issues/enabling-area-directions.md) | rewrite **M** | Still a decision for Minus. The candidates are new, for today's checker |  |
| [env-lookup-depth](../../issues/env-lookup-depth.md) | close: done | A body with 200 and with 800 lets in a row checks in the same time, and the growth test watches this | crates/k1-corpus/tests/growth.tsv, "lets in a row" (200, 400 and 800); run on 2026-12-24 |
| [equality-orientation-ergonomics](../../issues/equality-orientation-ergonomics.md) | merge into [special-forms-as-declarations](../../issues/special-forms-as-declarations.md) | It gives `sym(h)` its short form, which is most of this |  |
| [euler-lipschitz-ode](../../issues/euler-lipschitz-ode.md) | rewrite | Never written and still wanted; names and paths updated. |  |
| [eutt-rewrite-iteration-evidence](../../issues/eutt-rewrite-iteration-evidence.md) | merge into [eutt-tactics](../../issues/eutt-tactics.md) | Same feature: the rules for loops and for the reading of a world. |  |
| [eutt-tactics](../../issues/eutt-tactics.md) | rewrite **L** | Rewriting along Eutt existed and is gone; the rest was never built. One issue for both. |  |
| [eval-ignores-expectations](../../issues/eval-ignores-expectations.md) | merge into [heather-eval](../../issues/heather-eval.md) | eval itself is gone; its return is that issue. |  |
| [eval-prints-ofnat-list-out-of-fuel](../../issues/eval-prints-ofnat-list-out-of-fuel.md) | merge into [heather-eval](../../issues/heather-eval.md) | The command is gone; the lesson about sharing is kept |  |
| [eval-proof-returning-decisions-stall](../../issues/eval-proof-returning-decisions-stall.md) | rewrite | heather eval is gone, but nat_le_dec answering no still runs out of steps in the kernel |  |
| [execution-environment-differences](../../issues/execution-environment-differences.md) | rewrite | Alive; the scripts are new and the measurements are kept |  |
| [exp-box-narrowing](../../issues/exp-box-narrowing.md) | rewrite **L** | The old total exp and its gap theorem were lost; log's half was never written. |  |
| [export-checks-theorem](../../issues/export-checks-theorem.md) | rewrite | The old intermediate language is gone; the statement is wanted for K1's rules |  |
| [export-codata-m](../../issues/export-codata-m.md) | merge into [heather-proof-export](../../issues/heather-proof-export.md) | One of the open points of export, listed there |  |
| [export-ndjson-third-party-kernels](../../issues/export-ndjson-third-party-kernels.md) | rewrite **L** | It worked for what the exporter covered; restated as the step after export is back |  |
| [export-typed-translation](../../issues/export-typed-translation.md) | merge into [heather-proof-export](../../issues/heather-proof-export.md) | Its results and what was left are in the one export issue |  |
| [fact-graph-proofs](../../issues/fact-graph-proofs.md) | rewrite | The issue was empty; now says the idea, what exists by now and what to try first. |  |
| [facts-on-demand](../../issues/facts-on-demand.md) | rewrite **L** | The new design has the same plan, and nothing of it is built |  |
| [failing-blocks-in-language](../../issues/failing-blocks-in-language.md) | rewrite **L** | Files could state expected refusals; today only Rust tests can |  |
| [false-elim-by-omega-universe](../../issues/false-elim-by-omega-universe.md) | close: done | The exact shape is in the library today and checks | lib/native/examples/shapes.hthr, `tested_twice`: `false_elim(by omega)` in the impossible branch |
| [feature-implicit-module-dependencies](../../issues/feature-implicit-module-dependencies.md) | rewrite | the case with pair, int and omega is gone; other missing imports still give odd messages |  |
| [field-arithmetic-language](../../issues/field-arithmetic-language.md) | rewrite | Alive; now a small language on top of the one compiler |  |
| [field-prints-gate-after-lowering-round](../../issues/field-prints-gate-after-lowering-round.md) | close: can't come up | One theorem's cost in the deleted ELF proof, never looked at | docs/native/compiler-design.md §12, the bytes in the file: object files are to be written and proved anew; perf/README.md: scripts/perf why explains a slow declaration today |
| [finite-linear-algebra](../../issues/finite-linear-algebra.md) | keep | Never written and still wanted; the text doesn't depend on deleted code. |  |
| [finite-maps-and-multisets](../../issues/finite-maps-and-multisets.md) | rewrite **L** | Order-free folds exist; the factor laws and the tables were lost, bags and a map class never built |  |
| [finite-probability](../../issues/finite-probability.md) | keep | Never written and still wanted; the text doesn't depend on deleted code. |  |
| [finite-set-client-design](../../issues/finite-set-client-design.md) | merge into [finite-set-enumeration-and-folds](../../issues/finite-set-enumeration-and-folds.md) | The client was built (the class FiniteSets and two implementations are in lib/std/data/set); what is left is in the target |  |
| [finite-set-element-relations](../../issues/finite-set-element-relations.md) | merge into [finite-set-enumeration-and-folds](../../issues/finite-set-enumeration-and-folds.md) | Elements with their own equality are one section of the target |  |
| [finite-set-enumeration-and-folds](../../issues/finite-set-enumeration-and-folds.md) | rewrite | Sets exist with two implementations; counting, sums and own element equality don't; three issues become one |  |
| [finite-trapping-stack](../../issues/finite-trapping-stack.md) | merge into [state-location-and-frame-kit](../../issues/state-location-and-frame-kit.md) | BoundedList is built; the stack held in memory is an item of the target |  |
| [first-class-indexed-structures](../../issues/first-class-indexed-structures.md) | rewrite | A record does it today (checked); the question whether the language should help stays |  |
| [float-block-scaled-formats](../../issues/float-block-scaled-formats.md) | rewrite | Never written and still wanted; names and paths updated. |  |
| [float-conformance-vectors](../../issues/float-conformance-vectors.md) | rewrite **L** | The check worked in the old library; its last step calls commands that are gone. |  |
| [float-datum-equality](../../issues/float-datum-equality.md) | rewrite | Still open; the functions moved and have new names. |  |
| [float-double-rounding](../../issues/float-double-rounding.md) | rewrite **L** | The theorems about round to odd that it assumes were lost. |  |
| [float-error-sharper-model](../../issues/float-error-sharper-model.md) | rewrite **L** | The whole error model it wanted to sharpen was lost. |  |
| [float-exception-flags](../../issues/float-exception-flags.md) | rewrite | The flags are still wanted; the model that computes them is now lib/x86. |  |
| [float-extract-scalar](../../issues/float-extract-scalar.md) | rewrite | Never written and still wanted; names and paths updated. |  |
| [float-ieee-interchange-encoding](../../issues/float-ieee-interchange-encoding.md) | rewrite | Nobody wrote it; the x86 model it should meet is a different one now. |  |
| [float-kahan-bound](../../issues/float-kahan-bound.md) | rewrite **L** | The pieces it builds on (sum error, Kahan's step) were lost too. |  |
| [float-model-rounding-rounds-to](../../issues/float-model-rounding-rounds-to.md) | merge into [float-ops-agree-with-sse-model](../../issues/float-ops-agree-with-sse-model.md) | The generated Sequent model it analyses is gone; its proof plan is now the first half of the bridge issue. |  |
| [float-nan-payloads](../../issues/float-nan-payloads.md) | rewrite | The proposal stands; the rule for processors is now in lib/x86. |  |
| [float-ops-agree-with-sse-model](../../issues/float-ops-agree-with-sse-model.md) | rewrite | The generated model it cites is deleted; the new x86 model has checked float arithmetic, still unconnected to the library. |  |
| [float-ops-evaluate-at-binary64](../../issues/float-ops-evaluate-at-binary64.md) | close: done | Closed binary64 add, mul, div and sqrt check by Refl() in under two seconds, also with operands 2^2000 apart; that they are correctly rounded is floating-point-formalization | lib/std/float/round/at.hthr (round_at, round_sum, round_quot), used by lib/std/float/arith.hthr |
| [float-p3109-sqrt-elementary](../../issues/float-p3109-sqrt-elementary.md) | rewrite | Never written and still wanted; names and paths updated. |  |
| [float-printer-round-trip](../../issues/float-printer-round-trip.md) | rewrite | The reader is proved, no printer exists; paths brought up to date |  |
| [float-stochastic-rounding](../../issues/float-stochastic-rounding.md) | rewrite **L** | The functions came back without the theorems about their results. |  |
| [float-unsigned-subtype](../../issues/float-unsigned-subtype.md) | rewrite | Still open; the functions moved and have new names. |  |
| [float-veltkamp-subnormal](../../issues/float-veltkamp-subnormal.md) | rewrite **L** | The normal case it builds on was lost as well. |  |
| [floating-point-formalization](../../issues/floating-point-formalization.md) | rewrite **L** | The operations are back as functions, but their correctness theorems are not. |  |
| [fmt-not-enforced-decision](../../issues/fmt-not-enforced-decision.md) | close: done | The decision is written down as a rule | CLAUDE.md §1: Never run cargo fmt, the Rust code is intentionally not formatted by rustfmt |
| [fmt-type-starting-with-a-block](../../issues/fmt-type-starting-with-a-block.md) | keep | still true, tried again |  |
| [fn-recursion-means-the-function](../../issues/fn-recursion-means-the-function.md) | rewrite **L** | A recursive call can silently mean a library function of the same name |  |
| [foreign-binary-contracts](../../issues/foreign-binary-contracts.md) | rewrite **L** | lift-obj and audit-obj are gone; the new x86 model is a better base |  |
| [formal-power-series](../../issues/formal-power-series.md) | rewrite **L** | Most of the first round is ported; lists the few theorems that were lost and what was never written. |  |
| [formatter-indentation](../../issues/formatter-indentation.md) | close: done | `heather fmt` indents each line by depth and keeps the line breaks. | crates/syntax-v2/src/fmt.rs, function `indentation`. What is left of the formatter is [[formatter-keeps-line-breaks]] and [[fmt-type-starting-with-a-block]] |
| [formatter-keeps-line-breaks](../../issues/formatter-keeps-line-breaks.md) | keep | two points are left |  |
| [found-proof-over-let-bound-read](../../issues/found-proof-over-let-bound-read.md) | close: done | A bound is found through a let that names a read | lib/native/examples/buffers.hthr; tried `let a = xs[i]; let b = a; if b == 3 { xs[i] }` |
| [front-end-sugar](../../issues/front-end-sugar.md) | close: can't come up | A list of what the surface language should cover, all of it built or replaced by later plans. | docs/library/surface-plan.md and docs/style-guide.md list the notation of today and what is missing |
| [frontend-bench-smoke-split-two-runs](../../issues/frontend-bench-smoke-split-two-runs.md) | close: can't come up | The bench and its comparison of two runs are deleted | crates/trace/src/lib.rs takes the phases and the total from one run; perf/README.md, What is measured |
| [frontend-large-proof-composition-cost](../../issues/frontend-large-proof-composition-cost.md) | close: done | A directly nested proof over a list of 200 checks as fast as one of 25 | Measured 2026-12-24: `theorem t(): All2(dir())`, one nested constructor term with `by omega` at each entry, 25, 50, 100 and 200 entries: 0.22 to 0.25 s each |
| [frontend-roadmap](../../issues/frontend-roadmap.md) | close: can't come up | The order of work for the first elaborator, which is gone. | docs/library/surface-plan.md and docs/roadmap.md have the order now |
| [function-composition-operator](../../issues/function-composition-operator.md) | merge into [functions-written-pointwise](../../issues/functions-written-pointwise.md) | `g ∘ f` is decided there. |  |
| [function-ir-alu-core](../../issues/function-ir-alu-core.md) | close: done | Constants, bitwise operations, shifts and comparisons at 8 to 64 bits are read and compiled | lib/native/op.hthr; lib/native/examples/operations.hthr |
| [function-ir-branch-arms-meet-by-placement](../../issues/function-ir-branch-arms-meet-by-placement.md) | rewrite | Alive as the theorem that every program gets a plan, which Minus wants first |  |
| [function-ir-buffer-state-edges](../../issues/function-ir-buffer-state-edges.md) | close: done | Loads and stores work on registers, and a read through an old version of a buffer is refused | docs/native/compiler-design.md §10, Buffers become memory here; lib/native/examples/machine.hthr, memcpy_compiles |
| [function-ir-comparison-facts-in-one-leaf](../../issues/function-ir-comparison-facts-in-one-leaf.md) | merge into [facts-on-demand](../../issues/facts-on-demand.md) | Its case, two comparisons made before the branches, is in the text there |  |
| [function-ir-divide-rows-remaining](../../issues/function-ir-divide-rows-remaining.md) | rewrite **L** | Every division is a real div today; the old compiler multiplied for most constants |  |
| [function-ir-narrow-arithmetic](../../issues/function-ir-narrow-arithmetic.md) | close: done | Sums, products, division and signed comparisons at 8, 16 and 32 bits are read and compiled | lib/native/examples/operations.hthr; lib/native/examples/division.hthr; lib/native/machine/facts.hthr; tried: signed_lt_bit on u8 compiles |
| [function-ir-narrow-settle-lazily](../../issues/function-ir-narrow-settle-lazily.md) | close: done | Upper bits may be anything until something reads them, which is what the issue asked for | docs/native/compiler-design.md §10, Descriptions: word(a); lib/native/machine/selected.hthr |
| [function-ir-pass-arithmetic-folds](../../issues/function-ir-pass-arithmetic-folds.md) | merge into [bytes-level-passes](../../issues/bytes-level-passes.md) | The same need: folding arithmetic with constants |  |
| [function-ir-scan-id-cost](../../issues/function-ir-scan-id-cost.md) | merge into [native-certificate-whole-program-evaluations](../../issues/native-certificate-whole-program-evaluations.md) | Its lesson, a tree instead of a list for marks, is kept there |  |
| [function-ir-shared-multi-result-dag](../../issues/function-ir-shared-multi-result-dag.md) | close: done | A routine with several results is one piece of code, and a value used twice is computed once | lib/native/examples/shapes.hthr, both and swap; docs/native/compiler-design.md §7 |
| [function-ir-store-marks-per-function](../../issues/function-ir-store-marks-per-function.md) | close: done | Each routine says itself which of its buffers it writes | lib/native/machine/chosen.hthr, wrote_none and Areas |
| [function-ir-values-in-kept-registers](../../issues/function-ir-values-in-kept-registers.md) | rewrite **L** | Alive for calls and loops of the new compiler; the old one did it, with counts |  |
| [function-ir-verified-lowering](../../issues/function-ir-verified-lowering.md) | close: done | One theorem says that the compiler's code gives the function's answer, with the register plan outside the proof | lib/native/machine/compiled.hthr, compiled_right; lib/native/machine/assign.hthr, Plan |
| [functions-written-pointwise](../../issues/functions-written-pointwise.md) | rewrite | decided by Minus on 2026-12-23, and not built yet |  |
| [furnace-concurrent-jobs](../../issues/furnace-concurrent-jobs.md) | rewrite **M** | Is that machine still used? Cloud machines are the reference now |  |
| [furnace-run-invocation-ergonomics](../../issues/furnace-run-invocation-ergonomics.md) | merge into [furnace-concurrent-jobs](../../issues/furnace-concurrent-jobs.md) | Same tool, same question whether it is still used |  |
| [furnace-run-round-trip-latency](../../issues/furnace-run-round-trip-latency.md) | merge into [furnace-concurrent-jobs](../../issues/furnace-concurrent-jobs.md) | Same tool, same question whether it is still used |  |
| [galois-connections-and-checked-fixpoints](../../issues/galois-connections-and-checked-fixpoints.md) | rewrite | The two theory files are there; structures, Nucleus as a case and a first user are left |  |
| [gaussian-state-by-stein](../../issues/gaussian-state-by-stein.md) | keep | Never written and still wanted; the text doesn't depend on deleted code. |  |
| [general-type-universe-mismatch](../../issues/general-type-universe-mismatch.md) | close: done | A definition over any `Sort` takes a type argument at each level now | Program checked 2026-12-24: `fn Act(α: Sort) → Sort { α → α }` and `fn idd<α>(x: α) → α { x }` used at Nat, at a function type and at a type; levels are solved in crates/elab-v2-arena/src/levels.rs |
| [generate-group-internal-references](../../issues/generate-group-internal-references.md) | merge into [generators-in-the-language](../../issues/generators-in-the-language.md) | The text there has it: declarations of one generator may refer to each other. |  |
| [generate-in-sections](../../issues/generate-in-sections.md) | merge into [generators-in-the-language](../../issues/generators-in-the-language.md) | The same feature inside a section. |  |
| [generated-instance-at-named-carrier](../../issues/generated-instance-at-named-carrier.md) | merge into [generators-in-the-language](../../issues/generators-in-the-language.md) | Generators of a library are gone; the case is kept as a requirement |  |
| [generated-isa-model-coverage-gaps](../../issues/generated-isa-model-coverage-gaps.md) | close: done | The new x86 model has every family on the list | lib/x86/Insn/Simd (Opmask, Crypto, FloatEnv), lib/x86/Insn/X87, lib/x86/Insn/Xsave, lib/x86/Insn/System (Cpuid, KernelEntry), and docs/native/rattle-x86-port.md for what was compared with processors. Linux behind SYSCALL is linux-syscall-trace-model. |
| [generated-isa-unreached-definitions](../../issues/generated-isa-unreached-definitions.md) | rewrite | The question now applies to lib/x86 |  |
| [generator-ctors-open-types](../../issues/generator-ctors-open-types.md) | merge into [generators-in-the-language](../../issues/generators-in-the-language.md) | The same feature for types with parameters, which the two built-in ones take today. |  |
| [generator-let-recomputed-per-use](../../issues/generator-let-recomputed-per-use.md) | merge into [generators-in-the-language](../../issues/generators-in-the-language.md) | The code layers that caused it are gone; the requirement is kept |  |
| [generators-in-the-language](../../issues/generators-in-the-language.md) | rewrite **M** **L** | Libraries could write generators; today two exist, in Rust, and how to write them is Minus's decision |  |
| [generic-binding-syntax](../../issues/generic-binding-syntax.md) | rewrite | The first client is gone, but lib/c0, lib/k1 and lib/native each still have their own substitution |  |
| [generic-call-empty-answer](../../issues/generic-call-empty-answer.md) | close: can't come up | A detail of how the deleted function IR lowered calls | docs/native/compiler-design.md §18: the function IR is left behind; a routine's results are typed (lib/native/program.hthr) |
| [gprs-read-write-methods](../../issues/gprs-read-write-methods.md) | close: can't come up | It renames functions of the old x86 model, which is to be removed | docs/native/rattle-x86-model-design.md §7 retires it; lib/x86/Thread/Act.hthr has Gprs in the style that was asked for |
| [gpu-kernel-model-design](../../issues/gpu-kernel-model-design.md) | rewrite | The need is the same; what it can build on has changed |  |
| [grid-based-transseries](../../issues/grid-based-transseries.md) | keep | Never written and still wanted; the text doesn't depend on deleted code. |  |
| [grind-closure-cost](../../issues/grind-closure-cost.md) | close: can't come up | It was about module lists typed by hand in Rust and an old tactic's imports; imports are resolved from the source now. | crates/k1-modules/README.md (imports); crates/elab-v2-arena/src/tactics/ground.rs |
| [grind-competing-read-bound](../../issues/grind-competing-read-bound.md) | rewrite | Still true for ground and plain proofs; the example was for grind_using. |  |
| [grind-inside-cases-scope](../../issues/grind-inside-cases-scope.md) | close: done | The example passes with by ground(), which does the split itself. | crates/elab-v2-arena/src/tactics/ground.rs; I ran: theorem t(b: Bool): 1 <= (if b { 1 } else { 2 }) { by ground() } and it checks |
| [grind-library-sweep](../../issues/grind-library-sweep.md) | close: can't come up | The sweep was for the old library and tactic; ground is used about 2,000 times in today's lib. | docs/tactics/ground-design.md; lib/std |
| [grind-near-match-new-terms](../../issues/grind-near-match-new-terms.md) | merge into [grind-port](../../issues/grind-port.md) | About rule matching, which ground doesn't have yet; the case is worth keeping. |  |
| [grind-port](../../issues/grind-port.md) | rewrite **L** | Written for a tactic that then existed and was lost; now a table of what ground and grind can do. |  |
| [grind-reduct-fields](../../issues/grind-reduct-fields.md) | merge into [grind-port](../../issues/grind-port.md) | About how the old engine compared values it had computed; kept as a case. |  |
| [guard-matches-self-calls-by-term](../../issues/guard-matches-self-calls-by-term.md) | close: can't come up | Recursion by `decreases` finds its calls by name, not by comparing terms | crates/elab-v2-arena/src/decreases.rs; equations checked for calls in arms, in lets and in arguments on 2026-12-24 |
| [guarded-to-option-adapter](../../issues/guarded-to-option-adapter.md) | rewrite **L** | f?(x) is gone and still wanted; stated with today's long form |  |
| [harmonic-and-stirling-asymptotics](../../issues/harmonic-and-stirling-asymptotics.md) | rewrite | Never written and still wanted; names and paths updated. |  |
| [have-destructuring](../../issues/have-destructuring.md) | rewrite **L** | have with a bracket works; have without a type and with a pair or fields does not |  |
| [heather-disprove](../../issues/heather-disprove.md) | rewrite **L** | The old checker showed counterexamples after any failed tactic; today only the solvers for numbers and words do. |  |
| [heather-lexer-evaluated](../../issues/heather-lexer-evaluated.md) | rewrite **L** | The old proved lexer is gone; lib/k1's covers only its own tokens |  |
| [heather-proof-export](../../issues/heather-proof-export.md) | rewrite **L** | The exporter is gone; the need, the results and the open points are restated for K1 |  |
| [held-endpoint-decider](../../issues/held-endpoint-decider.md) | rewrite **L** | The old Held::valid decided this by looking at every address; today nothing decides it |  |
| [helper-body-interface-trim](../../issues/helper-body-interface-trim.md) | merge into [bytes-level-passes](../../issues/bytes-level-passes.md) | Dead parameters of a function placed inside; the design asks for nothing unused |  |
| [hol-generated-isa-models](../../issues/hol-generated-isa-models.md) | merge into [arm64-hol-observation-replay](../../issues/arm64-hol-observation-replay.md) | The x86 half was replaced by the port of Rattle's model; the ARM half is one need |  |
| [hol-import-further-models](../../issues/hol-import-further-models.md) | merge into [arm64-hol-observation-replay](../../issues/arm64-hol-observation-replay.md) | Another source for the same ARM model, and for later ones |  |
| [holds-bytes-enum-payload](../../issues/holds-bytes-enum-payload.md) | merge into [ownership-soundness-oracle](../../issues/ownership-soundness-oracle.md) | A suspected hole in the old check, never confirmed. It is a test for the new one |  |
| [hole-beside-a-splitting-field-default](../../issues/hole-beside-a-splitting-field-default.md) | close: done | Holes and defaults no longer share counted slots; the hole reports its goal. | crates/k1-cli/tests/goals.rs; I ran: fn need(a, b: Nat, h: a < b := by omega) → Nat { a } fn u(b: Nat) → Nat { need(?x, b) } and it prints the goal Nat with b in scope |
| [holonomic-closure](../../issues/holonomic-closure.md) | keep | A research idea for the library, still open and still described right. |  |
| [host-elaboration-interface](../../issues/host-elaboration-interface.md) | rewrite **L** | Small tactics in Heather run today; shows one that checks and lists what a real one needs. |  |
| [if-let-negative-evidence](../../issues/if-let-negative-evidence.md) | merge into [match-arm-equation-k1](../../issues/match-arm-equation-k1.md) | Evidence in the `else` of an `if let` belongs to the same work |  |
| [if-without-bool-import-diagnostic](../../issues/if-without-bool-import-diagnostic.md) | merge into [feature-implicit-module-dependencies](../../issues/feature-implicit-module-dependencies.md) | One more missing import with an odd message. |  |
| [image-move-fails-under-concurrent-rewrite](../../issues/image-move-fails-under-concurrent-rewrite.md) | close: done | Tried several checks at once over one empty cache: all pass | crates/k1-modules/src/storage.rs writes a new file and renames it; crates/k1-modules/tests/project.rs, corrupt_cache_recovers: an unusable entry is checked again |
| [image-store-identity-overwrite](../../issues/image-store-identity-overwrite.md) | merge into [module-interface-schema-hardening](../../issues/module-interface-schema-hardening.md) | Two builds overwriting each other's entries is the same question of the key |  |
| [implicit-function-from-a-fixed-argument](../../issues/implicit-function-from-a-fixed-argument.md) | keep | Tried again: same message |  |
| [implicit-level-polymorphism](../../issues/implicit-level-polymorphism.md) | close: done | Levels are found at each use | Program checked 2026-12-24: one `idd<A>(x: A)` used as `idd(3)` and as `idd(Nat)` in one file; crates/elab-v2-arena/src/levels.rs |
| [implicit-logical-assumptions](../../issues/implicit-logical-assumptions.md) | rewrite **L** | section parameters do a part; passing an assumption on by itself is gone |  |
| [implicit-value-inference-through-constructor-fields](../../issues/implicit-value-inference-through-constructor-fields.md) | close: done | The hidden argument is found through the constructor | Program checked 2026-12-24: `theorem si<A>({l, r: A}, h: Some(l) = Some(r)): l = r` used as `si(h)` with `h: look(Some(k)) = Some(v)`, where `look` has to be unfolded first |
| [import-order-breaks-tactics](../../issues/import-order-breaks-tactics.md) | keep | Written for today on 2026-12-22 |  |
| [import-order-moves-goal-spelling](../../issues/import-order-moves-goal-spelling.md) | close: can't come up | Tactics get the goal as a term and no longer as printed text that is parsed again. | crates/elab-v2-arena/src/tac_host.rs; what is printed is tested to read back in crates/k1-modules/tests/read_back.rs |
| [in-language-certificate-emission](../../issues/in-language-certificate-emission.md) | close: can't come up | Nothing is generated as source any more: the compiler is a Heather function with a theorem, and the kernel runs it | docs/native/compiler-design.md §8, §12 and §18: certificates generated as megabytes of source are left behind |
| [indexed-families](../../issues/indexed-families.md) | rewrite **L** | Declaring them works; calls to itself and impossible arms at list indices do not |  |
| [induct-through-result-matches](../../issues/induct-through-result-matches.md) | rewrite **L** | Comes back with verified programs, by Minus's decision; now says what it has to do then. |  |
| [inductive-compiler](../../issues/inductive-compiler.md) | close: can't come up | Inductive types are rules of the kernel, so there is nothing to compile them into | docs/kernel/k1-spec.md; what users still miss is in nested-inductives-container-fields and indexed-families |
| [infer-through-squash-hypothesis](../../issues/infer-through-squash-hypothesis.md) | rewrite | Still true for the search, omega and ground; the example was an owned fn. |  |
| [infix-subtraction-notation](../../issues/infix-subtraction-notation.md) | close: done | `-` works on `Nat` and `Int`, and groups to the left. | Tried on 2026-12-24 with the current checker: `m - 0 = m`, `a - b - c` and `-a - b` check. lib/std/algebra/ring/classes.hthr |
| [info-tree-definitions](../../issues/info-tree-definitions.md) | merge into [lsp-from-the-meta-layer](../../issues/lsp-from-the-meta-layer.md) | Jumping to a definition is part of the editor issue |  |
| [info-tree-lazy-spelling](../../issues/info-tree-lazy-spelling.md) | merge into [lsp-from-the-meta-layer](../../issues/lsp-from-the-meta-layer.md) | The cost of printing goals is a line in the editor issue |  |
| [inherited-field-override-owes-conversion](../../issues/inherited-field-override-owes-conversion.md) | merge into [x86-import-changes-number-operators](../../issues/x86-import-changes-number-operators.md) | Today nothing checks that a child class agrees with its parent |  |
| [inline-enum-types](../../issues/inline-enum-types.md) | keep **M** | an enum written inside a signature: a small idea; I would close it |  |
| [inline-record-projection-display](../../issues/inline-record-projection-display.md) | close: done | A field of a record is printed as it is written. | Tried on 2026-12-24 with the current checker: the goal says `x.value == y.value`, for a record with a type parameter too. crates/elab-v2-arena/src/print.rs |
| [inner-column-diagnostic-span](../../issues/inner-column-diagnostic-span.md) | rewrite **L** | today no missing arm is named at all, which is worse than the old span |  |
| [instance-match-walks-the-template-twice](../../issues/instance-match-walks-the-template-twice.md) | close: can't come up | The code that walked twice is gone | crates/elab-v2-arena/src/instance.rs: instances are found through one trie. A file with many instance searches that took 88 s takes 2.3 s |
| [instance-owned-decision-procedures](../../issues/instance-owned-decision-procedures.md) | rewrite | still true: three public functions beside the class Decide |  |
| [instance-resolution-on-the-reals](../../issues/instance-resolution-on-the-reals.md) | close: done | The same file checks from nothing in 2.3 s, was 88 s | Measured 2026-12-24 with an empty cache: lib/std/analysis/closed_interval.hthr, 1307 declarations in 24 files, 2.35 s |
| [instance-shorthand-syntax](../../issues/instance-shorthand-syntax.md) | keep **M** | `instance D<Nat> ⟨0⟩`: a small idea; `{ d := 0 }` is as short; I would close it |  |
| [instance-unsolved-when-sides-are-compared](../../issues/instance-unsolved-when-sides-are-compared.md) | keep | about today's elaborator |  |
| [integers-mod-n](../../issues/integers-mod-n.md) | rewrite | Never written; its compiler customer is now the new optimizer. |  |
| [integration-test-prefix-reelaboration](../../issues/integration-test-prefix-reelaboration.md) | close: done | Tests over the library share a cache of checked modules, and nothing has a prelude to rebuild | crates/k1-cli/tests/diagnostics.rs passes --cache target/k1-cache, which scripts/test fills first; heather_k1_modules::Build::with_client in crates/k1-modules/src/lazy.rs checks many sources against imports loaded once |
| [interface-definitions](../../issues/interface-definitions.md) | close: done | `interface fn` hides its body from other modules | crates/k1-modules/tests/project.rs, `private_and_interface_diamond`: importers use the theorem `spec`; the equation is a theorem by `Refl()` in the module that owns the function |
| [interval-cover-decision](../../issues/interval-cover-decision.md) | rewrite | Never written and still wanted; names and paths updated. |  |
| [interval-evaluation-budget](../../issues/interval-evaluation-budget.md) | rewrite **L** | exp fits now at binary32 and binary64, but log 3 no longer fits at any precision. |  |
| [interval-log-and-reduction](../../issues/interval-log-and-reduction.md) | rewrite **L** | The interval tactic and the enclosures of real products and inverses were lost. |  |
| [interval-paths-for-funext](../../issues/interval-paths-for-funext.md) | rewrite | Decision on record; small corrections for K1 |  |
| [interval-variable-boxes](../../issues/interval-variable-boxes.md) | rewrite | Never written and still wanted; names and paths updated. |  |
| [intrinsic-certification-style](../../issues/intrinsic-certification-style.md) | close: done | A function may return its result with a proof, also recursively, and the compiler reads it. Tried on lists and u64 | lib/native/examples/decided.hthr; docs/native/compiler-design.md §5, Proofs and types are erased; tried: struct Smaller(n: u64) { value: u64, small: value.toNat() <= n.toNat() } |
| [intro-by-type-stage-3-transient-reduct](../../issues/intro-by-type-stage-3-transient-reduct.md) | close: can't come up | It is about encoding inductive types into pairs and trees, which the kernel now has itself | docs/kernel/k1-spec.md: inductive types with recursors are kernel rules; the measured case takes 0.3 to 0.6 s at 1 to 6 layers |
| [inverse-power-notation](../../issues/inverse-power-notation.md) | merge into [k1-math-notation](../../issues/k1-math-notation.md) | x⁻¹ and x / y are designed again in division-design.md, and x ^ n is built. |  |
| [io-footprint-facts](../../issues/io-footprint-facts.md) | rewrite | Separate values in the signature replace footprints; the step to real system calls is left |  |
| [io-program-demo-mains](../../issues/io-program-demo-mains.md) | merge into [effects-uniqueness-surface](../../issues/effects-uniqueness-surface.md) | Its sort is in the target's done-when |  |
| [io-program-prints-output](../../issues/io-program-prints-output.md) | merge into [effects-uniqueness-surface](../../issues/effects-uniqueness-surface.md) | Printing is the first thing the target asks for |  |
| [io-program-whole-theorem](../../issues/io-program-whole-theorem.md) | rewrite **L** | The need is part G of the compiler; the text described the old main |  |
| [io-world-while-needs-linux-world](../../issues/io-world-while-needs-linux-world.md) | close: done | A while over a lent writer of any type checks; there is no world type to import | examples/compiler-sketch/world.hthr; tried `while i < n { w.write([1]); … }` with `W: Write` |
| [isa-checked-peephole-rules](../../issues/isa-checked-peephole-rules.md) | rewrite **L** | superopt-obj and mine-rules-obj are gone; rules are theorems now |  |
| [isa-model-compiled-emulator](../../issues/isa-model-compiled-emulator.md) | rewrite | Same idea for lib/x86's interpreter |  |
| [isa-model-platform-assumption](../../issues/isa-model-platform-assumption.md) | close: done | One named model and one theorem now say what is assumed of the processor | lib/x86/Thread/Theorem.hthr (one_thread), lib/x86/Thread/Assumptions.hthr, and lib/native/machine/compiled.hthr, whose theorems stand on it. SYSCALL and Linux are linux-syscall-trace-model. |
| [iterate-carries-whole-context](../../issues/iterate-carries-whole-context.md) | close: can't come up | How an old loop node carried its variables; a loop is now a label with parameters | docs/native/compiler-design.md §6 and §9 |
| [iterators-as-list-repr](../../issues/iterators-as-list-repr.md) | rewrite | The decision stands; the open half is stated for the new compiler |  |
| [itree-surface-implicit-events](../../issues/itree-surface-implicit-events.md) | rewrite | Still true; the language can do it today, only the library has to change |  |
| [iwf-inversion-recursive-index](../../issues/iwf-inversion-recursive-index.md) | merge into [indexed-families](../../issues/indexed-families.md) | Impossible arms at a list or tree index are its second part |  |
| [iwf-member-statement-signature-per-gate](../../issues/iwf-member-statement-signature-per-gate.md) | close: can't come up | Mutual types are declared as one block, not encoded; 80 of them check in 0.6 s | docs/kernel/k1-spec.md §3; run with 10, 40 and 80 types on 2026-12-24. Mutual functions are missing: issues/mutual-recursion-measure-synthesis.md |
| [jit-against-isa-model](../../issues/jit-against-isa-model.md) | rewrite | Alive and far off; lib/x86 now covers the processor's side |  |
| [k0-5-check-env-cold-cache-and-start-syscall](../../issues/k0-5-check-env-cold-cache-and-start-syscall.md) | merge into [core-kernel-bootstrap](../../issues/core-kernel-bootstrap.md) | About files that are gone; the theorem is described there |  |
| [k0-5-file-trust-boundary](../../issues/k0-5-file-trust-boundary.md) | merge into [core-kernel-bootstrap](../../issues/core-kernel-bootstrap.md) | Its three gaps are listed there, so that a new version closes them |  |
| [k0-5-whnf-conv-cache-and-fuel](../../issues/k0-5-whnf-conv-cache-and-fuel.md) | merge into [core-kernel-bootstrap](../../issues/core-kernel-bootstrap.md) | About a program whose proof is gone; the lesson is listed there |  |
| [k1-anonymous-constructor-literals](../../issues/k1-anonymous-constructor-literals.md) | keep | still true: `(1, 2, 3)` is refused |  |
| [k1-book-revision](../../issues/k1-book-revision.md) | keep **L** | Eleven chapters still describe the old language; they wait for the notation |  |
| [k1-legacy-examples-and-web](../../issues/k1-legacy-examples-and-web.md) | rewrite **M** **L** | Also none of the 33 showcase programs check; where they live is Minus's call |  |
| [k1-legacy-scripts](../../issues/k1-legacy-scripts.md) | rewrite **L** | Ran them in a copy of the repository: 54 of the 78 old files don't work or serve one that doesn't |  |
| [k1-math-notation](../../issues/k1-math-notation.md) | rewrite **L** | added what was decided about division, and an equation on `Int` that `ring` misses |  |
| [k1-open-goals](../../issues/k1-open-goals.md) | keep **L** | goals by name are back; `induct f(x)` is left, and was in the old checker |  |
| [k1-owned-kernels-gcc-pin](../../issues/k1-owned-kernels-gcc-pin.md) | merge into [no-c-in-the-build](../../issues/no-c-in-the-build.md) | The sixteen kernels go away with the C path |  |
| [k1-ring-opaque-atoms](../../issues/k1-ring-opaque-atoms.md) | rewrite **L** | Still true on Nat only; Int, words and classes work. |  |
| [k1-shared-name-follow-ups](../../issues/k1-shared-name-follow-ups.md) | rewrite | Tried: all three still hold; the first message has changed |  |
| [kernel-arena-terms-frozen-prefix](../../issues/kernel-arena-terms-frozen-prefix.md) | close: done | Kernel terms are nodes in an arena, and the proofs of a module are checked on several threads | crates/k1-arena/src/arena.rs, crates/k1-modules/src/together.rs |
| [kernel-benchmark-nat-baseline-drift](../../issues/kernel-benchmark-nat-baseline-drift.md) | close: can't come up | The saved timings and the kernel they were for are deleted | perf/README.md, Seconds or instructions: changes are judged against a commit on the same machine with scripts/perf ab, not against stored seconds; crates/k1-bench/src/lib.rs has the slopes for K1 |
| [kernel-coinductive-types](../../issues/kernel-coinductive-types.md) | close: done | K1 has coinductive types by their observations, option 1 of the issue | docs/kernel/k1-spec.md §3, crates/k1/src/nominal.rs (coind), used by lib/std/codata/coitree/core.hthr. The surface is codata-up-to-friends-round-2 |
| [kernel-compares-a-long-run-with-itself](../../issues/kernel-compares-a-long-run-with-itself.md) | keep | Filed for the new kernel; the workaround is in place and the cause remains |  |
| [kernel-conversion-completeness](../../issues/kernel-conversion-completeness.md) | rewrite | Restated for K1, with a claim that ends at a limit |  |
| [kernel-edit-rebuild-cost](../../issues/kernel-edit-rebuild-cost.md) | rewrite | Same question for today's crates; not measured since the move |  |
| [kernel-failed-conversion-cost](../../issues/kernel-failed-conversion-cost.md) | merge into [kernel-conversion-completeness](../../issues/kernel-conversion-completeness.md) | False claims I tried are refused at once; what is left is the limit |  |
| [kernel-fuel-lowering-a-lender-and-a-loop](../../issues/kernel-fuel-lowering-a-lender-and-a-loop.md) | close: can't come up | The function compiler whose acceptance this stated is gone; the new one proves its result for each function | docs/native/compiler-design.md; lib/native |
| [kernel-model](../../issues/kernel-model.md) | rewrite **L** | The model is gone; the need is a proof of the fast kernel's shortcuts |  |
| [kernel-native-bitvector-values](../../issues/kernel-native-bitvector-values.md) | close: done | The fast kernel keeps a known word as a width and a number, checked against its definition | crates/k1-arena/src/words.rs, docs/kernel/k1-fast-kernel-design.md §5 |
| [kernel-reference-conversion-mode](../../issues/kernel-reference-conversion-mode.md) | merge into [kernel-soundness-review](../../issues/kernel-soundness-review.md) | The reference check exists as heather replay with the small kernel, and fast operations are checked by their equations |  |
| [kernel-refusal-without-a-checking-site](../../issues/kernel-refusal-without-a-checking-site.md) | merge into [conversion-fuel-failure-says-where](../../issues/conversion-fuel-failure-says-where.md) | The same message lacks the same thing; it is the second case there |  |
| [kernel-soundness-review](../../issues/kernel-soundness-review.md) | rewrite **L** | Restated for K1's two kernels, with the method and the branch that has started |  |
| [kernel-statement-review-ledger](../../issues/kernel-statement-review-ledger.md) | rewrite | Restated for K1; it is a known gap in the trust base |  |
| [kernel-unit-against-computed-type-cost](../../issues/kernel-unit-against-computed-type-cost.md) | rewrite | Worse than before: Triv fails at a size where Refl checks |  |
| [kernel-v1-extensions](../../issues/kernel-v1-extensions.md) | close: done | K1 has Id, pairs, declared data types and universes | docs/kernel/k1-spec.md §2 and §3 |
| [kernel-word-op-interpretive-cost](../../issues/kernel-word-op-interpretive-cost.md) | close: done | Closed word code is fast: 10,000 steps of a shift, an xor and an add on 64 bits check with no visible cost | Run on 2026-12-24 by Refl(), 100 to 10,000 steps; crates/k1-arena/src/words.rs |
| [kleene-algebra-with-tests](../../issues/kleene-algebra-with-tests.md) | rewrite | Never built; paths and the use in a pass are those of today |  |
| [labelled-forward-to-backward](../../issues/labelled-forward-to-backward.md) | rewrite | The one-step lemmas exist, the theorem about whole runs doesn't; paths and users brought up to date |  |
| [laid-field-order-chosen](../../issues/laid-field-order-chosen.md) | merge into [layout-first-order-description](../../issues/layout-first-order-description.md) | Minus's decision about the order of fields is in the target |  |
| [laid-publishes-copy](../../issues/laid-publishes-copy.md) | merge into [layout-first-order-description](../../issues/layout-first-order-description.md) | Copying a laid record is one of the things the declaration should give |  |
| [lambda-predicate-index-inference](../../issues/lambda-predicate-index-inference.md) | close: done | A predicate given as a function is found from an argument | Program checked 2026-12-24: `fn lift({P: Nat → Sort}, x: Sub(P))` called as `lift(x)` with `x: Sub(\|n\| 0 < n)` |
| [layout-classes](../../issues/layout-classes.md) | merge into [layout-first-order-description](../../issues/layout-first-order-description.md) | Minus's question about classes is in the target |  |
| [layout-first-order-description](../../issues/layout-first-order-description.md) | rewrite **L** | The declaration laid record is gone; the library parts are there and the wish for a layout as data is alive |  |
| [lean-translation-fragment](../../issues/lean-translation-fragment.md) | rewrite | The question is the same; what exists as a template has changed |  |
| [lemma-search](../../issues/lemma-search.md) | rewrite | Still missing; restated for today's command, one text for search and exact?. |  |
| [lemma-selection-and-search](../../issues/lemma-selection-and-search.md) | merge into [lemma-search](../../issues/lemma-search.md) | Same feature; its ranking and the used subset are points 3 and 4 there. |  |
| [lending-in-k1](../../issues/lending-in-k1.md) | keep | Current: &mut works, and lending an element is refused with a clear message |  |
| [let-fanout-diagnostic](../../issues/let-fanout-diagnostic.md) | close: can't come up | A `let` that is used often is shared and no longer checked once for each use. | [[let-chain-cost-k1]] is closed, 21 `let`s that each double the last check at once, and `scripts/perf why NAME` shows what a slow declaration spends its time on |
| [let-inside-quotation](../../issues/let-inside-quotation.md) | merge into [programs-that-build-code](../../issues/programs-that-build-code.md) | A question about the old quotes, kept there as one line |  |
| [let-sharing-workarounds-remeasure](../../issues/let-sharing-workarounds-remeasure.md) | close: done | A shared `let` costs one node, and the workarounds went with the old library | Measured 2026-12-24: 10, 20 and 40 lets, each used twice by the next, take the same time; `Let` is a term of the kernel in crates/k1/src/lib.rs |
| [lexical-grammar-as-data](../../issues/lexical-grammar-as-data.md) | rewrite **L** | The old table of tokens is gone, and three places repeat them |  |
| [lib-closure-markers](../../issues/lib-closure-markers.md) | close: can't come up | No Rust test lists library modules by hand | crates/k1-modules/README.md, Incremental builds: imports are followed from the file; crates/k1-bench/src/library.rs does so for the kernel tests |
| [library-fails-from-source-bitvec-signed-omega](../../issues/library-fails-from-source-bitvec-signed-omega.md) | close: done | The theorem that failed is proved in lib today, and the test of the whole library checks it from source. | lib/std/data/bitvec/sint.hthr (toInt_ofInt_of_fits); crates/k1-cli/tests/library.rs |
| [library-gate-warmup-runs-alone](../../issues/library-gate-warmup-runs-alone.md) | close: done | The library is checked while the tests are built, on all cores | scripts/test starts the library check beside the cargo build; crates/k1-modules/src/schedule.rs; perf/history.jsonl: std cold in 3.4 s |
| [lift-obj-generated-decoder](../../issues/lift-obj-generated-decoder.md) | merge into [foreign-binary-contracts](../../issues/foreign-binary-contracts.md) | Lifting with the full decoder is the starting point of the new text |  |
| [lifted-obligation-refusal-reports-retry-error](../../issues/lifted-obligation-refusal-reports-retry-error.md) | close: done | There is one attempt, and its message is the one shown | Checked 2026-12-24: a call that does not decrease gets the `omega` counterexample of the condition itself, at the call; crates/elab-v2-arena/src/decreases.rs |
| [limits-flag](../../issues/limits-flag.md) | rewrite **L** | A check that hits a limit dies without a word; the old one said which |  |
| [linarith-simplex-search](../../issues/linarith-simplex-search.md) | close: done | linarith finds its factors by exact simplex now, with no limit of 2048 rows. | crates/k1-tactics/src/farkas.rs (contradiction) |
| [linked-assembly-bootstrap](../../issues/linked-assembly-bootstrap.md) | merge into [self-hosted-compiler](../../issues/self-hosted-compiler.md) | The generated scanner is gone, but a compiler that builds itself meets this again |  |
| [linked-owned-leaf-shim](../../issues/linked-owned-leaf-shim.md) | close: done | Small routines no longer save registers that they don't use | docs/native/compiler-design.md §10: the six registers that the caller wants back are not touched, so nothing is saved; lib/native/machine/called.hthr has the frame |
| [linked-program-entries-limits](../../issues/linked-program-entries-limits.md) | merge into [elf64-structured-image](../../issues/elf64-structured-image.md) | Its open points are about several functions in one file |  |
| [linked-scanner-refusals-and-token-loop](../../issues/linked-scanner-refusals-and-token-loop.md) | merge into [self-lexer-linked](../../issues/self-lexer-linked.md) | Both parts, errors and whole files, are in the new text |  |
| [linked-scanner-speed-unmeasured](../../issues/linked-scanner-speed-unmeasured.md) | merge into [self-lexer-linked](../../issues/self-lexer-linked.md) | It was measured, and the numbers are in the new text |  |
| [linked-sha256-speed](../../issues/linked-sha256-speed.md) | merge into [sha2-compress-native](../../issues/sha2-compress-native.md) | The measurements are in the new text |  |
| [lint-match-function-application](../../issues/lint-match-function-application.md) | merge into [lint-roadmap](../../issues/lint-roadmap.md) | A `match` applied to a hypothesis is in its table. |  |
| [lint-mechanical-fix-mode](../../issues/lint-mechanical-fix-mode.md) | merge into [lint-roadmap](../../issues/lint-roadmap.md) | How `--fix` should work is one of its points. |  |
| [lint-proof-apply](../../issues/lint-proof-apply.md) | merge into [lint-roadmap](../../issues/lint-roadmap.md) | A style hint that could join the `--review` list. |  |
| [lint-redundant-match-motive](../../issues/lint-redundant-match-motive.md) | merge into [lint-roadmap](../../issues/lint-roadmap.md) | A motive that can be left out is in its table. |  |
| [lint-review-only-mode](../../issues/lint-review-only-mode.md) | merge into [lint-roadmap](../../issues/lint-roadmap.md) | `--review` is one of its two levels. |  |
| [lint-roadmap](../../issues/lint-roadmap.md) | rewrite **L** | All 20 lints, --review and --fix are gone; one issue now lists the lints worth having, with examples |  |
| [lint-sequent-binder-intro](../../issues/lint-sequent-binder-intro.md) | close: can't come up | There is one lambda now, `λ x => e`, so there is nothing to choose between. | docs/style-guide.md, "A lambda is `λ x => e`"; the formatter does the rest ([[one-spelling-pass]]) |
| [lint-trivial-argument-slot](../../issues/lint-trivial-argument-slot.md) | merge into [lint-roadmap](../../issues/lint-roadmap.md) | A lambda around one call is in its table. The slot `·` does not come back. |  |
| [lint-unnecessary-explicit-elaboration](../../issues/lint-unnecessary-explicit-elaboration.md) | merge into [lint-roadmap](../../issues/lint-roadmap.md) | A type argument that would be found is in its table. |  |
| [lint-unused-local-bindings](../../issues/lint-unused-local-bindings.md) | merge into [lint-roadmap](../../issues/lint-roadmap.md) | The first row of its table. |  |
| [lint-vacuous-match](../../issues/lint-vacuous-match.md) | merge into [lint-roadmap](../../issues/lint-roadmap.md) | All arms the same is in its table. |  |
| [linux-determinism-cold-rail](../../issues/linux-determinism-cold-rail.md) | close: can't come up | The test and the library loading that killed it are deleted | scripts/test: 1800 s of CPU per process and the library checked first into one cache; what a program may see of Linux is docs/native/compiler-design.md §14 |
| [linux-sized-program](../../issues/linux-sized-program.md) | rewrite | Still missing; paths brought up to today |  |
| [linux-syscall-trace-model](../../issues/linux-syscall-trace-model.md) | rewrite **L** | The old model of Linux still checks, but on the x86 model that is to be removed |  |
| [list-instance-match-wf-sigma-decline](../../issues/list-instance-match-wf-sigma-decline.md) | close: can't come up | It is about telling an encoded list type from an encoded pair type | docs/kernel/k1-spec.md: `List` is a constant, so instance search sees its name |
| [list-membership-notation](../../issues/list-membership-notation.md) | rewrite | still wanted; stated with today's names |  |
| [list-split-by](../../issues/list-split-by.md) | rewrite | split_by exists twice and has no counting, append or join lemma |  |
| [locale-products-and-real-arithmetic](../../issues/locale-products-and-real-arithmetic.md) | rewrite | Never written and still wanted; names and paths updated. |  |
| [localic-real-numbers](../../issues/localic-real-numbers.md) | close: done | The line is presented, with compactness, negation and the point of a Cauchy real; what's left has its own issues, localic-real-points-are-cauchy and locale-products-and-real-arithmetic | lib/std/topology/locale/real_locale.hthr (RealLine::compact, RealLine::glue) and lib/std/topology/locale/real_point.hthr (CReal::formal_point, CReal::in_cover) |
| [localic-real-points-are-cauchy](../../issues/localic-real-points-are-cauchy.md) | rewrite | Never written and still wanted; names and paths updated. |  |
| [located-dedekind-reals](../../issues/located-dedekind-reals.md) | keep | Never written and still wanted; the text doesn't depend on deleted code. |  |
| [log-grid-gap](../../issues/log-grid-gap.md) | merge into [exp-box-narrowing](../../issues/exp-box-narrowing.md) | One need: the search for a correctly rounded exp or log ends. |  |
| [long-lane-state-2026-11](../../issues/long-lane-state-2026-11.md) | close: can't come up | The self-checks and the lane that ran them are gone with the old kernel; there is one lane | scripts/test. The review of the new kernels is issues/kernel-soundness-review.md |
| [loop-invariant-in-source-k1](../../issues/loop-invariant-in-source-k1.md) | keep **M** **L** | Checked today: the loop is refused with a counterexample; the old while had an invariant clause |  |
| [loop-invariant-rules](../../issues/loop-invariant-rules.md) | close: done | There is one rule for each kind of loop, stated about an invariant and one round | lib/std/core/loop.hthr, Loop::repeat_rule, Loop::count_rule, Loop::each_rule; docs/proof-guide.md, 'Recursion with a measure, and loops' |
| [loops-on-one-combinator](../../issues/loops-on-one-combinator.md) | close: done | while and for are the one Loop of the library, and the reader makes one loop from it | lib/std/core/loop.hthr, Loop::rule; docs/native/compiler-design.md §5 |
| [lower-real-numbers](../../issues/lower-real-numbers.md) | keep | Never written and still wanted; the text doesn't depend on deleted code. |  |
| [lsp-from-the-meta-layer](../../issues/lsp-from-the-meta-layer.md) | rewrite **L** | Rewritten as the umbrella for errors, goals and jumps in an editor |  |
| [machine-readable-syntax-manifest](../../issues/machine-readable-syntax-manifest.md) | merge into [tree-sitter-grammar-drift](../../issues/tree-sitter-grammar-drift.md) | The list of words and operators is how the grammars stay right |  |
| [many-imports-rescope-names](../../issues/many-imports-rescope-names.md) | keep | Written for today; two old issues about name lookup went into it |  |
| [map-tabulate-convergence](../../issues/map-tabulate-convergence.md) | close: can't come up | The two built-in schemas for vectors are gone; a law between them is an ordinary theorem | lib/std/data/list/list.hthr: `list_map` and the others are plain functions over `foldr`, and proofs about them are by induction |
| [master-red-2026-11-14](../../issues/master-red-2026-11-14.md) | close: can't come up | The failing test and its module when_tests are deleted | scripts/test checks the whole library today; what the report shows about the nightly job is in issues/sentinel-seed-follows-master.md |
| [master-red-2026-11-16](../../issues/master-red-2026-11-16.md) | close: can't come up | Both failing tests, native_linked and native_utf8, are deleted | docs/native/compiler-design.md §12 replaces the compared assembly, and §16, part G has the programs; the nightly job is in issues/sentinel-seed-follows-master.md |
| [master-red-2026-11-17](../../issues/master-red-2026-11-17.md) | close: can't come up | The same comparison of committed assembly failed; it is deleted | docs/native/compiler-design.md §12: bytes are proved values, not files compared by a test; the nightly job is in issues/sentinel-seed-follows-master.md |
| [master-red-2026-11-21](../../issues/master-red-2026-11-21.md) | close: can't come up | It failed because the old elaborator gave an extra warning on int.hthr; that warning is gone | crates/elab-v2-arena/src/lib.rs replaced the old elaborator and has no warning about redundant motives; crates/elab-v2-arena/tests has its own tests; the nightly job is in issues/sentinel-seed-follows-master.md |
| [master-red-2026-12-06](../../issues/master-red-2026-12-06.md) | close: can't come up | An expected refusal of a deleted test ran out of steps and changed its words | issues/failing-blocks-in-language.md owns expected refusals; docs/kernel/k1-spec.md describes the kernel that replaced the one with that limit |
| [match-arm-equation-k1](../../issues/match-arm-equation-k1.md) | rewrite **L** | The most used lost form: 386 old files; five programs that are refused today |  |
| [match-code-recursive-motive-level-mismatch](../../issues/match-code-recursive-motive-level-mismatch.md) | merge into [programs-that-build-code](../../issues/programs-that-build-code.md) | A bug of the old `match code` |  |
| [match-eq-false-arm-kernel-rejects](../../issues/match-eq-false-arm-kernel-rejects.md) | merge into [match-arm-equation-k1](../../issues/match-arm-equation-k1.md) | Same form; the old bug of the `False` arm is one more test for it |  |
| [match-eqbind-generalizes-passed-hypotheses](../../issues/match-eqbind-generalizes-passed-hypotheses.md) | rewrite **L** | The arms do not change what is known unless `generalizing` is written, 836 times in std |  |
| [match-motive-after-arm-reduction](../../issues/match-motive-after-arm-reduction.md) | merge into [match-arm-equation-k1](../../issues/match-arm-equation-k1.md) | Its case, a match inside an outer arm, is the fourth there |  |
| [match-motive-stuck-spelling-budget](../../issues/match-motive-stuck-spelling-budget.md) | close: can't come up | The result type of a `match` is taken from the goal as a term, not written out and read again | crates/elab-v2-arena/src/nominal.rs; docs/elaborator/small-elaborator-design.md §5 has printing apart from this |
| [match-motive-surface-audit](../../issues/match-motive-surface-audit.md) | merge into [lint-roadmap](../../issues/lint-roadmap.md) | Which written motives are needed is what its `--review` row would tell. |  |
| [match-on-a-name-called-code](../../issues/match-on-a-name-called-code.md) | keep | Tried again: same message |  |
| [match-on-proof-call-cost](../../issues/match-on-proof-call-cost.md) | close: done | A `match` on a call of a theorem does not unfold the proof | Measured 2026-12-24: 5, 10 and 20 matches on calls of existence theorems take the same time; theorems are opaque (crates/elab-v2-arena/README.md) |
| [match-on-zero-literal-abstracts-result-type](../../issues/match-on-zero-literal-abstracts-result-type.md) | close: done | The program checks | Program checked 2026-12-24: `match n { 0 => …, Succ(k) => … }` at a result type that mentions `n`; also number patterns in crates/elab-v2-arena/README.md |
| [mconcat-single-implicit-op](../../issues/mconcat-single-implicit-op.md) | merge into [operation-indexed-classes](../../issues/operation-indexed-classes.md) | It is one of the three points there. |  |
| [mconcat-surface-story](../../issues/mconcat-surface-story.md) | merge into [operation-indexed-classes](../../issues/operation-indexed-classes.md) | The name `mconcat` is discussed there. |  |
| [memory-bound-certificates](../../issues/memory-bound-certificates.md) | rewrite | The idea is alive; the text named designs of the old toolchain |  |
| [merged-constraint-class-identity](../../issues/merged-constraint-class-identity.md) | rewrite **L** | the need is alive: two bounds with a shared parent give two different +, and the message can't say so |  |
| [meta-body-statement-loop](../../issues/meta-body-statement-loop.md) | merge into [programs-that-build-code](../../issues/programs-that-build-code.md) | About the old `meta fn`; the lesson is kept there |  |
| [meta-fn-mismatch-reaches-kernel](../../issues/meta-fn-mismatch-reaches-kernel.md) | merge into [programs-that-build-code](../../issues/programs-that-build-code.md) | About the old `meta fn`; the lesson is kept there |  |
| [meta-hook-evaluation-cost](../../issues/meta-hook-evaluation-cost.md) | close: can't come up | `.map` and `.fold` are ordinary functions, so no template is evaluated at each use | crates/elab-v2-arena/src/calls.rs: a method call finds a function by name |
| [metatheory-lemma-sweep](../../issues/metatheory-lemma-sweep.md) | rewrite | The old rules are gone; the same sweep is needed for K1's |  |
| [method-calls-on-propositions](../../issues/method-calls-on-propositions.md) | keep | decided, being built |  |
| [methods-on-the-vector-type](../../issues/methods-on-the-vector-type.md) | rewrite **L** | [A; n], its literals and its methods are gone; the owner Vec is decided |  |
| [migrate-lib-to-module-paths](../../issues/migrate-lib-to-module-paths.md) | close: done | The whole library is on paths by folder now, with no global file names left | lib/std/std.hthr; lib/std/data/bitvec/core.hthr; lib/std/float/round/core.hthr; lib/std/tactic/cc |
| [ml-deterministic-descent](../../issues/ml-deterministic-descent.md) | keep | Nothing of it exists in lib/std, and the text is right |  |
| [ml-gaussian-states](../../issues/ml-gaussian-states.md) | keep | Nothing of it exists in lib/std, and the text is right |  |
| [ml-layers-reverse-mode](../../issues/ml-layers-reverse-mode.md) | rewrite | Still wanted; one milestone corrected |  |
| [ml-scalar-refinement](../../issues/ml-scalar-refinement.md) | keep | Still wanted; today CReal has no class instances, so a model can't be written once for all scalars |  |
| [ml-tensor-shapes](../../issues/ml-tensor-shapes.md) | rewrite | Still wanted; one link corrected |  |
| [module-dag-build](../../issues/module-dag-build.md) | close: done | Modules are checked side by side in the order of their imports, each keyed by its imports | crates/k1-modules/src/schedule.rs and together.rs; crates/k1-modules/README.md, Several threads on one module; stamp in crates/k1-modules/src/receipt.rs |
| [module-image-rejected-on-replay](../../issues/module-image-rejected-on-replay.md) | close: can't come up | The images that wrote what their reader refused are gone | crates/k1-store/tests/fuzz.rs, seeded_round_trips; tried on lib/std: a second run has 122 hits and no miss, so every written module is read back (crates/k1-store) |
| [module-image-writer-ignores-depth-budget](../../issues/module-image-writer-ignores-depth-budget.md) | close: can't come up | Stored terms are a flat table, so there is no depth that the reader limits | crates/k1-store/src/lib.rs stores rows and byte ranges; crates/k1/src/nesting.rs gives deep terms a stack of their own |
| [module-interface-schema-hardening](../../issues/module-interface-schema-hardening.md) | rewrite **L** | The key is a number changed by hand; old images recorded the build |  |
| [module-pass-state-machine](../../issues/module-pass-state-machine.md) | close: can't come up | The two copies of the pass and the shared queue of verdicts are gone | crates/k1-modules/src/lib.rs has one pass over a module; crates/k1-modules/src/together.rs gives each thread its own copy of the state, so none can take another's results |
| [mono-failure-under-upcast-cost](../../issues/mono-failure-under-upcast-cost.md) | rewrite **L** | The whole tactic is gone, not only its cost; no other issue has that. |  |
| [monoid-normalisation](../../issues/monoid-normalisation.md) | rewrite | ground does it when told the laws; a tactic that finds them by itself is still wanted. |  |
| [multimodal-modalities](../../issues/multimodal-modalities.md) | rewrite | K1 has no code layers; the question left is guarded recursion |  |
| [must-refinement-terminology](../../issues/must-refinement-terminology.md) | merge into [relation-combinator-shape](../../issues/relation-combinator-shape.md) | The name question is one paragraph of the joint issue on the relation library |  |
| [mut-self-arms-calling-two-functions](../../issues/mut-self-arms-calling-two-functions.md) | close: done | Arms that call two different functions with &mut check, are read and compile | lib/native/examples/lending.hthr; tried with `inc(&mut x)` and `dbl(&mut x)` in two arms, (compile_native f::native).ok = true |
| [mutual-member-as-index-type](../../issues/mutual-member-as-index-type.md) | close: done | A member of a mutual group can index the other member | Program checked 2026-12-24: `mutual { inductive T {…} inductive F: T → Sort {…} }` with a constructor that has a `T` value in its result |
| [mutual-recursion-measure-synthesis](../../issues/mutual-recursion-measure-synthesis.md) | rewrite **L** | Mutual functions are gone, and a match on a mutual type demands the arms of the whole group |  |
| [name-resolution-reads-entries-four-times](../../issues/name-resolution-reads-entries-four-times.md) | merge into [many-imports-rescope-names](../../issues/many-imports-rescope-names.md) | About the old lookup; the cost of names today is measured there |  |
| [named-abi-contracts](../../issues/named-abi-contracts.md) | rewrite | The compiler's Convention has only registers so far |  |
| [named-argument-checking-context-loss](../../issues/named-argument-checking-context-loss.md) | rewrite **L** | Ordinary parameters cannot be named in a call any more |  |
| [named-arrow-captured-by-pi-constructor](../../issues/named-arrow-captured-by-pi-constructor.md) | keep | still true, tried again |  |
| [names-into-namespaces](../../issues/names-into-namespaces.md) | rewrite **L** | list functions are no methods any more, which is the largest part of it |  |
| [nat-divmod-literal-unary](../../issues/nat-divmod-literal-unary.md) | close: done | 4294967295 % 2^32 and 2^130 % 2^65 check by Refl() | Run on 2026-12-24; crates/k1-arena/src/nat.rs, docs/kernel/k1-fast-kernel-design.md §4 |
| [nat-gcd-and-modular-arithmetic](../../issues/nat-gcd-and-modular-arithmetic.md) | rewrite | Never written; reworded without the ranking and with today's files. |  |
| [nat-times-sealed-in-refl](../../issues/nat-times-sealed-in-refl.md) | keep **M** | Still refused today; whether Nat times should compute is a question for Minus. |  |
| [nat-wide-evaluation](../../issues/nat-wide-evaluation.md) | close: done | pow(2, 20000), the width of 2^2045 and dividing 2^1050 by 10^300 all check by Refl() in about a second; omega on large literals is a tactics issue of its own | lib/std/num/nat.hthr (pow, pow_sq, ldiv, width, isqrt) |
| [native-allocator-cost](../../issues/native-allocator-cost.md) | merge into [native-certificate-whole-program-evaluations](../../issues/native-certificate-whole-program-evaluations.md) | One issue for the cost of compiling |  |
| [native-arena-cell-codecs](../../issues/native-arena-cell-codecs.md) | merge into [datarepr-separation](../../issues/datarepr-separation.md) | Lists of any type and trees in cells are in the target |  |
| [native-arena-mmap](../../issues/native-arena-mmap.md) | merge into [arena-handles-push-and-new-vec](../../issues/arena-handles-push-and-new-vec.md) | Asking Linux for memory is a line of the target |  |
| [native-assembler-builder](../../issues/native-assembler-builder.md) | close: can't come up | It was about writing the old compiler's code by hand with counted labels; labels are placed by one step now | docs/native/compiler-design.md §10, the stages: lib/native/machine/place.hthr gives each label its place |
| [native-certificate-whole-program-evaluations](../../issues/native-certificate-whole-program-evaluations.md) | rewrite | One issue for the cost of compiling and checking, with today's numbers and the old mistakes |  |
| [native-compile-correct-proof-forms](../../issues/native-compile-correct-proof-forms.md) | close: can't come up | It wanted 2,158 lines of the old proof written with newer tactics; that proof is replaced and not ported | docs/native/compiler-design.md §18: a proof file for each code shape is left behind |
| [native-compile-stat](../../issues/native-compile-stat.md) | merge into [linux-syscall-trace-model](../../issues/linux-syscall-trace-model.md) | One more system call for the same model |  |
| [native-compiled-code-shape](../../issues/native-compiled-code-shape.md) | merge into [function-ir-values-in-kept-registers](../../issues/function-ir-values-in-kept-registers.md) | Values over statements belong there; copying by words is in bytes-level-copy-and-halfwords |  |
| [native-constant-time](../../issues/native-constant-time.md) | rewrite **L** | Alive; stated for the new machine views. The old first statement is gone |  |
| [native-decimal-io-proved](../../issues/native-decimal-io-proved.md) | merge into [native-proven-formatting-api](../../issues/native-proven-formatting-api.md) | Proving those two functions is the core of the new text |  |
| [native-differential-harness](../../issues/native-differential-harness.md) | rewrite **L** | A run against C was done once by hand; the old tests for a hundred functions are gone |  |
| [native-emission-context](../../issues/native-emission-context.md) | close: can't come up | It tidied the arguments of the old statement compiler, which has no counterpart: each stage is one function with one theorem | docs/native/compiler-design.md §10, the stages, and what each gives the next |
| [native-emission-join-liveness](../../issues/native-emission-join-liveness.md) | merge into [native-certificate-whole-program-evaluations](../../issues/native-certificate-whole-program-evaluations.md) | One issue for the cost of compiling; its numbers are kept there |  |
| [native-emission-membership-scans](../../issues/native-emission-membership-scans.md) | merge into [native-certificate-whole-program-evaluations](../../issues/native-certificate-whole-program-evaluations.md) | One issue for the cost of compiling; its numbers are kept there |  |
| [native-emission-total](../../issues/native-emission-total.md) | merge into [function-ir-branch-arms-meet-by-placement](../../issues/function-ir-branch-arms-meet-by-placement.md) | The wish that emission can't fail is the theorem of that issue |  |
| [native-function-emission-in-parts](../../issues/native-function-emission-in-parts.md) | merge into [native-certificate-whole-program-evaluations](../../issues/native-certificate-whole-program-evaluations.md) | Checking a function in parts is a goal there |  |
| [native-gates-start-when-their-images-exist](../../issues/native-gates-start-when-their-images-exist.md) | close: can't come up | No test waits for stored library results of a native world | docs/native/compiler-design.md §16: compiled programs are checked as ordinary modules of lib/native; crates/k1-modules/src/schedule.rs: the library is checked by threads of one process, and an importer starts when its imports are ready |
| [native-gprs-writes-not-canonical](../../issues/native-gprs-writes-not-canonical.md) | close: done | The registers are a record now, and the frame's proofs go by register number | lib/x86/Thread/View.hthr and lib/native/machine/frame.hthr; slots are reached from the stack pointer, so no scratch register is written |
| [native-homes-read-in-place](../../issues/native-homes-read-in-place.md) | merge into [function-ir-values-in-kept-registers](../../issues/function-ir-values-in-kept-registers.md) | Reading an operand where it lies is how the new way down works; the rest is the plan |  |
| [native-library-exports-design](../../issues/native-library-exports-design.md) | merge into [elf64-structured-image](../../issues/elf64-structured-image.md) | Exporting functions to C and Rust is owned there |  |
| [native-linked-gate-fails-under-load](../../issues/native-linked-gate-fails-under-load.md) | close: can't come up | The test compared committed assembly with four compilers' output; both are gone | docs/native/compiler-design.md §12: the bytes are a value in Heather with a theorem, so no separate run of a compiler has to agree with a committed file; memory use of tests is bounded in scripts/run-test-binaries |
| [native-linked-memory-margin](../../issues/native-linked-memory-margin.md) | close: can't come up | The four large compiler processes are gone; running tests are now counted by memory | docs/native/compiler-design.md §12 (bytes proved inside lib/native, no separate compiler process); scripts/run-test-binaries starts a program only if its last peak fits |
| [native-loop-sets-by-loop](../../issues/native-loop-sets-by-loop.md) | merge into [function-ir-values-in-kept-registers](../../issues/function-ir-values-in-kept-registers.md) | The old allocator's shared sets are a warning there |  |
| [native-one-compiler](../../issues/native-one-compiler.md) | close: can't come up | There is one path now, which is what Minus asked for before exporting (2026-11-11). Calls and export have their own issues | docs/native/compiler-design.md §2: one path from a function to its bytes; x86-calls-stack-frames, elf64-structured-image |
| [native-owned-cold-images-oom](../../issues/native-owned-cold-images-oom.md) | close: can't come up | It was the old ownership checker's library loaded by one process under 6 GiB | docs/language/ownership-k1-design.md replaces that library; crates/k1-modules/src/schedule.rs: the library is checked by threads of one process and modules are loaded by need (crates/k1-modules/README.md) |
| [native-procedure-contracts](../../issues/native-procedure-contracts.md) | merge into [x86-calls-stack-frames](../../issues/x86-calls-stack-frames.md) | Calls belong to that issue; a missing negative test and register sets are kept |  |
| [native-procedures-write-elf-capacity](../../issues/native-procedures-write-elf-capacity.md) | merge into [native-certificate-whole-program-evaluations](../../issues/native-certificate-whole-program-evaluations.md) | Checking a program in parts is a goal there |  |
| [native-process-fixed-cost](../../issues/native-process-fixed-cost.md) | close: can't come up | No process per program loads a stored native world any more | docs/native/compiler-design.md §16: programs are ordinary modules checked in one run; an unchanged module isn't opened (crates/k1-modules/tests/receipts.rs, only_what_changed_is_opened) |
| [native-proven-formatting-api](../../issues/native-proven-formatting-api.md) | rewrite **L** | The compiled number routines are gone; the specification is left |  |
| [native-reader-one-loop-for-all-values](../../issues/native-reader-one-loop-for-all-values.md) | keep | Already about today, with the four cases and the wanted result; belongs to part B |  |
| [native-register-moves-and-convention](../../issues/native-register-moves-and-convention.md) | merge into [function-ir-values-in-kept-registers](../../issues/function-ir-values-in-kept-registers.md) | Direct moves exist; a convention of our own is kept there |  |
| [native-run-lemmas-bundled](../../issues/native-run-lemmas-bundled.md) | close: can't come up | It tidied proofs about the old statement compiler; the new stages have one theorem each | docs/native/compiler-design.md §10, the stages, and what each gives the next |
| [native-secret-erasure](../../issues/native-secret-erasure.md) | rewrite | Alive; stated for the new compiler |  |
| [native-slot-allocator-refl-fuel](../../issues/native-slot-allocator-refl-fuel.md) | merge into [native-certificate-whole-program-evaluations](../../issues/native-certificate-whole-program-evaluations.md) | One issue for the cost of compiling |  |
| [native-sort-gate-rail](../../issues/native-sort-gate-rail.md) | close: can't come up | Checking sort's certificate of machine code took 26 minutes; that certificate is gone | docs/native/compiler-design.md §8 and §12: a compiled routine's theorem comes from proved passes, not from a certificate computed for each program; sort is planned in §16, part E |
| [native-statement-clobbers](../../issues/native-statement-clobbers.md) | merge into [function-ir-values-in-kept-registers](../../issues/function-ir-values-in-kept-registers.md) | What each step really changes is known today (assign, Touches); choosing by it belongs there |  |
| [native-store-reloads-its-byte](../../issues/native-store-reloads-its-byte.md) | close: done | A store is one instruction, and nothing is loaded after it | lib/native/machine/ins.hthr, store; docs/native/compiler-design.md §10, the table of costs |
| [native-syscall-model](../../issues/native-syscall-model.md) | merge into [linux-syscall-trace-model](../../issues/linux-syscall-trace-model.md) | Its wish, one theorem for all calls, is in the new text |  |
| [native-target-minimal-system-assumptions](../../issues/native-target-minimal-system-assumptions.md) | merge into [linux-syscall-trace-model](../../issues/linux-syscall-trace-model.md) | The same model, with fewer assumptions |  |
| [native-tool-test-cold-certificate-rail](../../issues/native-tool-test-cold-certificate-rail.md) | close: can't come up | The certificate of cat, checked by the kernel for each program, is gone | docs/native/compiler-design.md §8 and §12: proved passes instead of a certificate per program; programs like cat are §16, part G |
| [native-vector-instructions](../../issues/native-vector-instructions.md) | rewrite | The model has them now; the proofs' view and the compiler don't |  |
| [native-word-fuel-per-word](../../issues/native-word-fuel-per-word.md) | close: done | Fuel no longer ends word code early: 10,000 steps of a shift, an xor and an add check in one Refl() | Run on 2026-12-24; crates/k1-arena/src/words.rs, docs/kernel/k1-fast-kernel-design.md §9 |
| [native-write-elf-join-liveness](../../issues/native-write-elf-join-liveness.md) | merge into [native-certificate-whole-program-evaluations](../../issues/native-certificate-whole-program-evaluations.md) | The same cost at joins, in the other of the two old compilers |  |
| [natlit-in-code-is-not-its-unary-spelling](../../issues/natlit-in-code-is-not-its-unary-spelling.md) | close: can't come up | K1 has no quoted code, so nothing can tell a literal from its successors | docs/kernel/k1-spec.md §2. Literals and successors check as equal, run on 2026-12-24 |
| [nested-goal-discharge](../../issues/nested-goal-discharge.md) | close: done | A named goal can be filled with another one | Program checked 2026-12-24: `?p; ?p := ?q; ?q := by omega;` proves `n + 0 = n`; docs/language/working-on-goals-design.md |
| [nested-inductives-container-fields](../../issues/nested-inductives-container-fields.md) | rewrite **L** | A list of children is refused, and the old container field is gone |  |
| [nested-type-application-elaboration-cost](../../issues/nested-type-application-elaboration-cost.md) | close: done | Checking time does not grow with the nesting depth | Measured 2026-12-24 at depth 10, 20, 40 and 80 of `Option<Option<…>>`: 0.3 to 0.5 s each, all of it start-up; crates/elab-v2-arena/src/solve.rs |
| [norm-num-float-values](../../issues/norm-num-float-values.md) | rewrite **L** | norm_num is gone and nothing decides every closed claim; the proved engine is unused. |  |
| [notation-extensibility](../../issues/notation-extensibility.md) | rewrite | the rule stands, and symbols now belong to functions and fields by `as` |  |
| [nullary-call-spells-without-parens](../../issues/nullary-call-spells-without-parens.md) | close: can't come up | The printed form can be typed in again now | crates/elab-v2-arena/README.md. Program checked 2026-12-24: with `fn zero2() → Nat { 0 }`, `use2(zero2)` means the same as `use2(zero2())` |
| [number-in-a-nested-generic-call-k1](../../issues/number-in-a-nested-generic-call-k1.md) | keep | Tried again: still refused |  |
| [number-pattern-depth](../../issues/number-pattern-depth.md) | rewrite | Still true; the numbers brought up to date |  |
| [numeral-arm-fixes-nat-before-the-other-arm](../../issues/numeral-arm-fixes-nat-before-the-other-arm.md) | rewrite | still true, with an example of today |  |
| [numeral-linked](../../issues/numeral-linked.md) | rewrite | Alive; the old crate that it named is gone |  |
| [numeral-stack-depth](../../issues/numeral-stack-depth.md) | close: done | Numbers are a count and a rest; 2^65 as a literal and 2^65536 as a value check | Run on 2026-12-24; crates/k1-arena/src/nat.rs |
| [omega-bv-omega-cutsat-subsumption](../../issues/omega-bv-omega-cutsat-subsumption.md) | merge into [omega-dark-grey-shadows](../../issues/omega-dark-grey-shadows.md) | The Rust code it wanted to delete is gone; what is left is to connect the proved CutSat. |  |
| [omega-certificate-bare-nil](../../issues/omega-certificate-bare-nil.md) | close: done | The example passes: omega builds the proof as a term and doesn't print Nil. | crates/k1-omega/src/replay.rs builds terms; I ran: theorem t(xs: List<Nat>, w: Nat): w <= w + len(xs) { match xs { Nil => by omega, Cons(_, _) => by omega } } and it checks |
| [omega-certificate-long-equation-chains](../../issues/omega-certificate-long-equation-chains.md) | merge into [omega-performance-telemetry](../../issues/omega-performance-telemetry.md) | The old certificate text is gone; the 64-step chain stays as a case to measure. |  |
| [omega-closes-arbitrary-goal-by-contradiction](../../issues/omega-closes-arbitrary-goal-by-contradiction.md) | rewrite **L** | Reads less than the old one did: no or, and, iff goals, no Bool tests, no Int, no facts by hand. |  |
| [omega-dark-grey-shadows](../../issues/omega-dark-grey-shadows.md) | rewrite **L** | The gap is still there, and the proved CutSat that closed it is in lib but not connected. |  |
| [omega-div-mod-goal-cost](../../issues/omega-div-mod-goal-cost.md) | rewrite **L** | Now it fails instead of being slow: false counterexamples for / and % and for large numbers. |  |
| [omega-guard-opens-recursion-and-case-arms](../../issues/omega-guard-opens-recursion-and-case-arms.md) | merge into [omega-closes-arbitrary-goal-by-contradiction](../../issues/omega-closes-arbitrary-goal-by-contradiction.md) | Same need: read tests that return a Bool. ground does it today, omega doesn't. |  |
| [omega-guard-reads-nat-match](../../issues/omega-guard-reads-nat-match.md) | merge into [omega-closes-arbitrary-goal-by-contradiction](../../issues/omega-closes-arbitrary-goal-by-contradiction.md) | Same need: a guard that is a match on a Nat. ground does it today, omega doesn't. |  |
| [omega-max-min-sweep](../../issues/omega-max-min-sweep.md) | rewrite | omega splits max and min today, the clean-up of the library remains. |  |
| [omega-nested-lambda-aux-context-error](../../issues/omega-nested-lambda-aux-context-error.md) | close: done | omega under a lambda works, and no helper definition is lifted out of the context any more. | crates/k1-omega/src/replay.rs; I ran: theorem t: ∀ a, b: Nat, a < b → a <= b { λ a b h => by omega } and it checks |
| [omega-performance-telemetry](../../issues/omega-performance-telemetry.md) | rewrite | Costs per family aren't measured today; now says which programs crates/k1-bench needs. |  |
| [omega-property-testing](../../issues/omega-property-testing.md) | rewrite **L** | The generated systems went with the old tests; today's tests are written by hand. |  |
| [omega-renders-member-by-base-name](../../issues/omega-renders-member-by-base-name.md) | close: done | omega no longer prints names and reads them back, so none can be unbound. | crates/k1-omega/src/replay.rs builds terms; I ran a goal over len(xs) and one over an opaque f(k), both check |
| [omega-sums-through-instances](../../issues/omega-sums-through-instances.md) | close: done | `omega` reads a sum through any instance that computes to the one of `Nat`. | Tried on 2026-12-24 with the current checker: a sum over `x86::Std::Nat` is proved. crates/elab-v2-arena/src/omega.rs |
| [one-algebra-hierarchy](../../issues/one-algebra-hierarchy.md) | keep | instances for `CReal` and the `Algebra` namespace are left |  |
| [one-sided-respects-sweep](../../issues/one-sided-respects-sweep.md) | rewrite | The Rat lemmas exist and most places use them; about 30 places and CReal are left |  |
| [one-spelling-pass](../../issues/one-spelling-pass.md) | keep | the pass over the library is still to come |  |
| [one-unfold-to-primitive](../../issues/one-unfold-to-primitive.md) | close: can't come up | The seventeen reduction walks went with the old elaborator | crates/elab-v2-arena/README.md: one head reduction with a limit; crates/elab-v2-arena/src/conversion.rs |
| [open-component-refinement](../../issues/open-component-refinement.md) | merge into [named-abi-contracts](../../issues/named-abi-contracts.md) | A question about the same thing: what a calling convention is |  |
| [open-payload-shift-copies](../../issues/open-payload-shift-copies.md) | close: can't come up | Arguments aren't copied into bodies any more: evaluation keeps the body and a list of what each variable stands for | docs/kernel/k1-fast-kernel-design.md §6; the growth test has rows of lets |
| [operation-indexed-classes](../../issues/operation-indexed-classes.md) | rewrite | built; what is left is finding the monoid and the operation, and ring at a second ring |  |
| [operators-for-any-class](../../issues/operators-for-any-class.md) | keep | three points are left |  |
| [optimizer-as-refinement](../../issues/optimizer-as-refinement.md) | close: done | A step gives new code with a proof that it does the same, and steps compose, without a second set of theorems | lib/native/knowledge.hthr, Improved and after |
| [optimizer-constant-index-recognisers](../../issues/optimizer-constant-index-recognisers.md) | merge into [bytes-level-passes](../../issues/bytes-level-passes.md) | Its case is a warning in the optimizer issue |  |
| [optimizer-rules-as-theorems](../../issues/optimizer-rules-as-theorems.md) | rewrite **L** | The word rule is accepted and does nothing today; the old compiler used such theorems |  |
| [optimizer-search-compile-cost](../../issues/optimizer-search-compile-cost.md) | merge into [native-certificate-whole-program-evaluations](../../issues/native-certificate-whole-program-evaluations.md) | One issue for the cost of compiling; its measurement is kept there |  |
| [order-hierarchy-across-universes](../../issues/order-hierarchy-across-universes.md) | rewrite | Preorder1 is still there; classes over any universe now exist, which was the missing part |  |
| [ordered-field-replay-gap](../../issues/ordered-field-replay-gap.md) | close: can't come up | It needed two modules that import each other, which is refused now | crates/k1-modules/src/files.rs reports the import cycle (tried); crates/k1-modules/src/receipt.rs uses a stored module whole or checks it whole |
| [outer-namespace-bounds](../../issues/outer-namespace-bounds.md) | close: can't come up | Definitions have fixed numbers and are never shifted, so there is nothing to skip | docs/kernel/k1-spec.md §2 |
| [owned-behavioral-proof-ergonomics](../../issues/owned-behavioral-proof-ergonomics.md) | rewrite **L** | The goal and the list of friction are alive; the names were of the old checker and tactics |  |
| [owned-div-rem-and-stack-arrays](../../issues/owned-div-rem-and-stack-arrays.md) | rewrite **L** | Division is done; stack arrays worked in the old toolchain and are refused today |  |
| [owned-ergonomics-and-magick](../../issues/owned-ergonomics-and-magick.md) | merge into [owned-behavioral-proof-ergonomics](../../issues/owned-behavioral-proof-ergonomics.md) | An umbrella over closed or separately filed issues; its aim is in the target |  |
| [owned-fn-source-pin](../../issues/owned-fn-source-pin.md) | close: done | Every function that by read takes comes with the theorem that the code returns what it returns | lib/native/program.hthr; docs/native/compiler-design.md §7; crates/k1-cli/tests/native_read.rs |
| [owned-for-first-declaration-list-type](../../issues/owned-for-first-declaration-list-type.md) | close: done | A module may start with a function that has a for | crates/k1-cli/tests/loops.hthr; tried a file whose first function is `for x in xs { t := t + x; }` |
| [owned-io-argv](../../issues/owned-io-argv.md) | merge into [effects-uniqueness-surface](../../issues/effects-uniqueness-surface.md) | Arguments and opening a named file are step 2 of the target |  |
| [owned-io-level2-world](../../issues/owned-io-level2-world.md) | merge into [io-program-whole-theorem](../../issues/io-program-whole-theorem.md) | The same gap: nothing tied the reads and writes of the source to those of the code |  |
| [owned-loop-overhead](../../issues/owned-loop-overhead.md) | merge into [machine-code-speed-tools](../../issues/machine-code-speed-tools.md) | The loop that it measured is the first routine such a script should compare |  |
| [owned-packed-records-followups](../../issues/owned-packed-records-followups.md) | rewrite **L** | Lists of records and choices compiled in the old toolchain and are refused by the new reader |  |
| [owned-sort-u64-linking-cost](../../issues/owned-sort-u64-linking-cost.md) | merge into [native-reader-one-loop-for-all-values](../../issues/native-reader-one-loop-for-all-values.md) | The sort can't be compiled until its loop is read once |  |
| [owned-table-after-routine](../../issues/owned-table-after-routine.md) | rewrite **L** | The reader takes tables; the machine stage has no place for them, and the old toolchain did |  |
| [owned-wide-guarded-reads-cost](../../issues/owned-wide-guarded-reads-cost.md) | rewrite | Still true in the new back end: 16 tested reads run the kernel out of steps, 12 pass |  |
| [ownership-branch-on-object-length](../../issues/ownership-branch-on-object-length.md) | merge into [ownership-checker](../../issues/ownership-checker.md) | The rule it asks for is in the target: a test on the buffer's own length |  |
| [ownership-checker](../../issues/ownership-checker.md) | rewrite **L** | The need is alive; the proposed design for part E replaces the old checker |  |
| [ownership-checker-several-objects](../../issues/ownership-checker-several-objects.md) | merge into [rt-several-written-spans](../../issues/rt-several-written-spans.md) | Whole buffers are done in the sketch of the new design; what is left are parts |  |
| [ownership-coded-values](../../issues/ownership-coded-values.md) | close: can't come up | An experiment about tagging values for the old checker's meaning | docs/language/ownership-k1-design.md §8, 'The old work, part by part': the check runs on code, where values are numbered and need no tag |
| [ownership-discipline-over-code](../../issues/ownership-discipline-over-code.md) | merge into [ownership-checker](../../issues/ownership-checker.md) | The direction it recorded is now the design of part E |  |
| [ownership-end-to-end-slice](../../issues/ownership-end-to-end-slice.md) | close: can't come up | It joined three old layers that are gone; the new back end works on bytes already | docs/language/ownership-k1-design.md §8, 'The old work, part by part': placement is dropped, lib/native/machine/shows.hthr does the bytes |
| [ownership-interfaces](../../issues/ownership-interfaces.md) | close: can't come up | Modules of the old checker; the new check works on the compiler's own language | docs/language/ownership-k1-design.md §8, 'The old work, part by part': body, shape and level2 are dropped or done again in 160 lines |
| [ownership-join-chain-cost](../../issues/ownership-join-chain-cost.md) | merge into [limits-flag](../../issues/limits-flag.md) | Not about ownership: a chain of lets with if runs the elaborator out of fuel |  |
| [ownership-long-lived-local](../../issues/ownership-long-lived-local.md) | close: can't come up | A lookup cost in the old checker's list of locals; values are numbered in a table now | docs/native/compiler-design.md §6: values are in a table |
| [ownership-pin-after-join](../../issues/ownership-pin-after-join.md) | merge into [ownership-checker](../../issues/ownership-checker.md) | The rule it asks for is in the target: the code after an if goes on working |  |
| [ownership-sound-consolidate](../../issues/ownership-sound-consolidate.md) | close: can't come up | It rearranged the old soundness proof, which is dropped | docs/language/ownership-k1-design.md §8, 'The old work, part by part': sound* is dropped, the new invariant has four lines (§6) |
| [ownership-soundness-oracle](../../issues/ownership-soundness-oracle.md) | rewrite **L** | The design keeps the idea for step 5 (parts of a buffer); nothing like it exists today |  |
| [ownership-world-depth-zero-postconditions](../../issues/ownership-world-depth-zero-postconditions.md) | merge into [ownership-checker](../../issues/ownership-checker.md) | The lesson is in the target: no code means no run |  |
| [ownership-write-bounds](../../issues/ownership-write-bounds.md) | merge into [ownership-checker](../../issues/ownership-checker.md) | The rule it asks for is in the target: a write owes its bound |  |
| [parallel-checking-and-caching](../../issues/parallel-checking-and-caching.md) | rewrite **M** | Most of the design is built; what is left is sharing and replaying results |  |
| [parallel-kernel-gate](../../issues/parallel-kernel-gate.md) | close: done | Proofs of one module are checked on several threads, with the statements taken as written | crates/k1-modules/src/together.rs and crates/k1-modules/README.md, Several threads on one module: a theorem is taken as stated while another thread proves it, and one thread repeats the module if anything differs |
| [parallel-test-memory-headroom-under-heavy-prefixes](../../issues/parallel-test-memory-headroom-under-heavy-prefixes.md) | close: done | Each start looks at free memory and what running tests may still need | scripts/run-test-binaries: RESERVE, the last recorded peak of each binary, and the check against available memory before every start |
| [parameter-defaults-mention-type-parameters](../../issues/parameter-defaults-mention-type-parameters.md) | close: done | The program checks | Program checked 2026-12-24: `fn f<A>(x: A, xs: List<A> := Nil::<A>) → Nat`, and with plain `Nil`; crates/elab-v2-arena/src/defaults.rs |
| [parameter-modes-later](../../issues/parameter-modes-later.md) | merge into [lending-in-k1](../../issues/lending-in-k1.md) | Two elements at once is step 3 of the target; conditions that lend and dropped answers work |  |
| [parametric-type-families](../../issues/parametric-type-families.md) | close: done | Settled by the new kernel: `Option` is a function from types to types | Program checked 2026-12-24: `fn app<M: Sort → Sort>(x: M(Nat)) → M(Nat)` used as `app::<Option>(Some(3))` |
| [parser-cached-cursor-cost](../../issues/parser-cached-cursor-cost.md) | rewrite | Still drop at each step: 400 digits run out of steps today; one issue for speed and position type |  |
| [parser-canonical-printers](../../issues/parser-canonical-printers.md) | rewrite | Never built; the library it builds on is in lib/std/parse |  |
| [parser-certificate-ergonomics](../../issues/parser-certificate-ergonomics.md) | merge into [sequence-parser-source](../../issues/sequence-parser-source.md) | Shorter proofs about parsers are on the target's list |  |
| [parser-certified-composition-cost](../../issues/parser-certified-composition-cost.md) | merge into [parser-cached-cursor-cost](../../issues/parser-cached-cursor-cost.md) | The cost was measured in the deleted elaborator; measuring it again is a point of the target |  |
| [parser-certified-repetition](../../issues/parser-certified-repetition.md) | merge into [sequence-parser-source](../../issues/sequence-parser-source.md) | many and some still say only that they go forward; it is on the target's list |  |
| [parser-client-boilerplate-shapes](../../issues/parser-client-boilerplate-shapes.md) | merge into [sequence-parser-source](../../issues/sequence-parser-source.md) | The repeated proof per kind of token is on the target's list |  |
| [parser-commitment-interface](../../issues/parser-commitment-interface.md) | merge into [parser-contextual-diagnostics](../../issues/parser-contextual-diagnostics.md) | The names commit and attempt are a section of the target |  |
| [parser-contextual-diagnostics](../../issues/parser-contextual-diagnostics.md) | rewrite | Errors are still a position and numbers; the naming of commit joins it |  |
| [parser-dependent-format-client](../../issues/parser-dependent-format-client.md) | merge into [sequence-parser-source](../../issues/sequence-parser-source.md) | The length-prefixed format is one of the target's two programs |  |
| [parser-source-index-representation](../../issues/parser-source-index-representation.md) | merge into [parser-cached-cursor-cost](../../issues/parser-cached-cursor-cost.md) | What ties a position to its input is a point of the target |  |
| [partial-fn-event-spelling](../../issues/partial-fn-event-spelling.md) | merge into [partial-functions-coinductive](../../issues/partial-functions-coinductive.md) | A detail of the surface of partial fn, which is gone |  |
| [partial-functions-coinductive](../../issues/partial-functions-coinductive.md) | rewrite **M** **L** | partial has no meaning now, and a newer design proposes Run for loops: which one? |  |
| [partial-type-application](../../issues/partial-type-application.md) | close: done | Some type arguments can be written and the rest left out | Program checked 2026-12-24: `zip2::<_, Bool>(xs, ys)` and `zip2::<Nat>(xs, ys)` |
| [paths-as-steps-retire-workarounds](../../issues/paths-as-steps-retire-workarounds.md) | close: can't come up | It planned a clean-up around steps, which the new design drops; the path files that are left stand alone | docs/language/ownership-k1-design.md §8: steps and atom become a statement about spans |
| [per-instantiation-projection-boundaries](../../issues/per-instantiation-projection-boundaries.md) | close: can't come up | Reading a field is one kernel step and needs no name per type | docs/kernel/k1-spec.md: records have projections and η |
| [perf-dashboard](../../issues/perf-dashboard.md) | close: done | One command records and shows what is slow and where it comes from | scripts/perf writes a page with the slowest modules and declarations; perf/README.md, From the whole to one declaration; perf/history.jsonl |
| [perf-instrumentation-consolidation](../../issues/perf-instrumentation-consolidation.md) | close: done | One layer of timers serves the whole checker | crates/trace/src/lib.rs, used by the elaborator, tactics and kernels; heather check --timings and --profile (crates/k1-cli/README.md) |
| [perf-profile-build-target](../../issues/perf-profile-build-target.md) | close: done | One command builds with frame pointers and shows the Rust functions | perf/README.md: scripts/perf functions NAME and scripts/perf functions --of FUNCTION, implemented in scripts/perf |
| [perf-tracking-consistent-environment](../../issues/perf-tracking-consistent-environment.md) | rewrite **L** | scripts/perf measures well, but only when someone thinks of it |  |
| [perform-call-heaviest-declaration](../../issues/perform-call-heaviest-declaration.md) | close: can't come up | The theorem was replaced in the old compiler and then deleted with it | docs/native/compiler-design.md §14, Calls: a routine that calls uses the other's theorem, so no theorem about a whole call is computed; perf/README.md, Why a declaration is slow, lists the slowest of today |
| [persistent-certified-fact-cache](../../issues/persistent-certified-fact-cache.md) | rewrite | Still only an idea; short now, with today's cache and what to measure first. |  |
| [pipeline-operator](../../issues/pipeline-operator.md) | keep **M** | `x \|> f`: a small idea that nobody needed yet; I would close it |  |
| [place-check-name-lookup-cost](../../issues/place-check-name-lookup-cost.md) | close: can't come up | A cost inside the old check; the rule 'names in a map, linear cost' is in ownership-checker | docs/language/ownership-k1-design.md §8, 'The old work, part by part': checker.hthr is done again, simpler |
| [place-complete-inlined-loops](../../issues/place-complete-inlined-loops.md) | close: can't come up | About the old placement proof and its inlined loop functions | docs/language/ownership-k1-design.md §8, 'The old work, part by part': placement and place_complete are dropped; a loop is a label (§2) |
| [placement-body-recases-place](../../issues/placement-body-recases-place.md) | close: can't come up | About how one old proof file was arranged | docs/language/ownership-k1-design.md §8, 'The old work, part by part': placement is dropped |
| [planner-branch-output-from-call](../../issues/planner-branch-output-from-call.md) | merge into [function-ir-branch-arms-meet-by-placement](../../issues/function-ir-branch-arms-meet-by-placement.md) | One of the programs that the old planner refused; kept as a test there |  |
| [plus-before-first-decreases](../../issues/plus-before-first-decreases.md) | keep | The example is still refused with the checker of 2026-12-24. |  |
| [polynomial-functor-interfaces](../../issues/polynomial-functor-interfaces.md) | rewrite | Open research idea; names brought up to today |  |
| [pos-sugar-library-adoption](../../issues/pos-sugar-library-adoption.md) | merge into [positivity-evidence](../../issues/positivity-evidence.md) | Adopting the sugar in the library is the last step of the one issue on positive arguments |  |
| [positive-refinement-type](../../issues/positive-refinement-type.md) | merge into [positivity-evidence](../../issues/positivity-evidence.md) | The real type of positive numbers is now a part of the one issue on positive arguments |  |
| [positivity-evidence](../../issues/positivity-evidence.md) | rewrite **L** | The search rules, Pos<Nat> and positivity are all gone; one issue for the whole need, with Minus's decisions |  |
| [power-series-evaluation](../../issues/power-series-evaluation.md) | rewrite | Never written and still wanted; names and paths updated. |  |
| [pr-affected-runtime-readers](../../issues/pr-affected-runtime-readers.md) | merge into [testing-architecture](../../issues/testing-architecture.md) | Tests that read files at run time matter only for a new choice of tests |  |
| [pr-affected-sentinel-miss-report](../../issues/pr-affected-sentinel-miss-report.md) | merge into [testing-architecture](../../issues/testing-architecture.md) | Same need: check the choice of tests against the nightly run |  |
| [pr-lane-prelude-change-images](../../issues/pr-lane-prelude-change-images.md) | close: can't come up | There is no built-in prelude and no run that accepts outdated results | crates/k1-modules/README.md: every file imports what it uses; crates/k1-modules/src/receipt.rs: a module whose imports changed is always checked again |
| [prelude-clone-cost-grew](../../issues/prelude-clone-cost-grew.md) | close: can't come up | Nothing clones an elaborator with a loaded prelude any more | crates/k1-modules/README.md: a module starts from the interfaces of its imports |
| [prelude-option-and-friends](../../issues/prelude-option-and-friends.md) | merge into [question-mark-leaves-early](../../issues/question-mark-leaves-early.md) | `Option`, `Result` and `List` are in the library; `?` is what was left. |  |
| [presented-spaces-cantor-baire](../../issues/presented-spaces-cantor-baire.md) | rewrite | Never written and still wanted; names and paths updated. |  |
| [principle-found-proof-lifting-cost](../../issues/principle-found-proof-lifting-cost.md) | close: can't come up | It measured the generated principles of measured functions; if induct f(x) comes back they are designed anew. | docs/language/working-on-goals-design.md, section 5 (induct f(x) waits for verified programs) |
| [procedural-svg-logo](../../issues/procedural-svg-logo.md) | keep | Still wanted; the README shows the two PNG files |  |
| [proof-benchmark](../../issues/proof-benchmark.md) | keep | Still true: statements with holes, judged by the kernel |  |
| [proof-bodies-on-the-workers](../../issues/proof-bodies-on-the-workers.md) | close: done | Theorems of one module are elaborated on several threads | crates/k1-modules/src/together.rs: "Proving one module on several threads"; crates/k1-modules/src/schedule.rs chooses how many |
| [proof-carrying-function-analysis](../../issues/proof-carrying-function-analysis.md) | merge into [facts-on-demand](../../issues/facts-on-demand.md) | Analyses that a library adds, with proofs about one exact function, are wanted there |  |
| [proof-modularity-design](../../issues/proof-modularity-design.md) | rewrite | One part is built (`interface fn`); lists the parts that are missing |  |
| [proof-scale-abbreviations](../../issues/proof-scale-abbreviations.md) | rewrite | A name given in the claim works, but the proof does not know it |  |
| [proof-scripts-as-tac-blocks](../../issues/proof-scripts-as-tac-blocks.md) | close: can't come up | Decided the other way: a proof is an ordinary block, and by holds one tactic call. | docs/language/working-on-goals-design.md; docs/kernel/k1-expr-tactics-design.md |
| [proof-worlds](../../issues/proof-worlds.md) | rewrite **L** | The within syntax is gone, its library is here |  |
| [proof-worlds-indexed-wp](../../issues/proof-worlds-indexed-wp.md) | merge into [proof-worlds](../../issues/proof-worlds.md) | Further uses of the same block, listed there |  |
| [proof-worlds-multi-index-and-slack](../../issues/proof-worlds-multi-index-and-slack.md) | merge into [proof-worlds](../../issues/proof-worlds.md) | Further uses of the same block, listed there |  |
| [proof-worlds-native-wp](../../issues/proof-worlds-native-wp.md) | merge into [proof-worlds](../../issues/proof-worlds.md) | Further uses of the same block, listed there |  |
| [proof-worlds-paco-bisim](../../issues/proof-worlds-paco-bisim.md) | rewrite | Bisim and Eutt are defined differently now, the wish is the same |  |
| [proofs-from-the-context](../../issues/proofs-from-the-context.md) | rewrite **L** | One gap found: a test without a name is not used for an argument that is left out |  |
| [proofs-in-definitions-as-theorems](../../issues/proofs-in-definitions-as-theorems.md) | keep | Written for today on 2026-12-23 |  |
| [proofs-with-tactics-start-twice](../../issues/proofs-with-tactics-start-twice.md) | keep | Written for today on 2026-12-23 |  |
| [proposition-operators](../../issues/proposition-operators.md) | keep | `∃ x, P(x)` without a type is left |  |
| [pure-imperative-statements](../../issues/pure-imperative-statements.md) | rewrite **L** | break, continue, early return, ranges and slices worked in the old toolchain and are refused today |  |
| [qualified-recursive-call](../../issues/qualified-recursive-call.md) | keep | Tried again: same message |  |
| [quantifier-notation-in-type-arguments](../../issues/quantifier-notation-in-type-arguments.md) | close: done | `∃` and `∀` are read between `<` and `>`, with and without parentheses. | Tried on 2026-12-24 with the current checker: `Iff<n <= m, ∃ k: Nat, n + k = m>` checks and prints as `↔`. crates/syntax-v2/src/parser.rs |
| [random-walk-gaussian-state](../../issues/random-walk-gaussian-state.md) | rewrite | Never written and still wanted; names and paths updated. |  |
| [rat-not-cauchy-complete](../../issues/rat-not-cauchy-complete.md) | rewrite | The need is the same; the class and the root functions have new names. |  |
| [reachability-proof-relevance](../../issues/reachability-proof-relevance.md) | merge into [relation-combinator-shape](../../issues/relation-combinator-shape.md) | Hiding the step count of Star is one paragraph of the joint issue |  |
| [readme-and-presentation-upkeep](../../issues/readme-and-presentation-upkeep.md) | rewrite | Its list was about owned fn, bytes_level and old commands |  |
| [real-completeness-interfaces](../../issues/real-completeness-interfaces.md) | rewrite **L** | The completeness classes exist, but CReal is an instance of no class, so none of the analysis applies to the reals. |  |
| [real-functions-and-derivatives](../../issues/real-functions-and-derivatives.md) | rewrite **L** | Derivative, chain rule and mean value theorem are done over ordered fields; exp, log, sin and cos at reals were lost. |  |
| [real-log-expect-error-out-of-fuel](../../issues/real-log-expect-error-out-of-fuel.md) | close: done | A wrong claim of this shape, exp(1) against exp(0) for real numbers, is refused as a type mismatch at once | Run on 2026-12-24 with lib/std/analysis/real/exp.hthr. The test file itself is gone |
| [real-log-negative-control-kernel-fuel](../../issues/real-log-negative-control-kernel-fuel.md) | close: done | A wrong claim of this shape, exp(1) against exp(0) for real numbers, is refused as a type mismatch at once | Run on 2026-12-24 with lib/std/analysis/real/exp.hthr. The test file itself is gone |
| [real-number-foundation](../../issues/real-number-foundation.md) | merge into [real-presentation-comparison](../../issues/real-presentation-comparison.md) | The research was split into issues per form of the reals; only the closing recommendation was left. |  |
| [real-presentation-comparison](../../issues/real-presentation-comparison.md) | rewrite | One map exists now; it also takes over the closing recommendation of the foundation issue. |  |
| [rec-ga-runtime-telescope-check-decision](../../issues/rec-ga-runtime-telescope-check-decision.md) | close: can't come up | K1 has no recursion over code and no such table | docs/kernel/k1-spec.md §2 |
| [record-projection-defs-declaration-cost](../../issues/record-projection-defs-declaration-cost.md) | close: can't come up | Reading a field is one kernel step, so a big record needs no list of definitions | docs/kernel/k1-spec.md; records with 5 to 60 fields take 0.14 to 0.19 s (2026-12-24). The limit of 64 fields has its own issue |
| [record-relation-structural-comparison-cost](../../issues/record-relation-structural-comparison-cost.md) | close: can't come up | Records are declared types now and compare by name, then argument by argument; two of 40 fields are refused at once | docs/kernel/k1-spec.md §3; run on 2026-12-24 |
| [record-update-indexed-records](../../issues/record-update-indexed-records.md) | rewrite **L** | It worked at the end of the old toolchain and is refused today |  |
| [record-value-param-symbol](../../issues/record-value-param-symbol.md) | merge into [operation-indexed-classes](../../issues/operation-indexed-classes.md) **L** | A symbol for an operation parameter, for records instead of classes |  |
| [recursion-aliased-scrutinee-nested-match](../../issues/recursion-aliased-scrutinee-nested-match.md) | close: done | The recursion now means what is written | Program checked 2026-12-24: the function of the issue gives `[]` by `Refl()`, and the wrong value `[1]` is refused |
| [recursion-case-split-dependent-ih](../../issues/recursion-case-split-dependent-ih.md) | merge into [match-arm-equation-k1](../../issues/match-arm-equation-k1.md) | Its program is the fifth there |  |
| [recursion-meaning-check](../../issues/recursion-meaning-check.md) | rewrite **L** | Structural recursion has no checked equation any more, and a wrong meaning passes today |  |
| [reducer-step-frame-size](../../issues/reducer-step-frame-size.md) | close: can't come up | There is no step-by-step reducer; the evaluator keeps its stack on the heap | docs/kernel/k1-fast-kernel-design.md §6 |
| [reflect-tail-call-of-computation](../../issues/reflect-tail-call-of-computation.md) | close: done | A function that ends in the call of another lending function is read and compiles | lib/native/examples/lending.hthr; tried `set(&mut xs, 0, …)` as the last step, (compile_native f::native).ok = true |
| [reflect-world-in-carrier-record](../../issues/reflect-world-in-carrier-record.md) | merge into [effects-uniqueness-surface](../../issues/effects-uniqueness-surface.md) | A file inside a record is step 3 of the target |  |
| [refusal-tests-pin-their-reason](../../issues/refusal-tests-pin-their-reason.md) | rewrite | 171 checks in today's Rust tests still only say is_err |  |
| [regex-dfa-compiler](../../issues/regex-dfa-compiler.md) | rewrite **L** | The one-line declaration and the compiled matchers are gone |  |
| [regular-languages-by-derivatives](../../issues/regular-languages-by-derivatives.md) | rewrite | Meaning, derivatives, automata and longest match are proved; three theorems are left |  |
| [regular-perturbation-expansions](../../issues/regular-perturbation-expansions.md) | rewrite | Never written and still wanted; names and paths updated. |  |
| [rel-sym-swapped-blames-dictionary](../../issues/rel-sym-swapped-blames-dictionary.md) | close: done | A wrong use of symmetry is reported at the call, with both sides. | Tried on 2026-12-24 with the current checker: `K.symm(h)` the wrong way round prints `expected: b ≈ a` and `found: a ≈ b`, at the call |
| [relation-combinator-shape](../../issues/relation-combinator-shape.md) | rewrite | The relation library is there; its open small questions now stand in one issue |  |
| [relation-law-kit-demand](../../issues/relation-law-kit-demand.md) | merge into [relation-combinator-shape](../../issues/relation-combinator-shape.md) | The missing laws are listed in the joint issue |  |
| [relational-algebra-normalization](../../issues/relational-algebra-normalization.md) | merge into [monoid-normalisation](../../issues/monoid-normalisation.md) | Same wish: rearranging with associative, commutative and idempotent laws. |  |
| [relational-certificate-registration](../../issues/relational-certificate-registration.md) | close: done | register rw name; does this: checked rules, laws of classes, and facts in scope count too. | docs/language/working-on-goals-design.md, section 3 (Along ≈); crates/elab-v2-arena/src/registrations.rs |
| [relational-cross-branch-proofs](../../issues/relational-cross-branch-proofs.md) | merge into [setoid-auto-lifting](../../issues/setoid-auto-lifting.md) | One case of the same feature: the inputs take different branches. |  |
| [relational-derivation-cost](../../issues/relational-derivation-cost.md) | merge into [setoid-auto-lifting](../../issues/setoid-auto-lifting.md) | The cost of the same feature; the measured tool is gone. |  |
| [relational-derivation-diagnostics](../../issues/relational-derivation-diagnostics.md) | merge into [setoid-auto-lifting](../../issues/setoid-auto-lifting.md) | The messages of the same feature. |  |
| [relational-higher-order-derivation](../../issues/relational-higher-order-derivation.md) | merge into [setoid-auto-lifting](../../issues/setoid-auto-lifting.md) | One case of the same feature: functions as arguments and different relations on the way. |  |
| [relational-ordinary-branches](../../issues/relational-ordinary-branches.md) | merge into [setoid-auto-lifting](../../issues/setoid-auto-lifting.md) | One case of the same feature: if and match in the body. |  |
| [relational-recursive-derivation](../../issues/relational-recursive-derivation.md) | merge into [setoid-auto-lifting](../../issues/setoid-auto-lifting.md) | One case of the same feature: recursion along a list or a tree. |  |
| [relational-rewrite-controls](../../issues/relational-rewrite-controls.md) | close: done | Direction is -h, every place changes, and the message names the part that doesn't respect the relation. | docs/language/working-on-goals-design.md, section 3 (The rule, Refused); crates/k1-cli/tests/goals.rs |
| [relational-transfer-core](../../issues/relational-transfer-core.md) | rewrite | Parts exist in relation/props.hthr; one issue for the paused transfer work, with Minus's decision |  |
| [reprgen-recursive-child-via-embedding](../../issues/reprgen-recursive-child-via-embedding.md) | merge into [datarepr-separation](../../issues/datarepr-separation.md) | Its problem and its way out are in the target |  |
| [requires-placement-syntax](../../issues/requires-placement-syntax.md) | close: done | Decided and built: `<K: Ring>` for a class, a section for several declarations, a parameter for the rest. | docs/style-guide.md, "Class bounds and instances"; crates/elab-v2-arena/src/bounds.rs. Named bundles of parameters are [[structs-for-repeated-arguments]] and [[implicit-logical-assumptions]] |
| [resident-accepted-semantic-worlds](../../issues/resident-accepted-semantic-worlds.md) | merge into [declaration-slice-replay](../../issues/declaration-slice-replay.md) | One process answering many questions about unchanged imports is the same need |  |
| [resolution-candidate-fan-out](../../issues/resolution-candidate-fan-out.md) | close: done | Candidates are found by class and argument heads | crates/elab-v2-arena/src/instance.rs: one trie of instances, indexed by the class and the heads of its arguments; crates/elab-v2-arena/README.md says the same |
| [resolver-lookup-constant](../../issues/resolver-lookup-constant.md) | merge into [many-imports-rescope-names](../../issues/many-imports-rescope-names.md) | About the old lookup; the cost of names today is measured there |  |
| [restate-generic-analysis-with-numerals](../../issues/restate-generic-analysis-with-numerals.md) | close: done | The analysis files were written anew over the classes with 0, 1 and minus; writing 2 and e / 2 in them is a box in k1-math-notation | lib/std/analysis/sequence.hthr, lib/std/analysis/supremum.hthr, lib/std/analysis/closed_interval.hthr |
| [result-propagation-dependent-motives](../../issues/result-propagation-dependent-motives.md) | merge into [question-mark-leaves-early](../../issues/question-mark-leaves-early.md) | A corner of `?` in a branch with a written result type |  |
| [retire-angle-bracket-type-arguments](../../issues/retire-angle-bracket-type-arguments.md) | close: done | Type arguments keep `<…>`, and `Option(Nat)` is read as well, so no second form is needed. | Tried on 2026-12-24 with the current checker: `Or(Nat, Nat)` and `Option(Nat)` check as types. docs/style-guide.md writes `<…>` |
| [retire-braced-record-literal](../../issues/retire-braced-record-literal.md) | close: can't come up | Decided the other way: a struct is written `R { a: 1 }`. | docs/style-guide.md, "Construct structs with `Type { field: expr }`" |
| [return-tuple-follow-ups](../../issues/return-tuple-follow-ups.md) | rewrite **L** | Named results and results that are a part of an argument worked in the old toolchain, not today |  |
| [returning-loop-duplicate-access-image](../../issues/returning-loop-duplicate-access-image.md) | close: can't come up | The stored list of access paths doesn't exist; stored modules read back | crates/k1-store/tests/fuzz.rs, seeded_round_trips; crates/k1-modules/tests/project.rs, tactic_cache_rejects_corrupt_counts. A second run over lib/std has no miss |
| [review-by-trust-boundary](../../issues/review-by-trust-boundary.md) | rewrite | Reading what changed in statements is still wanted; now for the two K1 kernels and without the old contracts |  |
| [review-lint-redundant-motive-on-generated](../../issues/review-lint-redundant-motive-on-generated.md) | merge into [lint-roadmap](../../issues/lint-roadmap.md) | Its lesson, never to report generated code, is kept there. |  |
| [review-lints-cache-key](../../issues/review-lints-cache-key.md) | merge into [module-interface-schema-hardening](../../issues/module-interface-schema-hardening.md) | There are no lints to hide; the rule is that every setting is in the key |  |
| [rewrite-by-ih-after-unfolding](../../issues/rewrite-by-ih-after-unfolding.md) | merge into [rewrite-every-instance](../../issues/rewrite-every-instance.md) | Same tactic, point 2: the induction hypothesis fits only after one step of computing. |  |
| [rewrite-every-instance](../../issues/rewrite-every-instance.md) | rewrite **L** | rw covers any goal now, but a rule about every x changes one x; joined by six more gaps. |  |
| [rewrite-inherited-field-head](../../issues/rewrite-inherited-field-head.md) | merge into [rewrite-every-instance](../../issues/rewrite-every-instance.md) | Same tactic, point 5: a class operation at a known type isn't recognised. |  |
| [rewrite-matcher-on-unifier](../../issues/rewrite-matcher-on-unifier.md) | close: done | rw finds the values of a law with the general solver | crates/elab-v2-arena/src/tactics/step.rs. Programs checked 2026-12-24: `rw(h)` with `h: ∀ x, F(x) = x`, and `rw(Condition::taken(h))`, whose two arms are found from the goal |
| [rewrite-on-any-goal](../../issues/rewrite-on-any-goal.md) | close: done | Built in December 2026: any goal, hypotheses and ≈. What still fails is in rewrite-every-instance. | docs/language/working-on-goals-design.md, section 3; crates/k1-cli/tests/goals.rs |
| [rewrite-pattern-occurrences](../../issues/rewrite-pattern-occurrences.md) | close: done | Decided: rw changes every place and doesn't count; for one place use calc or have. | docs/language/working-on-goals-design.md, section 3 and Decided; crates/k1-cli/tests/goals.rs |
| [rewrite-setoid-iff-goals](../../issues/rewrite-setoid-iff-goals.md) | merge into [rewrite-every-instance](../../issues/rewrite-every-instance.md) | Same tactic, point 3: goals with ↔. |  |
| [rewrite-setoid-sequenced-arguments](../../issues/rewrite-setoid-sequenced-arguments.md) | merge into [rewrite-every-instance](../../issues/rewrite-every-instance.md) | Same tactic, point 6: several changed arguments. |  |
| [rewrite-unfolds-differing-words](../../issues/rewrite-unfolds-differing-words.md) | close: done | The example passes at 64 bits now. | crates/k1-tactics/src/rw.rs; I ran the issue's example (widened(widened(a) + widened(b)) = a + b by rw with three rules, 64 bits) and it checks |
| [riemann-integration](../../issues/riemann-integration.md) | close: done | The integral, its laws and both directions of the fundamental theorem are proved; the rate for Lipschitz functions moved to step-families-and-order | lib/std/analysis/calculus/integral.hthr (uniform_integral, HasIntegral::unique, adjacent, mono) and lib/std/analysis/calculus/ftc.hthr (integral_derivative, derivative_integral) |
| [ring-certificate-kernel-cost](../../issues/ring-certificate-kernel-cost.md) | rewrite | Dense exponent lists are still there, and on Nat ring gives up on a square of 12 unknowns. |  |
| [ring-for-any-class](../../issues/ring-for-any-class.md) | rewrite **L** | Classes work; products of facts, and contradictions for any goal, are missing. |  |
| [rotate-idiom-pass](../../issues/rotate-idiom-pass.md) | rewrite **L** | Two shifts and an or stay three instructions today; the old rule made one ror at 32 bits |  |
| [row-check-open-prefix](../../issues/row-check-open-prefix.md) | close: can't come up | It is about retries of the old row check for symbolic x86 programs | docs/native/compiler-design.md §5: the compiler reads and runs its language in one proved step; there is no row check to retry |
| [rt-effectful-callees](../../issues/rt-effectful-callees.md) | merge into [effects-uniqueness-surface](../../issues/effects-uniqueness-surface.md) | Functions that call others which use the same file are step 3 of the target |  |
| [rt-fixed-arrays-and-tables](../../issues/rt-fixed-arrays-and-tables.md) | merge into [owned-table-after-routine](../../issues/owned-table-after-routine.md) | Buffers of words at every width and byte order work now; what is left are constant tables |  |
| [rt-io-bit-variable-condition](../../issues/rt-io-bit-variable-condition.md) | close: done | A loop whose condition is a Bool variable is read; machine code has no one-bit moves to refuse | lib/native/read.hthr; tried `while going && 0 < left` with `by read` |
| [rt-io-calls-functions](../../issues/rt-io-calls-functions.md) | merge into [effects-uniqueness-surface](../../issues/effects-uniqueness-surface.md) | Handing the bytes just read to a function is step 3 of the target |  |
| [rt-io-loop-word-bound](../../issues/rt-io-loop-word-bound.md) | close: can't come up | How the old lowering counted its word slots | docs/native/compiler-design.md §6: values are numbered in one table |
| [rt-pure-regions-are-quiet](../../issues/rt-pure-regions-are-quiet.md) | close: can't come up | A check inside the old lowering of functions beside writers | docs/native/compiler-design.md §18: rt and its regions are left behind |
| [rt-several-written-spans](../../issues/rt-several-written-spans.md) | rewrite **L** | Lending a part of a buffer was built in the old toolchain; today only variables and fields can be lent |  |
| [rt-window-of-the-written-span](../../issues/rt-window-of-the-written-span.md) | merge into [rt-several-written-spans](../../issues/rt-several-written-spans.md) | The same need: a part to read beside a part to write |  |
| [run-elimination-meet](../../issues/run-elimination-meet.md) | merge into [kernel-conversion-completeness](../../issues/kernel-conversion-completeness.md) | True comparisons of this shape check now; a wrong one still ends at the nesting limit, which is the example there |  |
| [run-lex-tokens-arena-oom](../../issues/run-lex-tokens-arena-oom.md) | close: can't come up | It was a bug in the arena of the deleted interpreter crates/run | docs/native/compiler-design.md §2: owned programs run as compiled bytes. An evaluator for values is asked for again in issues/heather-eval.md |
| [runtime-body-reflection-requests](../../issues/runtime-body-reflection-requests.md) | close: can't come up | How the old tactic asked for a function's body | lib/native/read.hthr, docs/native/compiler-design.md §7: the reader gets the elaborated function |
| [runtime-default-setup-soundness](../../issues/runtime-default-setup-soundness.md) | close: can't come up | The theorem of the old translation; each reader result now comes with its own | lib/native/program.hthr, docs/native/compiler-design.md §7 and §8 |
| [runtime-erased-field-answers](../../issues/runtime-erased-field-answers.md) | rewrite **L** | Data that is only for proofs was left out by the old compiler; the new reader refuses or keeps it |  |
| [runtime-erased-field-callers](../../issues/runtime-erased-field-callers.md) | merge into [runtime-erased-field-answers](../../issues/runtime-erased-field-answers.md) | Calls that pass such data are part of the same need |  |
| [runtime-erased-written-out-shapes](../../issues/runtime-erased-written-out-shapes.md) | close: can't come up | A gap of the old generator for functions with facts; the reader leaves proofs out | docs/native/compiler-design.md §7: proofs and types are erased |
| [runtime-extern-c-abi](../../issues/runtime-extern-c-abi.md) | rewrite | Calling C is still wanted and impossible; exports to C have their own issue |  |
| [runtime-fn-arena-lists](../../issues/runtime-fn-arena-lists.md) | merge into [arena-handles-push-and-new-vec](../../issues/arena-handles-push-and-new-vec.md) | Its tests, sort and tac over lines, are in the target |  |
| [runtime-fn-default-setup](../../issues/runtime-fn-default-setup.md) | close: can't come up | The old plan for one kind of runtime fn | docs/native/compiler-design.md §2 and §18: ordinary functions, one path |
| [runtime-fn-named-like-its-module](../../issues/runtime-fn-named-like-its-module.md) | close: done | A function with the name of its file is read | lib/native/examples/sort.hthr, sort |
| [runtime-fn-narrow-call-args](../../issues/runtime-fn-narrow-call-args.md) | merge into [owned-packed-records-followups](../../issues/owned-packed-records-followups.md) | Narrow words, records and more than two results work in the reader; C's packing rules are in the target |  |
| [runtime-fn-recursion](../../issues/runtime-fn-recursion.md) | merge into [bytes-level-out-of-room](../../issues/bytes-level-out-of-room.md) **L** | Both ask for recursion with a stack bound that one can see |  |
| [runtime-fn-reflected-language](../../issues/runtime-fn-reflected-language.md) | close: can't come up | The language rt of the old compiler | docs/native/compiler-design.md §6: one intermediate language takes its place |
| [runtime-fn-setups-design](../../issues/runtime-fn-setups-design.md) | close: can't come up | The design of runtime fn and its setups | docs/native/compiler-design.md §2 and §5: ordinary functions compile, with no marker |
| [runtime-generator-large-function-limits](../../issues/runtime-generator-large-function-limits.md) | merge into [limits-flag](../../issues/limits-flag.md) | The same chain of comparisons now meets the parser's limit |  |
| [runtime-generator-link-cost](../../issues/runtime-generator-link-cost.md) | close: done | Reading a call costs about the same for every caller; the table of costs is linear | docs/native/compiler-design.md §7; lib/native/examples/calls.hthr |
| [runtime-hash-map-rehash](../../issues/runtime-hash-map-rehash.md) | merge into [arena-handles-push-and-new-vec](../../issues/arena-handles-push-and-new-vec.md) | A table that grows is in the target |  |
| [runtime-held-reader-branch-calls](../../issues/runtime-held-reader-branch-calls.md) | close: done | An arm that calls another function is read | lib/native/examples/shapes.hthr; tried `if a < 5 { a := many(a); }` with `by read` |
| [runtime-language-layers-repeat-features](../../issues/runtime-language-layers-repeat-features.md) | close: can't come up | Its question is answered: there is one language with one loop and one call | docs/native/compiler-design.md §6 and §17 |
| [runtime-link-compares-functions](../../issues/runtime-link-compares-functions.md) | close: can't come up | How the old generator compared linked functions; calls are now by the callee's theorem | lib/native/examples/calls.hthr, docs/native/compiler-design.md §7 |
| [runtime-loop-read-twice-runs-twice](../../issues/runtime-loop-read-twice-runs-twice.md) | merge into [native-reader-one-loop-for-all-values](../../issues/native-reader-one-loop-for-all-values.md) | The same fault in the new reader |  |
| [runtime-measured-reader-heavy-callee](../../issues/runtime-measured-reader-heavy-callee.md) | close: done | A loop whose end calls a function on the result of a call is read | lib/native/read.hthr; tried `many(a)` after a loop that calls `many` too, with `by read` |
| [runtime-nat-checked-arithmetic](../../issues/runtime-nat-checked-arithmetic.md) | rewrite | Nat is refused by the reader; the need is part F of the compiler |  |
| [runtime-record-function-limits](../../issues/runtime-record-function-limits.md) | merge into [owned-packed-records-followups](../../issues/owned-packed-records-followups.md) | Records of words work now; what is left are records in buffers |  |
| [runtime-reflect-list-match](../../issues/runtime-reflect-list-match.md) | merge into [owned-packed-records-followups](../../issues/owned-packed-records-followups.md) | A match on a list in compiled code needs a representation of the list that has cells |  |
| [runtime-reflector-let-binders](../../issues/runtime-reflector-let-binders.md) | close: can't come up | How the old translation saw a let; equal values now get one number | docs/native/compiler-design.md §6 and §7 |
| [runtime-repr-narrow-words](../../issues/runtime-repr-narrow-words.md) | close: done | Functions take and return narrow words; signed words have their own issue x86-idiv-signed-division | lib/native/examples/operations.hthr, add_8, sub_16, mul_32 |
| [runtime-shift-conversion-unfolding](../../issues/runtime-shift-conversion-unfolding.md) | close: done | A shift by 64 beside another shift is read | lib/native/read.hthr; tried `(a << 64) \| (b >> 1)` with `by read` |
| [runtime-signed-extend-divide](../../issues/runtime-signed-extend-divide.md) | merge into [x86-idiv-signed-division](../../issues/x86-idiv-signed-division.md) | Signed words have one issue |  |
| [runtime-span-branch-returning-read-budget](../../issues/runtime-span-branch-returning-read-budget.md) | close: done | A branch with a store in one arm and a read as the other's result compiles | lib/native/examples/buffers.hthr; tried `if i < 4 { xs[i] := 1; 0 } else { xs[i] }`, (compile_native f::native).ok = true |
| [runtime-span-of-codec](../../issues/runtime-span-of-codec.md) | merge into [layout-first-order-description](../../issues/layout-first-order-description.md) | Records with parameters are in the target, with Minus's decision |  |
| [runtime-tests-cold-build-past-rail](../../issues/runtime-tests-cold-build-past-rail.md) | close: can't come up | The module and the limit per child process are gone | crates/k1-modules/src/schedule.rs: the library is checked by threads of one process, under the one limit in scripts/test; the runtime it tested is replaced by docs/native/compiler-design.md §15 and docs/language/outside-world-design.md |
| [rust-translation-design](../../issues/rust-translation-design.md) | rewrite | The need is the same; &mut in Heather changes the likely answer |  |
| [scan-token-end-fits-premise](../../issues/scan-token-end-fits-premise.md) | merge into [heather-lexer-evaluated](../../issues/heather-lexer-evaluated.md) | The fact it asks for is one of the lexer's theorems |  |
| [schema-construction-caching](../../issues/schema-construction-caching.md) | close: can't come up | The fixed tables for recursion over code are gone with the code layers | docs/kernel/k1-spec.md §2 and §3 |
| [scoped-declaration-generators](../../issues/scoped-declaration-generators.md) | merge into [generators-in-the-language](../../issues/generators-in-the-language.md) | The same need; its points on scope, names and errors are kept |  |
| [sealed-proof-cold-and-glue](../../issues/sealed-proof-cold-and-glue.md) | close: can't come up | Proofs of imported modules stay closed in their cache files and are skipped | crates/k1-modules/README.md; crates/k1-arena |
| [section-display-other-carrier-symbols](../../issues/section-display-other-carrier-symbols.md) | close: done | Inside a section over `K`, a comparison on `Rat` is printed with `<=`. | Tried on 2026-12-24 with the current checker: the hypothesis is shown as `a <= b`. crates/elab-v2-arena/src/print.rs |
| [self-hosted-compiler](../../issues/self-hosted-compiler.md) | rewrite | Now about lib/native, and the way past the limit of 250 bytes |  |
| [self-hosted-front-end-brackets](../../issues/self-hosted-front-end-brackets.md) | keep | the parser in lib/k1 still has no `⟨…⟩` |  |
| [self-hosted-lexer](../../issues/self-hosted-lexer.md) | merge into [self-lexer-linked](../../issues/self-lexer-linked.md) | The separate program is the first step in the new text |  |
| [self-lexer-linked](../../issues/self-lexer-linked.md) | rewrite **L** | It worked behind a switch before the move; no part of it is left |  |
| [semantic-cache-lifecycle](../../issues/semantic-cache-lifecycle.md) | rewrite **L** | heather cache status and prune are gone; every edit leaves a file behind |  |
| [semantic-coverage-reasons](../../issues/semantic-coverage-reasons.md) | merge into [relation-combinator-shape](../../issues/relation-combinator-shape.md) | The reason for Unsupported is one paragraph of the joint issue |  |
| [semantic-image-projection-expansion](../../issues/semantic-image-projection-expansion.md) | close: can't come up | Projections are primitive in the kernel; no derived definitions or surface syntax are stored | crates/k1-derive/README.md (primitive projections); crates/k1-store/src/lib.rs; the cost per field has a slope in crates/k1-bench/src/lib.rs |
| [semantic-module-images](../../issues/semantic-module-images.md) | close: done | Checked modules are stored and unchanged ones are used without parsing or elaborating | crates/k1-modules/README.md, Incremental builds; crates/k1-modules/tests/receipts.rs; crates/k1-modules/tests/project.rs, corrupt_cache_recovers and default_edit_rebuilds_caller_like_cold_build |
| [semantic-replay-phase-attribution](../../issues/semantic-replay-phase-attribution.md) | close: done | A check with nothing changed costs 0.04 s, and its phases are in the profile | crates/trace/src/lib.rs phases; heather check --profile; perf/history.jsonl, std warm |
| [sentinel-seed-follows-master](../../issues/sentinel-seed-follows-master.md) | rewrite **L** | The nightly job still builds the removed command line; nothing else tracks that |  |
| [separation-algebra-ownership](../../issues/separation-algebra-ownership.md) | rewrite | The algebra is in lib/std/algebra/pcm.hthr but nothing uses it since the old ownership rules went |  |
| [sequence-parser-source](../../issues/sequence-parser-source.md) | rewrite **L** | The library works on text today, but both calculators stopped checking and nothing uses it |  |
| [sequencing-surface-design](../../issues/sequencing-surface-design.md) | close: done | The design was written and decided; what isn't built is in pure-imperative-statements | docs/language/sequencing-surface-design.md |
| [set-partition-combinatorics](../../issues/set-partition-combinatorics.md) | keep | Never written and still wanted; the text doesn't depend on deleted code. |  |
| [setoid-auto-lifting](../../issues/setoid-auto-lifting.md) | rewrite **L** | rel_cong and rel_derive are gone; rw needs a theorem for each function, written by hand. |  |
| [setoid-capability-requirements](../../issues/setoid-capability-requirements.md) | close: can't come up | It was about the size of the old FiniteSets class, which is gone; classes extend smaller ones now. | lib/std/data/set/dec.hthr, lib/std/data/set/transfer.hthr; docs/language/class-notation-design.md |
| [setoid-core-api](../../issues/setoid-core-api.md) | merge into [relational-transfer-core](../../issues/relational-transfer-core.md) | Same need; its remaining items are in the target's list of what is missing |  |
| [setoid-morphisms-and-transport](../../issues/setoid-morphisms-and-transport.md) | merge into [relational-transfer-core](../../issues/relational-transfer-core.md) | Same need; its remaining items are in the target's list of what is missing |  |
| [setoid-roadmap-and-resumption](../../issues/setoid-roadmap-and-resumption.md) | merge into [relational-transfer-core](../../issues/relational-transfer-core.md) | Minus's decision to pause, and what brings the work back, now stand in the target |  |
| [setoid-surface-kernel-cost](../../issues/setoid-surface-kernel-cost.md) | close: can't come up | It measured rel_cong and the generated aliases of the old calc; rw applies the registered theorem directly. | docs/language/working-on-goals-design.md, section 3 (Along ≈); docs/tactics/calc-design.md |
| [sha2-compress-native](../../issues/sha2-compress-native.md) | rewrite **L** | It was compiled, proved and linked; only the specification is left |  |
| [sha2-specification](../../issues/sha2-specification.md) | rewrite **L** | The specification is ported, its published examples are not |  |
| [sha256-linked-into-cache](../../issues/sha256-linked-into-cache.md) | merge into [sha2-compress-native](../../issues/sha2-compress-native.md) | Using the proved hash in heather is the next step after having it |  |
| [shard-long-unit-test-binaries](../../issues/shard-long-unit-test-binaries.md) | close: done | No single long test program holds up a run now; long ones run beside the others | scripts/run-test-binaries starts the binaries by their last time and memory; the library tests that were long are checked by heather itself on many threads (crates/k1-modules/src/schedule.rs) |
| [shared-arithmetic-reflection](../../issues/shared-arithmetic-reflection.md) | close: can't come up | It split a Rust file that is gone; linarith and omega have separate readers now, so neither gets the other's search. | crates/k1-tactics/src/farkas.rs and crates/k1-omega/src/lower.rs |
| [signature-rescope-multiplicity](../../issues/signature-rescope-multiplicity.md) | close: can't come up | Signatures aren't shifted any more: definitions have fixed numbers | docs/kernel/k1-spec.md §2 |
| [simp-adoption-native-gaps](../../issues/simp-adoption-native-gaps.md) | merge into [simp-tactic](../../issues/simp-tactic.md) | Its open items are about the same tactic, and its proofs are gone; the lasting ones are kept. |  |
| [simp-blocked-instance-hides-later-ones](../../issues/simp-blocked-instance-hides-later-ones.md) | merge into [simp-tactic](../../issues/simp-tactic.md) | Same tactic: one place whose condition fails must not stop the others. |  |
| [simp-tactic](../../issues/simp-tactic.md) | rewrite **L** | simp exists but knows no laws by itself, no conditions, and only equations; register simp does nothing. |  |
| [slice-replay-ignores-section-header](../../issues/slice-replay-ignores-section-header.md) | merge into [declaration-slice-replay](../../issues/declaration-slice-replay.md) | Today a changed file is checked whole, so it can't happen; the lesson is in the target |  |
| [slot-sections-under-calls-at-meta-domains](../../issues/slot-sections-under-calls-at-meta-domains.md) | close: can't come up | The argument slot `·` does not come back (decided by Minus, 2026-12-23). | docs/language/calls-and-bundles-design.md, "Decided", point 6 |
| [small-kernel-repeats-shared-terms](../../issues/small-kernel-repeats-shared-terms.md) | keep | Still true: growth.tsv has 98,395 steps for 12 lines |  |
| [small-step-reducer-on-computed-terms](../../issues/small-step-reducer-on-computed-terms.md) | close: done | The elaborator evaluates with shared values and asks the kernel; its own step-by-step reducer is gone | docs/kernel/k1-fast-kernel-design.md §8; clamp(70, 10, 50) = 50 and 10,000 word steps by Refl(), run on 2026-12-24 |
| [sort-sorted-out-correct](../../issues/sort-sorted-out-correct.md) | rewrite | The old sort tool is gone; the compiled sort of today has the same unproved claim |  |
| [sos-certificate-oracle](../../issues/sos-certificate-oracle.md) | merge into [ring-for-any-class](../../issues/ring-for-any-class.md) | An idea for the same tactic; its text is kept there under Later. |  |
| [source-function-ir-expression-dags](../../issues/source-function-ir-expression-dags.md) | close: done | The reader takes nested expressions, finds a value again, and names what it can't read | lib/native/read.hthr; lib/native/examples/operations.hthr; docs/native/compiler-design.md §7 |
| [span-caller-of-fact-taking-loop](../../issues/span-caller-of-fact-taking-loop.md) | merge into [loop-invariant-in-source-k1](../../issues/loop-invariant-in-source-k1.md) | The new reader takes functions with facts; what is left is saying the fact at the loop |  |
| [span-function-several-words](../../issues/span-function-several-words.md) | merge into [owned-packed-records-followups](../../issues/owned-packed-records-followups.md) | A function returns several words and a choice now; a caller and stored choices are left |  |
| [spec-auto-ir-and-loop-ranks](../../issues/spec-auto-ir-and-loop-ranks.md) | merge into [loop-invariant-in-source-k1](../../issues/loop-invariant-in-source-k1.md) | Its loops that double a counter need a fact that stays true |  |
| [spec-total-constant-stride](../../issues/spec-total-constant-stride.md) | close: done | A loop that counts down by 3 while 4 < left needs no decreases and is read | lib/native/read.hthr; tried `while 4 < left { left := left - 3; }` with `by read` |
| [special-forms-as-declarations](../../issues/special-forms-as-declarations.md) | rewrite | they are ordinary theorems now, but scattered and named twice |  |
| [split-all-revise-hypotheses](../../issues/split-all-revise-hypotheses.md) | close: done | split_all doesn't come back; ground and match revise the facts that mention the value they split. | docs/language/working-on-goals-design.md, Decided; I ran: (if b { n } else { n + 1 }) < 3 ⊢ n < 3 by ground(), and f(b) < 3, b = true ⊢ f(true) < 3 by match b { _ => by ground() }, both check |
| [split-all-through-decisions](../../issues/split-all-through-decisions.md) | close: done | split_all doesn't come back; ground and match split an if on a comparison. | docs/language/working-on-goals-design.md, Decided; I ran: (if b = 10 { 1 } else { 0 }) <= 1 by ground() for b: Nat and it checks |
| [split-all-through-recursive-definitions](../../issues/split-all-through-recursive-definitions.md) | close: done | split_all doesn't come back; ground keeps recursive calls as calls after one step. | docs/language/working-on-goals-design.md, Decided; I ran a line counter's step, wcl(Cons(b, r)) <= wcl(r) + 1, with by ground(wcl) and it checks |
| [sprop-inductives-and-squash-bridges](../../issues/sprop-inductives-and-squash-bridges.md) | rewrite | The question is open; restated in K1's terms |  |
| [squash-code-reflection-coverage](../../issues/squash-code-reflection-coverage.md) | merge into [programs-that-build-code](../../issues/programs-that-build-code.md) | A test for the old `match code` |  |
| [squashed-found-proof-searched-per-copy](../../issues/squashed-found-proof-searched-per-copy.md) | close: can't come up | A recursion has one body and one equation, so a proof is searched for once | crates/elab-v2-arena/src/decreases.rs: `f_eq` follows from the general theorem of the library, not from copies of the body |
| [squashed-termination-evidence](../../issues/squashed-termination-evidence.md) | rewrite | Still true and without a user; shorter and in K1's terms |  |
| [stack-touch-entry-loop](../../issues/stack-touch-entry-loop.md) | merge into [linux-syscall-trace-model](../../issues/linux-syscall-trace-model.md) | A detail of how a program gets its stack |  |
| [stack-unchanged-out-of-tiers](../../issues/stack-unchanged-out-of-tiers.md) | close: can't come up | It moves two lemmas between files of the old lowering, which are gone | docs/native/compiler-design.md §10; the same facts are in lib/native/machine/called.hthr (Home: memory outside the frame is unchanged) |
| [state-location-and-frame-kit](../../issues/state-location-and-frame-kit.md) | rewrite | Locations and paths exist; the frame statement over steps, overlaps and a stack in memory don't |  |
| [state-projection-conversion-cost](../../issues/state-projection-conversion-cost.md) | close: done | One field after 10 to 320 updates of a struct with a function in it checks in flat time, and a wrong field is refused at once | Run on 2026-12-24; crates/k1-arena/src/value.rs, docs/kernel/k1-fast-kernel-design.md §6 |
| [statement-byte-nodes-on-shared-leaf](../../issues/statement-byte-nodes-on-shared-leaf.md) | close: can't come up | Statements and functions had separate code for bytes; there are only functions now | docs/native/compiler-design.md §2: there is one path |
| [statement-lends-named-buffers](../../issues/statement-lends-named-buffers.md) | merge into [rt-several-written-spans](../../issues/rt-several-written-spans.md) | The same need: lend any buffers, in any order, and parts of them |  |
| [std-api-waves](../../issues/std-api-waves.md) | close: done | All waves landed; the last two rows, permutations and folds, are in the library too | lib/std/core/perm.hthr, perm_iff_occurrences; lib/std/data/list/list.hthr, list_fold_fusion; lib/std/num/int.hthr |
| [std-prelude-facade](../../issues/std-prelude-facade.md) | rewrite **L** | The implicit prelude and import std are gone; both messages checked today |  |
| [stdlib-doc-comment-audit](../../issues/stdlib-doc-comment-audit.md) | rewrite **L** | Now the other way round: half of the files say nothing about what they are for |  |
| [stdlib-surface-style-lint](../../issues/stdlib-surface-style-lint.md) | merge into [lint-roadmap](../../issues/lint-roadmap.md) | Spelling is the formatter's work, and the rest is in its table. |  |
| [step-families-and-order](../../issues/step-families-and-order.md) | rewrite | Sequences and integrals moved and grew; the rate and Richardson are still missing. |  |
| [steps-byte-model](../../issues/steps-byte-model.md) | close: can't come up | The second model of paths was for the old placement; bytes are proved in the back end | lib/native/machine/shows.hthr, elements_apart |
| [steps-decider-completeness](../../issues/steps-decider-completeness.md) | merge into [rt-several-written-spans](../../issues/rt-several-written-spans.md) | The same question: when are two places apart |  |
| [stieltjes-pade-enclosures](../../issues/stieltjes-pade-enclosures.md) | rewrite | Never written and still wanted; names and paths updated. |  |
| [strict-conditions](../../issues/strict-conditions.md) | rewrite **L** | The type works; giving it a plain proof, which the old checker allowed, does not |  |
| [string-char-spec-types](../../issues/string-char-spec-types.md) | rewrite | Types, literals and UTF-8 are done; patterns, long strings and other types are left |  |
| [structs-for-repeated-arguments](../../issues/structs-for-repeated-arguments.md) | keep | decided, not built yet |  |
| [structural-instance-index-overlap](../../issues/structural-instance-index-overlap.md) | merge into [x86-import-changes-number-operators](../../issues/x86-import-changes-number-operators.md) | How to compare two instances is one of the points there. |  |
| [subst-rebuild-then-discard](../../issues/subst-rebuild-then-discard.md) | close: can't come up | Terms are nodes in an arena without reference counts, so there is no pair of clone and drop | crates/k1-arena/src/arena.rs, docs/kernel/k1-fast-kernel-design.md §6 |
| [subtype-transfer-and-evidence](../../issues/subtype-transfer-and-evidence.md) | merge into [relational-transfer-core](../../issues/relational-transfer-core.md) | Lifting operations to subtypes is one item of the target |  |
| [succinct-inductive-values](../../issues/succinct-inductive-values.md) | close: done | Numbers are stored as a count and a rest, the use that had a customer; a list of 10,000 equal elements compares at once without it | Run on 2026-12-24: x + 2^64 against 2^64 - 1 + (1 + x), and size(rep(10000)); crates/k1-arena/src/nat.rs |
| [suite-full-lane-cost-2026-10](../../issues/suite-full-lane-cost-2026-10.md) | close: can't come up | A reading of the old suite's cost, whose largest parts are deleted | scripts/run-test-binaries prints time, CPU and memory of each program in today's run; choosing tests is in testing-architecture; the library check left the suite's cost (perf/history.jsonl, std cold 3.4 s) |
| [suite-tests-reelaborate-library-modules](../../issues/suite-tests-reelaborate-library-modules.md) | close: done | Tests take checked library modules from one cache | scripts/test checks the library into target/k1-cache; crates/k1-cli/tests/diagnostics.rs uses it; heather_k1_bench::library loads a closure once for the kernel tests (crates/k1-bench/src/library.rs) |
| [summation-methods](../../issues/summation-methods.md) | keep | Never written and still wanted; the text doesn't depend on deleted code. |  |
| [surface-declaration-generator](../../issues/surface-declaration-generator.md) | rewrite | The new elaborator has no such test either; restated for K1 |  |
| [surface-gaps-from-sha256-proof](../../issues/surface-gaps-from-sha256-proof.md) | merge into [names-into-namespaces](../../issues/names-into-namespaces.md) | Tried again on 2026-12-24: `(130: u64)`, numbers in lambdas, type arguments and rebuilt structs work. Lists as methods and `take(xs, 0)` are left. |  |
| [surface-syntax](../../issues/surface-syntax.md) | merge into [notation-extensibility](../../issues/notation-extensibility.md) | Its open question was about notation, and the rest is built or decided. |  |
| [synthesis-direction-cost-asymmetry](../../issues/synthesis-direction-cost-asymmetry.md) | close: can't come up | Instances of a parent are read out of the child as a record field | crates/elab-v2-arena/README.md: instances are records with projections; crates/elab-v2-arena/src/instance.rs |
| [tactic-composition-ergonomics](../../issues/tactic-composition-ergonomics.md) | close: done | One tactic for every case is match x { _ => by omega } now, also for pairs. | docs/language/working-on-goals-design.md, Decided; docs/proof-guide.md, line 78 |
| [tactic-host-record-fields](../../issues/tactic-host-record-fields.md) | merge into [host-elaboration-interface](../../issues/host-elaboration-interface.md) | Three gaps of the old host that a tactic in Heather meets again; they are rows of the new table. |  |
| [tactic-match-eq-split-kernel-rejects](../../issues/tactic-match-eq-split-kernel-rejects.md) | close: can't come up | The step that split a hidden equation of a `match` is gone | crates/elab-v2-arena/src/tactics/ground.rs and grind.rs have no step that reverts a hidden equation. The need for the equation is in match-arm-equation-k1 |
| [tactics-differential-counterexample-diagnostics](../../issues/tactics-differential-counterexample-diagnostics.md) | merge into [heather-disprove](../../issues/heather-disprove.md) | Same need: a concrete example after a failure, for words too; its points are in the new text. |  |
| [tag-types-collide-with-lowerings](../../issues/tag-types-collide-with-lowerings.md) | close: can't come up | Two types with the same shape have different names in the kernel | docs/kernel/k1-spec.md: inductive types are constants, compared by name |
| [taylor-model-enclosures](../../issues/taylor-model-enclosures.md) | rewrite | Never written and still wanted; names and paths updated. |  |
| [test-closures-by-import](../../issues/test-closures-by-import.md) | close: done | Tests name a file and its imports are followed; no hand-kept lists of modules | crates/k1-bench/src/library.rs, used by crates/k1-corpus/tests/damage.rs with one entry per test; heather_k1_modules::Build::with_client in crates/k1-modules/src/lazy.rs |
| [testing-architecture](../../issues/testing-architecture.md) | rewrite **M** **L** | Tests by affected area, nightly run and history of times are lost |  |
| [textmate-vscode-syntax-highlighting](../../issues/textmate-vscode-syntax-highlighting.md) | merge into [tree-sitter-grammar-drift](../../issues/tree-sitter-grammar-drift.md) | The extension exists; what is left is that it misses today's words |  |
| [theory-modules-after-their-tactics](../../issues/theory-modules-after-their-tactics.md) | close: done | The Nat and Rat theory files use omega and linarith themselves; the bounds sit with ordered fields | lib/std/num/nat.hthr (84 uses of omega); lib/std/algebra/field.hthr, below_both and half_pos |
| [tier2-constructor-value-cost](../../issues/tier2-constructor-value-cost.md) | close: can't come up | A constructor written out is a call of a kernel constant | docs/kernel/k1-spec.md; constructors nested 200 deep take the same time as 25 (2026-12-24) |
| [tier2-fragment-extensions](../../issues/tier2-fragment-extensions.md) | close: done | The shapes it lists are ordinary inductive types now | Programs checked 2026-12-24: function fields beside several recursive ones, `F(k: Nat → Bool → T)`, a recursive field `Fin(n) → T` after its length; crates/elab-v2-arena/src/nominal.rs |
| [tier2-type-code-functions](../../issues/tier2-type-code-functions.md) | close: can't come up | Types have names in the kernel, so none has to be registered | docs/kernel/k1-spec.md: inductive types are constants |
| [timings-instrumentation-cost](../../issues/timings-instrumentation-cost.md) | close: done | Timers no longer read files of the system for each declaration | crates/trace/src/lib.rs: one atomic switch when off, clock and counters in memory when on, and the file is written at the end; perf/README.md, Seconds or instructions |
| [timings-killed-run-test-races-stop](../../issues/timings-killed-run-test-races-stop.md) | merge into [limits-flag](../../issues/limits-flag.md) | The test is gone; writing timings of a stopped run is part of the limits issue |  |
| [trace-test-races-on-the-global-switch](../../issues/trace-test-races-on-the-global-switch.md) | keep | Looked: neither test takes a lock yet |  |
| [tracker-gardener](../../issues/tracker-gardener.md) | close: done | The part that needs no judgment exists. A scheduled pass was dropped on 2026-12-23. Not built and not wanted now: marking likely duplicates | scripts/issue garden, with --apply and --max-sharers; milestone: [none] in scripts/issue areas |
| [traits](../../issues/traits.md) | close: done | Classes, instances, `extends` and the search are built, and what was open has issues of its own. | docs/library/algebra-hierarchy-design.md; crates/elab-v2-arena/src/instance.rs; [[operators-for-any-class]], [[one-algebra-hierarchy]] |
| [transducer-negative-probes-per-occurrence](../../issues/transducer-negative-probes-per-occurrence.md) | close: can't come up | Nothing is probed during evaluation: fast word operations are found and checked once, when a function is declared | docs/kernel/k1-fast-kernel-design.md §4 and §5 |
| [transition-run-predicates-migration](../../issues/transition-run-predicates-migration.md) | merge into [relation-combinator-shape](../../issues/relation-combinator-shape.md) | The old native run predicates are gone; the runs that remain apart are named in the joint issue |  |
| [transition-run-tactics](../../issues/transition-run-tactics.md) | rewrite | Never built and rarely needed; restated short with K1's names. |  |
| [tree-library-public-shape](../../issues/tree-library-public-shape.md) | rewrite | Still true: folds take a record and nothing is in the Tree namespace |  |
| [tree-sitter-grammar-drift](../../issues/tree-sitter-grammar-drift.md) | rewrite **L** | Both editor grammars miss struct, namespace and more, and their check can't run |  |
| [trichotomy-proposition](../../issues/trichotomy-proposition.md) | rewrite | Still nested Or for Nat, Int and Rat; names of today added |  |
| [type-declaration-form](../../issues/type-declaration-form.md) | keep **M** | `type X(a) = …` for `fn X(a) → Sort`: a matter of taste; I would close it |  |
| [type-level-reduction-over-computed-operands](../../issues/type-level-reduction-over-computed-operands.md) | merge into [bitvector-literal-entry-cost](../../issues/bitvector-literal-entry-cost.md) | What a user saw, a proposition over computed words that costs far more than its Bool, is left in ground |  |
| [type-name-respelling-type-arguments](../../issues/type-name-respelling-type-arguments.md) | close: done | A name for a type stays as it was written: with def Bytes: Type = List<u8> a goal lists b: Bytes, and a mismatch says found: Partial(Nat) | crates/elab-v2-arena/src/print.rs; tried with ?goal and with a wrong type |
| [type-names-in-finished-calls](../../issues/type-names-in-finished-calls.md) | keep | about today's elaborator |  |
| [type-owned-namespaces](../../issues/type-owned-namespaces.md) | rewrite **L** | the receiver half works; the half by the expected type is gone |  |
| [type-position-constructor-diagnostic](../../issues/type-position-constructor-diagnostic.md) | merge into [messages-that-dont-say-what-is-wrong](../../issues/messages-that-dont-say-what-is-wrong.md) | It has a row there. |  |
| [type-value-memo-hit-rate](../../issues/type-value-memo-hit-rate.md) | close: can't come up | The table that this measured is gone | crates/k1-arena/src/value.rs, docs/kernel/k1-fast-kernel-design.md §6 |
| [uip-from-decidable-equality](../../issues/uip-from-decidable-equality.md) | rewrite | Still missing; restated for today with the message of today |  |
| [uncurried-recursions-library-sweep](../../issues/uncurried-recursions-library-sweep.md) | rewrite | The files it named are done, and 378 places in the rest of the library are left |  |
| [unifier-lazy-delta](../../issues/unifier-lazy-delta.md) | close: done | A lemma about a `match` applies to a call that unfolds to it | Program checked 2026-12-24: `taken_true(b, e)` proves `pick(b) = 3`, with both arms found by unfolding `pick`; crates/elab-v2-arena/src/solve.rs |
| [unify-through-match-arms](../../issues/unify-through-match-arms.md) | close: done | The arms are found from the goal | Programs checked 2026-12-24: `chain(f_eq(n), Condition::taken(h))` for a function with `decreases`, and `taken_true(b, e)`; lib/std/core/loop.hthr has `chain` |
| [unique-fact](../../issues/unique-fact.md) | merge into [ownership-checker](../../issues/ownership-checker.md) | Being the only one is a line in the check's table, not a fact about a list (design §4) |  |
| [univariate-polynomials](../../issues/univariate-polynomials.md) | rewrite | Never written; names today's files and the function form that Deriv::poly uses. |  |
| [unknown-tactic-reported-as-fuel](../../issues/unknown-tactic-reported-as-fuel.md) | close: done | A tactic that does not exist is reported by name in a file with imports too. | Tried on 2026-12-24 with the current checker: `by nonsense` with `std::num` imported prints ``unknown tactic `nonsense` `` at the name. crates/elab-v2-arena/src/tactics.rs |
| [unnameable-generated-names](../../issues/unnameable-generated-names.md) | close: can't come up | What is generated now has names that people are meant to cite, and a clash is an error | docs/kernel/k1-decreases-acc-design.md: `f_eq`; `f::loop_eq` and `T::mk` are cited in the library. Checked 2026-12-24: a theorem `f9_eq` beside `f9` with `decreases` is refused, and the message names the generated equation |
| [unused-payload-lint-statement-if-decreases](../../issues/unused-payload-lint-statement-if-decreases.md) | merge into [lint-roadmap](../../issues/lint-roadmap.md) | Its lesson, that the test of an `if` is a use, is kept there. |  |
| [upcast-projection-conversion-cost](../../issues/upcast-projection-conversion-cost.md) | close: can't come up | A parent class is a field of its child, not a rebuilt value, so the slow comparison is gone. | docs/library/algebra-hierarchy-design.md, "Cost", where eight more levels made no difference |
| [utf8-example-elegance](../../issues/utf8-example-elegance.md) | merge into [utf8-check-and-edit-distance](../../issues/utf8-check-and-edit-distance.md) | The example no longer checks and will be written anew there; the wishes for its text go along. |  |
| [value-domain-allocation-constant](../../issues/value-domain-allocation-constant.md) | close: can't come up | The value domain that this measured is gone; the new one holds values in one arena for a declaration | crates/k1-arena/src/value.rs, docs/kernel/k1-fast-kernel-design.md §6 and §3 |
| [value-memo-evaluation-mode](../../issues/value-memo-evaluation-mode.md) | close: can't come up | The evaluator has no modes that a remembered value could depend on: a delayed argument is replaced by its value once | docs/kernel/k1-fast-kernel-design.md §6. The general rule about keys is in issues/kernel-soundness-review.md |
| [value-params-in-result-index](../../issues/value-params-in-result-index.md) | close: done | A value parameter can stand in the result index, and `match` uses it | Programs checked 2026-12-24: `inductive At(n: Nat): Nat → Sort { Here: At(n, n) }` and a proof of `m = n` by `match` |
| [valued-rings-and-newton](../../issues/valued-rings-and-newton.md) | rewrite | Never written; says what the fixed-point theorem of today covers. |  |
| [verdict-store-rewritten-per-process](../../issues/verdict-store-rewritten-per-process.md) | close: can't come up | There is no file of verdicts that every process rewrites | crates/k1-modules/src/storage.rs: each module has its own segment and receipt file, written once and renamed into place; a check is one process |
| [verified-lowering-instruction-coverage](../../issues/verified-lowering-instruction-coverage.md) | rewrite **L** | Today's list of operations that are read and then have no code |  |
| [view-class-and-syntax](../../issues/view-class-and-syntax.md) | rewrite **L** | View and 9 of 23 collection classes are left, without search or notation |  |
| [vscode-lsp-client](../../issues/vscode-lsp-client.md) | rewrite | VS Code still only colours; the server it needs is gone too |  |
| [warm-path-rewalks-unchanged-declarations](../../issues/warm-path-rewalks-unchanged-declarations.md) | close: done | A check with nothing changed opens no module and walks no declaration | crates/k1-modules/src/receipt.rs, tested by only_what_changed_is_opened in crates/k1-modules/tests/receipts.rs; the last row of perf/history.jsonl has std warm at 0.04 s against 3.4 s cold. A changed file is declaration-slice-replay |
| [warn-bare-eq-no-effect](../../issues/warn-bare-eq-no-effect.md) | merge into [messages-that-dont-say-what-is-wrong](../../issues/messages-that-dont-say-what-is-wrong.md) | It has a row there. |  |
| [wasm-build](../../issues/wasm-build.md) | rewrite **L** | The page is gone from the build; one issue for bringing it back |  |
| [wasm-check-cancellation](../../issues/wasm-check-cancellation.md) | merge into [wasm-build](../../issues/wasm-build.md) | Part of bringing the page back |  |
| [wasm-codegen-backend](../../issues/wasm-codegen-backend.md) | rewrite | Still a direction; the text named the old compiler |  |
| [wasm-module-size-and-startup](../../issues/wasm-module-size-and-startup.md) | merge into [wasm-build](../../issues/wasm-build.md) | Part of bringing the page back |  |
| [wasm-sat-solver](../../issues/wasm-sat-solver.md) | merge into [wasm-build](../../issues/wasm-build.md) | Part of bringing the page back |  |
| [wasm-threads](../../issues/wasm-threads.md) | merge into [wasm-build](../../issues/wasm-build.md) | Part of bringing the page back |  |
| [wave-benchmarks-are-stale](../../issues/wave-benchmarks-are-stale.md) | keep | Looked: the four tests are still ignored |  |
| [wc-words-no-break-space](../../issues/wc-words-no-break-space.md) | merge into [static-linux-programs](../../issues/static-linux-programs.md) | It is about how wc counts words, and wc is one of the programs |  |
| [web-tutorial-worlds](../../issues/web-tutorial-worlds.md) | rewrite **L** | The tutorial had 49 levels; four of its five worlds don't check today |  |
| [well-founded-order-combinators](../../issues/well-founded-order-combinators.md) | rewrite **L** | decreases (m, n) is refused today; Acc is in the library but decreases can't use it |  |
| [wf-nested-match-motive-synthesis-kernel-refusal](../../issues/wf-nested-match-motive-synthesis-kernel-refusal.md) | close: done | The proof of the issue checks without written result types | Program checked 2026-12-24: `strict_below` with three nested matches on `bytes` and a lemma at each leaf, by recursion on `n` |
| [when-proof-conditional-option](../../issues/when-proof-conditional-option.md) | rewrite **L** | the type is here, and the four conveniences around it are gone |  |
| [while-decreases-branch-assigned-measure](../../issues/while-decreases-branch-assigned-measure.md) | close: done | A while whose measure is assigned in both arms of an if is accepted | crates/k1-cli/tests/loops.hthr; tried with `while 0 < left { if t == 5 { left := 0; } else { left := left - 1; } }` |
| [wide-literal-run-cost](../../issues/wide-literal-run-cost.md) | close: done | Sums near 2^256, 2^4096 and 2^65536 check in the same time | Run on 2026-12-24: (pow(2, b) - 1) + 7 = (pow(2, b) - 4) + 10 by Refl(); crates/k1-arena/src/nat.rs |
| [withheld-closedness-past-the-uses-mask](../../issues/withheld-closedness-past-the-uses-mask.md) | close: can't come up | A withheld body is never opened outside its module now, so nothing has to decide when it may be | crates/k1-modules/src/lib.rs, MODULE_OPAQUE |
| [word-abstract-domains](../../issues/word-abstract-domains.md) | merge into [dataflow-checked-fixpoints](../../issues/dataflow-checked-fixpoints.md) | Ranges and known bits are the first kinds of knowledge the target asks for |  |
| [workaround-markers](../../issues/workaround-markers.md) | rewrite | The rule is alive in the new policy, and nothing checks the markers |  |
| [worker-rail-virtual-address-headroom](../../issues/worker-rail-virtual-address-headroom.md) | merge into [limits-flag](../../issues/limits-flag.md) | The same trouble with a limit on addresses, seen once and never again |  |
| [world-separable-frame](../../issues/world-separable-frame.md) | merge into [io-footprint-facts](../../issues/io-footprint-facts.md) | Separate values make the frame; what is left is stated there |  |
| [wp-callee-from-lowered-function](../../issues/wp-callee-from-lowered-function.md) | close: done | A compiled function's theorem is stated for one thread, and a proved function can be called from other code | lib/x86/Thread/Calls.hthr, calls and resumes; lib/x86/Thread/Programs/Call.hthr; lib/native/examples/machine.hthr, sum_right |
| [wp-obligation-tactic](../../issues/wp-obligation-tactic.md) | close: can't come up | Wp, Stretch and Straight are gone with the old native proofs; the new compiler proves a routine once per rule. | docs/native/compiler-design.md |
| [wp-proved-memory-contracts](../../issues/wp-proved-memory-contracts.md) | close: done | A proof about code names the memory that it may read and write, and the rest is unchanged | lib/x86/Thread/Inside.hthr, inside; lib/x86/Thread/Touches.hthr |
| [wp-view-separating-product](../../issues/wp-view-separating-product.md) | close: done | A proof about some memory holds inside more memory, and areas that are apart are one notion | lib/x86/Thread/Inside.hthr, inside; lib/x86/Thread/Ranges.hthr, Apart |
| [wrong-dictionary-field-refusal-names-projection](../../issues/wrong-dictionary-field-refusal-names-projection.md) | close: done | A wrong field in an instance is reported at the field, with the goal in readable form. | Tried on 2026-12-24 with the current checker: the goal says `orr(false, true) == false` at the wrong `Refl()` |
| [wz-certificates](../../issues/wz-certificates.md) | keep | Still open: sums and ring exist, the certificates don't. |  |
| [x86-64-machine-model](../../issues/x86-64-machine-model.md) | close: done | The one x86 model exists, as a port of Rattle's, with its decoder proved | lib/x86/Machine/Step.hthr, lib/x86/Proofs/Published.hthr (encode_decodes, encodings_decode), docs/native/rattle-x86-port.md |
| [x86-call-memory-footprints](../../issues/x86-call-memory-footprints.md) | close: done | Theorems say which memory code may read and write, and that the rest stays | lib/x86/Thread/Ranges.hthr (Range::Apart), lib/x86/Thread/Inside.hthr, lib/x86/Thread/Programs/Call.hthr; for compiled code the Home and Came structures in lib/native/machine/called.hthr and lib/native/machine/finished.hthr |
| [x86-calls-stack-frames](../../issues/x86-calls-stack-frames.md) | rewrite **L** | The new compiler refuses every call; the old one had them |  |
| [x86-compare-immediate](../../issues/x86-compare-immediate.md) | close: done | The compiler compares with a constant in one instruction | lib/native/machine/ins.hthr: compare_code takes its right side from arg_source, which can be a constant (Arg::imm) |
| [x86-execute-rule-against-generated-step](../../issues/x86-execute-rule-against-generated-step.md) | close: done | The view of one thread is proved against the full model for each instruction it has | lib/x86/Thread/Act.hthr, the proofs in lib/x86/Thread/Insn, and lib/x86/Thread/Theorem.hthr |
| [x86-flags-vendor-defined](../../issues/x86-flags-vendor-defined.md) | close: done | The new model has the flags of shifts, multiplication and bit counts, and the vendors' choices | lib/x86/Insn/General/Shift.hthr, lib/x86/Insn/General/BitOps.hthr, lib/x86/Config/ChipResult.hthr; docs/native/rattle-x86-port.md: 1,063 open bits compared, all right |
| [x86-hardware-check-without-avx512](../../issues/x86-hardware-check-without-avx512.md) | keep | True as written, about today's script |  |
| [x86-idiv-signed-division](../../issues/x86-idiv-signed-division.md) | rewrite **L** | Compiling signed division is done; i64 and its operators are lost |  |
| [x86-import-changes-number-operators](../../issues/x86-import-changes-number-operators.md) | rewrite | still true, and any type can have two instances without a word |  |
| [x86-memory-contract-readable-spans](../../issues/x86-memory-contract-readable-spans.md) | close: can't come up | It tidies the lemmas of a memory contract that nothing uses any more | docs/native/compiler-design.md §11: memory is ranges with rights, in lib/x86/Thread/Ranges.hthr and lib/x86/Thread/Inside.hthr |
| [x86-mxcsr-entry-assumption](../../issues/x86-mxcsr-entry-assumption.md) | rewrite | Agreed by Minus; now for the state of lib/x86 |  |
| [x86-narrow-and-rotate-forms](../../issues/x86-narrow-and-rotate-forms.md) | rewrite **L** | The old compiler had both for 32-bit words; the rest of the issue is done |  |
| [x86-stack-wide-displacement](../../issues/x86-stack-wide-displacement.md) | close: done | A stack slot at any distance is one instruction | lib/native/machine/frame.hthr: slot_at, for frames below 2 GiB |
| [x86-symbolic-fragment-layout](../../issues/x86-symbolic-fragment-layout.md) | merge into [elf64-structured-image](../../issues/elf64-structured-image.md) | Placing functions and symbols in a file is in the new text |  |
| [x86-thread-assumptions-on-linux](../../issues/x86-thread-assumptions-on-linux.md) | keep | True as written, about today's model |  |
| [x86-view-more-instructions](../../issues/x86-view-more-instructions.md) | keep | True as written; several issues of this group need it |  |
| [x86-wide-multiply-and-carry](../../issues/x86-wide-multiply-and-carry.md) | rewrite | The model has the instructions; the compiler has no such operation |  |
| [zonk-reads-in-one-pass](../../issues/zonk-reads-in-one-pass.md) | close: can't come up | Filling in solved unknowns is one pass that remembers shared parts | crates/elab-v2-arena/README.md; crates/elab-v2-arena/tests/bench.rs tests its growth at 10,000 and 20,000 nodes |
