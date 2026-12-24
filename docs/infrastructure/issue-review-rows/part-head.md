# Review of the issue tracker, December 2026

On 2026-12-21 Heather moved to a new kernel and elaborator (K1), and commit `749bda19a` deleted the old toolchain and most of the old
library. This review went through every issue that was open then and made it true for the toolchain of today. The tag
`legacy-final-2026-12` has everything old.

"The code is gone" was no reason to close an issue. It was closed when the thing is done, or when nobody can meet the problem any
more. A loss has the label `lost-in-cutover`: `scripts/issue list --label lost-in-cutover` shows them all.

## Numbers

@TOTAL@ issues were open at the start.

| Decision | Issues |
| --- | --- |
@NUM@

The review also filed @NEW@ new issues, most of them for losses that had none. @LOST@ issues describe a loss, old and new ones together
(a merged one counts once, in its target).

@SAMPLE@

## What to bring back first

At most fifteen, in the order in which they help. Each example was run on 2026-12-24, and "today" is what the checker said. The sizes are
estimates from reading the code: small is a day of one session, medium a few days, large more than a week.

@FIFTEEN@

### Bugs that shouldn't wait for the list

The first five are programs that check today and mean something else than they say.

| What happens | Issue |
| --- | --- |
| `match r { mk(h := x, w := y) => x }` gives the first field, which is `w`. The names are dropped. | [named-and-partial-patterns](../../issues/named-and-partial-patterns.md) |
| `fn half(n) { … half(n - 2) … }` calls the library's `half`, not itself, wherever a call isn't seen as recursion. So `half(9) = 3` checks for a function that always gives 0. | [fn-recursion-means-the-function](../../issues/fn-recursion-means-the-function.md) |
| `codata Stream<A> { … }` declares a finite type, so one can prove that no stream exists. | [codata-means-inductive](../../issues/codata-means-inductive.md) |
| `partial fn`, and even `nonsense fn`, means `fn`. `while c invariant (1 = 2)` isn't checked. | [forms-that-are-read-and-ignored](../../issues/forms-that-are-read-and-ignored.md) |
| `priv inst fn` is used by every file that imports the module. | [private-instances-reach-importers](../../issues/private-instances-reach-importers.md) |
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

@GROUPS@

## Questions for Minus

@QUESTIONS@

Smaller questions are in the issues with the label `ask-minus`.

## Compared with the audit

The branch `audit/lost-in-cutover` lists 216 findings. Its authors read the code and ran nothing. We looked at each and tried most claims
about the language and the tactics.

@AUDIT@

## Proposals for the queue

`work/queue.toml` wasn't touched.

- The card `function-ir` is done or pointless: the new compiler has its own design. Its open part is `native-way-down`.
- The finished entries `owned-generics` and `shared-lowering` speak of removed code.
- `native-way-down` is in no inbox list.

## Notes for other sessions

- `docs/native/compiler-design.md` §9 says that the word `rule` doesn't exist in K1. The parser takes it, and nothing reads it.
- `docs/library/surface-plan.md` links the closed issue `list-literal-left-of-append`. Its successor is `append-and-other-operators-k1`.
- The roadmap has new milestones `nc-*` that follow parts A to H of the compiler design. The order of the areas is unchanged.
