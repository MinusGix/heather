---
title: The small kernel checks a shared subterm once per use
status: open
labels: [kernel,performance,sharing]
area: kernel
created: 2026-12-23
updated: 2027-01-01
---

`crates/k1` infers the type of a subterm again each time it meets it, even when it is the same node in the same
context. The elaborator puts the value of a `let` in place of each use, so this block costs twice as much with
every line:

    let x1 = pair(x0, x0); let x2 = pair(x1, x1); let x3 = pair(x2, x2); …

The growth test (`crates/k1-corpus/tests/growth.rs`) has it as `lets used twice`. With 12 bindings the small
kernel takes 65,627 steps, 60.8 times as many as with six. See the log for a separate cost in `omega` that
has since gone away.

The fast kernel remembers the type of each open term with the environment it was found in
(`judge.rs::infer_value`). This kernel is meant to be small enough to read in one sitting, so a table there has to
be worth its lines. `heather replay` gives up on a declaration that takes too many steps, so nothing wrong is
accepted either way.

A loop that changes two variables through calls has the same cost, in the equation that Heather writes for it:

```heather
import std::core; import std::num; import std::data::list::list; import std::core::callable;

fn one<F: Callable<ℕ, ℕ>>(f: &mut F, x: ℕ) { let _ = f.call(x); }
fn call_all<F: Callable<ℕ, ℕ>>(f: &mut F, n: &mut ℕ, xs: List<ℕ>) { for x in xs { one(&mut f, x); n := n + 1; } }
```

20 million steps aren't enough for one of its entries. Without `n` all of the file is replayed. I haven't looked at the term, so the cause is a guess. Seven such equations in `lib/std/cost`,
for instance `push_all::loop_eq` and `merge#agrees`, and what rested on them, were most of the 29 that `costs_in_the_small_kernel` left unfinished. The programs there are lent nothing any more, and with that 16 are left.

The other large cost in this kernel is [[proofs-in-definitions-as-theorems]].

## File programs

On clean master `1ab363b1e600165c73351bb27f336e1a42542938`, the focused
`the_rest_of_std_in_the_small_kernel` test in `crates/k1-cli/tests/library.rs`
checked 16,878 declarations and reported 13 names missing from the list
at five million steps. Nine were in `std::world::multi_disk`. The other
four were the two single-read termination proofs, the line-length loop
equation in `open_fd`, and the paste loop equation in `open_fd_list`.

A smaller example in [read_files.hthr](../lib/std/world/read_files.hthr)
is the cleanup loop that pops readers and closes them. Its step function
checked in 36,313 steps, while the generated equation for the same loop
exhausted 12.5 million. The two state variables are the disk and the
vector. This measurement leaves the reason for the gap open. For the
individual calls, proving the word equations and the effect on the
remaining replies separately saves repeated work.

### 🔴 ALSO FAILING ON MASTER

The new `variables in a loop` growth probe failed one of one doubling checks for the small kernel on
`1ab363b1e600165c73351bb27f336e1a42542938`. At 16 and 32 mutable words, all four declarations checked.
They took 2,102,724 and 11,604,030 steps in total. The third declaration alone grew from 1,268,554 to
8,512,756. The corresponding totals in the fast kernel were 38,329 and 47,496.

### Sharing across a batch

On Wave A, the elaborator was rebuilding a shared term separately at each root when handing the small kernel
a batch of declarations. Encoding and decoding the same batch first made the 32-variable loop much cheaper.
The [bridge](../crates/elab-v2-arena/src/bridge.rs) now uses one exporter for the batch. An ID names one
expression throughout the borrow, including when the loop body appears again in its equation.

In `scripts/test --release -p heather-k1-corpus --test growth -- --nocapture`, the small kernel cost for
32 variables fell from 11,366,400 to 3,629,019 steps. Doubling from 16 to 32 now costs 4.0×, within the
usual 4.5× bound. The elaborator and fast kernel still take 114,309 and 46,519 steps and the file is still
47,156 bytes. This preserves sharing across declarations. Inferring the type of a shared value at each use
within one declaration remains expensive.

## Done when

The `lets used twice` case in `growth.rs` no longer carries this issue, or we decide that the cost is
acceptable and say so in the kernel's documentation.

## Log

- 2026-12-24: How much this is in `std::world` and what it imports. 66 of its 5,383 declarations don't finish in 5 million steps, and 41 don't in 50 million. I tried two changes to the small kernel, without keeping them, and counted again at 5 million:

  | Change | Unfinished |
  | --- | --- |
  | none | 66 |
  | `infer` remembers the type of a node in its context (this issue) | 55 |
  | structures are compared by their spelling first ([[small-kernel-opens-structures-first]]) | 66 |

  Among the 11 that finish then are `Loop::each_unfold` and `StarT::trans`. Of the others, `Error::text` is a `match` on numbers up to 28, which goes one step at a time, and the closed computations compute with bytes. `each_append` in
  [text.hthr](../lib/std/world/text.hthr) is neither: a general statement with a proof of a few lines, unfinished after 50 million steps and with both changes. It is a good one to start with.
- 2026-12-24: `clear_of_iff` in [regalloc.hthr](../lib/std/sys/regalloc.hthr) doesn't finish in 100 million steps, and no other declaration of that file and its imports is left at that number. It is an induction over a list, and its cases are
  calls of lemmas about `SummaryMap`. Whether shared terms are the reason isn't shown: it could be structures that are opened first ([[small-kernel-opens-structures-first]]), too. Question 101 in [questions.md](../docs/questions.md) is about a repair.
- 2026-12-24: `std/data/lanes` and SHA-2 by four add 37 proofs that the small kernel doesn't finish in 5 million steps, all about loops over buffers, so the limit of `the_rest_of_std` went from 474 to 511. With their imports they are 47 unfinished and 17 that depend on those at 5 million (`heather replay --partial` of `std/data/lanes`).
- 2026-12-24: AES, GCM and GHASH (std/crypto/aes, gcm, ghash) add 92 proofs that the small kernel doesn't finish in 5 million steps, and the loops with lanes that count with a u64 add 19, so the limit of the_rest_of_std went from 558 to 669. In AES these are the examples of FIPS 197, facts about all 256 bytes that are computed one by one, loops, and what is proved with them, such as that decrypting undoes encrypting. In GHASH they are about words of 128 bits.
- 2026-12-24: Terminals in `std/world` (`terminal`, `console`, and what `linux` proves about a file that one reads and writes) add 19 proofs that the small kernel doesn't finish in 5 million steps. They are in `crates/k1-cli/tests/unfinished/std.txt`. Most rest on the equation of `ask_until`, which stops when a measure gets smaller, and on proofs that a line leaves less to read. Before the last merge, `std::world::pretend` and its imports left 84, and 49 with 50 million steps.
- 2026-12-24: `omega` over a chain no longer grows too fast in the small kernel: 295,065 steps for 16 facts, 3.2 times as much as for 8. It compared terms with themselves by evaluating them ([[small-kernel-opens-numbers-under-succ]]). So its cause was another one. `lets used twice` is still here, and `costs_in_the_small_kernel` leaves 14 in place of 31.
- 2026-12-25: A binary search in a list, `SortedVec::gap_for` (`lib/std/data/vec/sorted_vec.hthr`), whose equation `loop_eq` stopped two tests that let the small kernel check all of `std::std`. What makes it dear, in steps for this one equation:

  | The loop | Steps |
  | --- | --- |
  | asks `p(m)`, for any `p: ℕ → Bool` | below 5 million |
  | asks `q(m) < x`, in any order | below 5 million |
  | asks `p(xs[m])`, so it has to keep `hi <= xs.len()` | below 100 million |
  | asks `xs[m] < x` | not done at 100 million |

  So the claim that a loop keeps, with its proof, costs about twenty times as much, and each further use of `m` multiplies that. Variables of type `Gap(xs)`, which have the proof inside, are no better. The search is `bisect(n, p)` in `lib/std/num/bisect.hthr` now, which keeps nothing, and all of
  `std::data` finishes in 5 million steps for each declaration. `lower_bound` in `std::cost` has the same shape and is on the list still.

  Computing is dear for the same loop: a `SortedVec` with one item is made and asked in below 5 million steps, and one with two items isn't in 50 million.
