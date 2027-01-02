# `bv_decide`: claims about machine words

`by bv_decide` settles a claim about words and bits. It proves the claim, or
shows values that make it false, or says which part it can't read.

```
import std::tactic::bv_decide;
import std::data::bitvec;

theorem carry(x, y: BitVec(64)):
    BitVec::carry_out(x, y, false) == BitVec::unsigned_lt_bit(BitVec::add(x, y), x) { by bv_decide }
```

A false claim fails like this:

```
bv_decide: the goal can be false, for example with
  x = 0
  y = 0
```

This page describes the K1 version. The one for the previous toolchain, with its
Heather solver `bv_cdcl`, is `git show legacy-final-2026-12:docs/tactics/bv-decide-design.md`.

## How it works

1. **Read.** The goal and the hypotheses become a circuit. Each operation on words
   becomes one or two gates that hold at every position of the word.
2. **Tidy.** Sums get one standard form, and two operations on the same inputs
   become one.
3. **Solve.** The circuit and "the goal is false" go to a SAT solver. If it finds
   values, they are the counterexample.
4. **Certify.** Otherwise the solver has a refutation: a list of clauses, each
   following from earlier ones, that ends with the empty clause. It becomes a term.
5. **Check.** The kernel computes the last clause from that term. If it is empty,
   a theorem says that the goal holds.

## What you trust

Only the kernel. The reader, the solver and the certificate's layout can all be
wrong. That makes a proof fail, and never makes a false claim pass. The solver isn't
in the kernel, and the kernel has no rule for this tactic.

| Piece | Where | If it's wrong |
| --- | --- | --- |
| Reading goals, building certificates | `crates/elab-v2-arena/src/tactics/bv/` | the kernel refuses the proof |
| Clauses, trimming | `crates/sat/src/circuit.rs` | the kernel refuses the proof |
| CaDiCaL 3.0.1 | `vendor/cadical`, through `crates/sat` | the kernel refuses the proof |
| The checker and what each gate means | `lib/std/tactic/bv/` | it can't be: these are theorems |

A wrong solver could still report a false counterexample. That is only a message, so
check it if it surprises you.

`crates/k1-corpus/tests/bv_certificates.rs` damages every hint, step, reference and
literal of a real certificate in turn. The kernel refuses each result with
`Mismatch`. `lib/std/tactic/bv/tests.hthr` states the same for a small one in Heather.

**The small kernel can't run these certificates.** It accepts all the theorems about
them, but it works on words one bit at a time and reaches its nesting limit on the
certificate itself. So `heather replay` lists proofs by `bv_decide` as unfinished, and
they rest on the fast kernel alone. See [the trust base](../trust-base.md).

## What it reads

| Kind | Operations |
| --- | --- |
| Arithmetic | `add`, `sub`, `neg`, `mul` by a constant |
| Bits | `band`, `bor`, `bxor`, `complement`, `zip_with` on known functions, `bit_at`, `sign_bit`, `repeat_bit` |
| Shifts | `shift_left`, `shift_right`, `arithmetic_shift_right`, by a constant or by another word |
| Size | `resize`, `sresize`, `concat`, `append`, `take_low`, `drop_low` |
| Comparisons | `==`, unsigned and signed `lt` and `le`, as claims or as `Bool` |
| Carries | `carry_out`, `borrow_out` |
| Choices | `match` or `if` on a `Bool`, `umin` |
| Numbers | `toNat`, `ofNat`, and `+`, `-`, `*` by a constant, `div` and `mod` by a power of two, on `Nat` |
| Logic | `Bool` operations, `And`, `Or`, `Not`, `Iff`, `→`, `Empty` |

Other functions are unfolded until one of these appears. That is how it reads the
x86 model's `addFlags` without knowing about x86.

Every hypothesis in scope that it can read is used. Pass other facts as arguments:
`by bv_decide(h(x))`.

A word or bit that it can't read, such as `f(x)`, may have any value. The same term
always has the same value. If that makes the goal false, the message lists the term
separately, because the goal may still be true.

**It refuses**, with a message:

- words of unknown width, such as `BitVec(n)`, or wider than 1,024 bits. Prove those by induction or with
  `BitVec`'s laws.
- goals that start with a quantifier. Name the variable first.
- claims about unbounded numbers. Use `omega`.
- goals whose refutation is too long for the kernel (below).

**It doesn't look inside** a product of two unknown words, which counts as an
arbitrary word. `x * y == y * x` works, because the factors are put in order.

## What it costs

The kernel may take 100 million steps for a declaration that has a certificate. That's
about two seconds, and it is the limit saved modules already had. Steps are counted, so
a proof that passes once always passes.

The original measurements below predate clause sharing and the bytecode VM.
The [carry and shift measurements](../../issues/bv-decide-literal-cost.md)
track the effect of those changes. The table gives millions of kernel steps.

| Goal | 8 | 16 | 32 | 64 |
| --- | --- | --- | --- | --- |
| `(x + y) + z == z + (y + x)` | 0.01 | 0.01 | 0.01 | 0.01 |
| `(x ^ y) ^ y == x` | 0.4 | 0.7 | 1.4 | 3.0 |
| carry of `x + y` is `x + y < x` | 0.5 | 0.9 | 1.8 | 3.7 |
| `-x == ~x + 1` | 0.7 | 1.6 | 3.4 | 8.7 |
| `x + y == (x ^ y) + ((x & y) << 1)` | 1.7 | 3.4 | 8.7 | 27.9 |
| `x >> k <= x` | 0.5 | 1.4 | 4.1 | 17.2 |
| `((x >> k) << k) >> k == x >> k`, with `k` below the width | 2.0 | 6.4 | 26.8 | **too long** |
| `(x ^ y) << k == (x << k) ^ (y << k)` | 3.0 | 12.4 | 59.4 | **too long** |

At 128 bits, the carry goal takes 8.2 million.

Goals from real callers, all at 64 bits:

| Goal | Steps, in millions |
| --- | --- |
| `ofNat(toNat(a) + toNat(b)) == a + b` | 0.01 |
| carry flag of the x86 model's `addFlags` is `carry_out` | 0.3 |
| x86 "less" (sign flag xor overflow flag) is signed `<` | 0.3 |
| x86 zero flag of a comparison means `a == b` | 3.9 |
| `p <= p + i * 8`, with bounds on `p` and `i` | 3.8 |
| `x <= y` gives `(x & 255) >> k <= (y - x) + x` | 17.6 |

**What to expect.** Cost follows the length of the refutation, times the number of
bits in play. Comparisons, flags, masks, fixed shifts and slices stay cheap at 64
bits. Two things are expensive:

- **A shift by an unknown amount** has one layer of choices for each bit of the
  amount. One of them at 64 bits is fine. Two or three in one goal are fine at 32
  bits and too much at 64.
- **Nested carries** that the standard form of sums doesn't settle.

The solver stops after a fixed number of conflicts and has a fixed seed, so it gives
the same answer on every machine.

## Design notes

### Certificates are data

In `clause.hthr`, a clause is a set of literals together with a reason: every
assignment that satisfies the circuit makes one of them true. The set is a packed
word with two bits per variable. The kernel combines those 64 bits at a time, so
following a hint takes three word operations.

A certificate is a tree of steps. `run` takes them in order and `outcome` gives the
last clause. A step that doesn't work gives back some other clause that is true
anyway. So there's no error case, and `run` needs no separate soundness theorem.

Long carry proofs often repeat the same part of a derivation. Before writing the
tree, [the Rust solver](../../crates/sat/src/circuit/share.rs) follows each step
backwards from the conflict. Resolving one hint at a time exposes intermediate
clauses that different steps proved in common. It keeps one derivation of each
clause, drops those the final conflict no longer needs, and turns chains with a
single use back into lists of hints. If this would take too much space or save
no references, it uses the original steps. Both layouts run through the same
Heather checker.

Variable numbers follow the order in which the solver first sees the bits.
For a proof with at least 8,192 hints after sharing, the solver can try the
high positions of each line first. It keeps each clause with its original
gate, position and rule. This second search uses at most 16,384 conflicts
from what remains of the first search's budget. A model, a timeout or a
larger proof on the second try leaves the first refutation in place.

To compare the two certificates the solver counts one unit per hint, four
per gate instance and three per learned clause. This estimates the work of
building and checking the term. The kernel still checks the chosen proof in
full. A satisfiable circuit never needs the second search.

The certificate mentions no variable from the goal. What the circuit's
variables stand for comes in at the end. That lets the kernel share a checked
clause at all its uses. For up to 16 hints the [writer](../../crates/elab-v2-arena/src/tactics/bv/certificate.rs)
starts with `assume`, passes the branch through each `propagate` in order and
calls `learn` with the last clause. This is what `run` does on a single step.
Longer lists use a balanced tree of hints and `outcome` gives the resulting
clause. Either kind of clause can pass directly to a later propagation or
through `Given` to a step in a tree. Both have to pass the same `learn` check.

A saved term may be 4,000 levels deep. Direct references along a long
chain could exceed that limit. The writer estimates the depth contributed
by each step and its tree of hints. Above 640 it puts that step and all
its dependents in a balanced tree. An `Earlier` reference counts only
steps in this tree. Independent short derivations can still be shared
directly.

### Gates cover whole words

A line of the circuit is a truth table for four bits, a count, and four wires. It says
that the table holds at each position. A wire is a word's bits, a number, or another
wire inverted, skipped, joined or repeated. So a 64-bit `xor` is one line, and widening,
slicing and fixed shifts cost nothing at all.

Each operation has one theorem saying that its line holds. The clauses of a line are
computed from the truth table, and the kernel confirms that each follows.

When both inputs to `band`, `bor` or `bxor` shift by the same word in the
same direction, the tactic can shift the result once. The [proofs in
`barrel.hthr`](../../lib/std/tactic/bv/barrel.hthr) compare bits at each
position. All three operations send two zero bits to zero. For an arithmetic
right shift the operation on the two sign bits gives the sign of the result.
Counts and operations have to match before rewriting. With an unreadable
count, the original shifted words can still be compared using hypotheses.

For a goal `x = y` about words, the reader keeps the equalities it used to
simplify each side. If they give `x = z` and `y = z`, the proof is just
transitivity and symmetry. One rewrite can suffice, as can reflexivity.
In these cases the tactic skips the solver and leaves the circuit out of
the proof. Two words sharing a wire still need evidence that the wire
carries each of them. A shared wire alone never justifies this step.

### Slots in a clause

Each family of wires has the same stride. For example, the upper bits of a
short word in a circuit with a long word occupy space in every clause, even
when no step reads them. The writer drops unused trailing slots and closes
gaps of eight slots or more. A balanced tree of offsets maps each remaining
slot back to its original wire number.

The map is part of the certificate. Both polarities of a literal use the
same assignment at that wire number. At each gate, `port` compares it with
the number obtained by following the wire. This works for any map. Neither
injectivity nor the writer's choice of gaps is a premise of the proof.
The [damage test](../../crates/k1-corpus/tests/bv_certificates.rs) swaps
branches of the map and checks that the kernel rejects the resulting proof.

### Fewer gates

- **Sums.** `sum.hthr` compares sums by their coefficients. The reader rewrites each
  one with its parts in the order they were first seen. Moving terms around, `x - y + y`
  and `x + 4 + 4` then need no solver. Part numbers belong to a single comparison.
  Within that comparison the reader remembers the coefficients of a sum on its
  second use. This keeps doubling a shared expression cheap without copying
  every prefix of a long sum.
- **Complements.** In an equality of sums, complementing a sum negates each
  coefficient and complements the constant, since `~x = -x - 1`. Both sides
  use the same list of parts, even those that cancel. The library proves the
  calculation in `weighs_complement`. If it does not settle the equality,
  the solver can still invert wires without any new gates.
- **Cancellation.** The reader first tries the library proofs of
  `~x + 1 = -x`, `1 + ~x = -x` and `x - x = 0`. This matters even when
  the coefficient comparison could prove the same result. The small kernel
  can check the application of the theorem without computing a whole word.
- **Sharing.** If two operations read the same wires, `share.hthr` gives the second one
  the first one's output. The order of the inputs doesn't matter for `+`, `&`, `|` and
  `^`.
- **Trimming.** Lines, words and bits that the refutation never uses are left out
  before the certificate is built. Every one of them would make each clause longer.

## Rejected

- **LRAT text checked by `lib/std/tactic/sat/lrat.hthr`.** It keeps clauses in maps
  of lists. Each literal costs hundreds of steps, against a few for a packed word.
- **Asking the kernel for a SAT rule.** It would be a solver inside the trusted part.
- **Subtracting the refuted literals before propagation.** One can check
  whether `c.set & !s.refuted` is just the proposed literal or is empty.
  The two comparisons cost more than checking coverage of `c.set` by
  `s.refuted | l.this`. On ten carry, ordering and shift examples the kernel
  went from 29,219,125 to 31,288,764 steps. On the four [native
  files](../../work/checker-scale-and-speed.md#costs-of-checking-bit-vectors)
  it went from 62,627,267 to 65,318,554.
- **Other solver settings.** Fifteen were tried on three goals with several unknown
  shifts at 64 bits. The best one, `chrono=0`, halved one refutation and shortened the
  others by up to a tenth. All three were still too long, and the 64-bit carry goal
  cost twice as much.

## Open

- Several shifts that cannot share a single variable shift
  ([issue](../../issues/bv-decide-literal-cost.md)).
- Products of two unknown words
  ([issue](../../issues/bv-decide-multiplication-split.md)).
- Signed words `SInt`, and equality of whole records of words
  ([issue](../../issues/bv-decide-goal-shapes.md)).
