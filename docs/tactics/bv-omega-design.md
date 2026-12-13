# `bv_omega` and Heather CutSat

## Current implementation

Import `bitvec_omega` and write `bv_omega` in proof position. The elaborator
requests branch equations and invokes [`cutsat`](../../lib/std/tactic/cutsat.hthr)
through the tactic host. It retains the existing defaults, memoization and
counterexample reporting. There is no separate Rust word solver.

[`cutsat_reify`](../../lib/std/tactic/cutsat_reify.hthr) reads the goal and
locals from a snapshot. It represents each word by its natural value and
tracks widths, including symbolic widths, and modular arithmetic. On retry
it unfolds definitions and can identify calls with convertible hidden
arguments. Each new snapshot retains the active branch's assumptions.
Library facts such as `List::len_eq_put_at` and `window_fits_sound` enter
as lemma applications whose types the host infers.

The solver searches for a contradiction. The tactic prunes the resulting
certificate and constructs a term checked against the goal. For a failed
search, the diagnostic can distinguish a missing bound from an overflow by
comparing the integer and modular problems. See
[the migration issue](../../issues/omega-bv-omega-cutsat-subsumption.md).

## Historical design of the Rust solver

The following sections describe the removed source-generating implementation
and the bridge lemmas retained in `bitvec_omega.hthr`.

Status: implemented 2026-09-26. Anchor issues:
`issues/bitvec-nat-lifting-tactic.md` (the tactic and the verdicts it rests
on: flat per-word facts, a step into non-recursive definitions, arithmetic
leaves only) and `issues/bv-omega-check-cost.md` (the cost rounds that shaped
§2 and §6). Numbers live in those logs, not here.

## 1. What it is

`bv_omega` is a checking-position leaf, like `omega` (`docs/tactics/goal-combinators.md`).
At a goal about `x.toNat()` of words built from `add`, `sub`, `ofNat` and
`word_of_nat`, or byte extraction, it writes a proof as source: one fact per word, stating that
word's value, with every "does not overflow" and "does not borrow" side
condition discharged by `omega`. It elaborates that source at the goal and
lifts the result into a lemma of its own (§6). The result is an ordinary
proof the kernel checks. Nothing is added to the trusted base.

Wrap-around is not modelled in a word's fact. A word whose value would need
`mod` shows up as a side condition `omega` cannot prove, and the refusal
names it (§5). Two places read the wrap as a remainder instead: a word under
a low mask (§3.2), and a sum or difference a fact mentions, after a round in
which it may have wrapped (§5.2).

## 2. Facts, forms, bounds

A word `t`'s fact is `t.toNat() + Q = P`. `P` and `Q` are *forms*:
`c₁ * a₁ + (c₂ * a₂ + (… + k))`, literal coefficients over the call's atoms in
one fixed order, zero coefficients left out. An atom is the `toNat` of a word
the walk does not take apart (a leaf), or a Nat atom inside `ofNat(…)`. `+ Q`
on the left is how a difference stays in Nat. An `add` merges `P` with `P` and
`Q` with `Q`; a `sub` merges crosswise.

Merging two forms is one lemma step per atom (`form_step` when both have it,
`form_left`/`form_right` when one does), and the coefficients add as literals,
which the checker computes. So no fact needs a search, and a fact costs the
checker a few dozen steps.

A word's *bound* is `P < 2^n + Q` (no overflow). Bounds flow down, facts flow
up:

- a leaf's bound is its range (`toNat_lt_pow`);
- an `add`'s operand gets its bound from the `add`'s bound and its sibling's
  *sign* `Q <= P` (free when `Q` is zero; a `sub`'s no-borrow otherwise);
- a `sub`'s subtrahend gets its bound from the no-borrow and the minuend's
  bound;
- a word whose value a fact in scope bounds by a literal within the width,
  `x < k` or `x <= k` with `x` of the word's form `P` and `Q` zero, gets its
  bound from that fact (`below_top`, `below_top_le`): the writer stated it,
  as `c_fits: 1099511627776 * c < 1152921504606846976` does for
  `ofNat(1099511627776 * c)`;
- every other word's bound, the outermost words' and a `sub`'s minuend's, is
  a side condition for `omega`. So is each `sub`'s no-borrow, `Q <= P`.

Shared operands must not make bound dependencies cyclic: `w.sub(w)` cannot
get `w`'s bound from itself, and `w.add(w).sub(w)` must not pass it around
through the addition. A parent edge that would close a cycle is skipped,
leaving a stated bound or an independent side condition to supply it.

A side condition over no atoms (`5 < 2^64 + 0`) is a comparison of literals,
proved by `trivial`: the kernel decides `Le` of literals, `pow` included.

When the goal is a word's fact itself, it is read off the fact with no search:
`toNat(t) = r` where `r` reads as the form `P` and `Q` is zero
(`fact_value`), or `toNat(t) = a - b` where `a` and `b` read as `P` and `Q`
(`fact_diff`), either way round. Otherwise the goal is proved over Nat
variables: `(w: Nat) → w + Q = P → GOAL[w]`, by `omega`, before any fact
exists. A fact in scope over a word the walk takes apart is restated the same
way, under its own name so the original is hidden.

Each `omega` costs a floor of its own (reflection, a certificate elaborated
and gated), and a problem as small as a single bound pays mostly that floor.
So the shapes above exist to make no call where the answer is already
written down: in `decimal_line`'s word facts, all but `place_step`'s calls
now make at most one.

Shapes that were tried and measured against, with the reason each lost:

- *Facts relating a word to its operands* made each side condition carry the
  chain below it, and `omega`'s cost grows with the chain.
- *A normalisation side condition per `add`* was half of all `omega` calls.
- *Omega rows* (`OfNat(t.toNat()) = k + dot(C, atoms)`, normalising by
  computing `add_coeffs`) cost the checker thousands of steps per lemma
  application. Any list literal in a type does, Nat or Int.
- *`let` for the facts*: a fact names its operand's twice, and a transparent
  `let` makes that 2^depth paths through the kernel gate
  (`docs/language/have-design.md`). Every binding is `have`.
- *`omega` over a composite word's `toNat`*: its atom fallback, which fires on
  a call applied to a literal (the width), reduced the word into the bits of
  `add`. Hence the goal over Nat variables.

The side conditions form one balanced conjunction, proved leaf by leaf by
`omega` in the entry context, before the arithmetic word facts exist (the
ranges and comparison bridges in §3 are already available). Balanced, because
each nesting level costs the kernel's conversion stack; before the arithmetic
facts, because an `omega` after them would reflect every one of them.

A fact in scope can be about a composite word: `1 < n - i`, or a Nat fact
over `(n - i).toNat()`. Such a *hypothesis word*'s `toNat` is an atom to an
`omega` in the entry context, which cannot relate it to `n` and `i`, so a
side condition that needs it (`i + 2 <= n`, for `n - (i + 2)`'s no-borrow)
was unprovable there. The side conditions are therefore proved in stages: the
`k`th hypothesis word's own side conditions given the facts of the hypothesis
words before it, then the rest given every hypothesis word's fact. A stage
with facts is stated like the goal, over Nat variables
(`(w: Nat) → w + Q = P → bridges[w] → conditions`), and proved by `omega`
before any fact exists; once its words' facts are emitted it is applied to
them, and its conjunction is projected like the first stage's. A word built
from a literal is never a hypothesis word: its value is the literal. With no
hypothesis word there is one stage, as before. A failed proof re-checks each
side condition as its stage stated it (§5).

## 3. The walk

From every `toNat(n, t)` in the goal and in the Nat facts in scope, the walk
classifies `t` by its head:

| head | taken apart as |
|---|---|
| `BitVec::add(a, b)` | `add_form` over `a`, `b` |
| `BitVec::sub(a, b)` | `sub_form` over `a`, `b` |
| `BitVec::ofNat(c)` | `ofNat_form`, `c` read as a form |
| `word_of_nat(n, c)` | `word_of_nat_form`, `c` read as a form |
| `BitVec::take_low(n, m, x)` / `drop_low(n, m, x)` | half-word leaves, their ranges, and `x.toNat() = lo.toNat() + 2^n * hi.toNat()` |
| a definition | its reduct's, under a step budget |
| `BitVec::band(x, y)` | a leaf; beside it `toNat(x) % 2^k` when `y` is the low mask `ofNat(2^k - 1)` at a literal width (§3.2), else its range `toNat(x & y) <= m` when `y` is `ofNat(m)` with `m` a literal, else `<= toNat(y)` with `y` walked (`toNat_band_ofNat_le`, `toNat_band_le_right`; `issues/bv-omega-masked-word-bound.md`) |
| `BitVec::shift_right(x, k)`, `k` a numeral | a leaf, beside `q * 2^k <= toNat(x) < q * 2^k + 2^k` for its value `q`, with `x` walked (`toNat_shift_right_le`, `toNat_shift_right_lt`, where `bitvec_shift_nat` is loaded): the midpoint `lo + ((hi - lo) >> 1)` |
| `BitVec::shift_left(x, k)`, `k` a numeral, literal width `w` | a leaf, never stepped, beside `toNat = (toNat(x) * 2^k) % 2^w` with `x` walked (`toNat_shift_left_mod`): no side condition, a bound on `x` (`8 * g + 8 < U64_MOD`) rules the wrap out (`issues/u64-nat-bridge.md`) |
| `BitVec::bor(a << k, b)`, `k` a numeral at most the literal width | a leaf, never stepped, beside `2^k <= toNat(b) ∨ toNat = toNat(a << k) + toNat(b)` with both walked (`toNat_shift_left_bor_or`): a packed slot `(g << 3) \| lane` under `lane < 8` is a sum. Any other `\|` is a leaf |
| `BitVec::urem(x, d)` / `udiv(x, d)` (`x % d`, `x / d`) | a leaf, never stepped, beside its laws over its value, with `x` walked (§3.1) |
| a destructor of a value built in place (`Range(lo := x + 1, …).lo`) | what it projects, under the same budget |
| a local | a leaf |
| anything else | a leaf |

A definition (`double`, `times256`, `line_state_start`) is stepped through the
oracle's transparent head reducts until a known head appears; a head the
budget does not reach is a leaf. The fact is stated at the word as the walk
met it, and the kernel meets the δ-step once, in the fact's ascription.

A word whose `toNat` a fact in scope mentions is not unfolded. The writer
stated what they know at that level: `leading_zeros(x).toNat() = line_skip(n)`
is about the whole word. A known head is still taken apart.

Such a leaf *defined* by a fact, `toNat(t) = v` or `v = toNat(t)`, is stated
over `v` instead of over its own `toNat` (`leaf_value`): its form is `v`'s, as
the reader reads `v`, and its bound is still its range. So a goal over
`line_skip(n)` meets a fact over `line_skip(n)`, not over
`leading_zeros(…).toNat()`, and the two forms compare equal without `omega`.
It is still a leaf for the goal over Nat variables: its `toNat` stays an atom
there, beside the fact that defines it. A cycle of definitions ends in a
plain leaf.

The reader inside `ofNat(c)` understands literals, `+`, `Succ`, a literal
factor on either side, and the `toNat` of a word with no subtraction below it
(its fact then states its value). Anything else is a Nat atom. Coefficients
are spelled on the left (`4 * a`): `mul` recurses on its second argument.

A word that appears only in a fact in scope, not in the goal, is optional: it
may overflow or borrow where the goal's words do not. The first attempt
restates every such fact untried; only if the checker refuses the proof does
the careful attempt (§5) try each fact's new side conditions first and leave
the fact alone when one fails. A fact left alone is tried again once a later
one is taken, since that one's comparison may be what its side conditions
needed (`1 < n - i` written before `i < n`). Trying them first had cost an `omega` per new
side condition on every call, and the bundle then proved each one again.

Byte decomposition is shared by the two halves of a split. Literal widths
spell `2^n` as a literal coefficient for `omega`; an open width retains the
power expression. The input is walked too, so extracting from an arithmetic
word uses its ordinary value fact. Definitions of either half retain their
written name, with equality facts connecting additional aliases.

An unsigned comparison equation in scope, in either orientation, supplies
`a.toNat() < b.toNat()` for `True`, or `b.toNat() <= a.toNat()` for `False`.
The other tests a `match h:` or an `if h:` puts in scope are read the same
way, each through its `bitvec_omega` lemma: `a.unsigned_le_bit(b)` (`<=`, or
`>` for `False`), `a.eq_bit(b)` (`=`, or `≠`), and the propositions `a < b`
and `a <= b` at a word (issues/decreases-word-measures-by-hand.md). A plain
equation of words in scope, `same: fill = 63` either way round, gives
`fill.toNat() = 63.toNat()` (`toNat_of_eq`), which with the literal's value
bridge refutes a branch the context rules out. The other branch of a test,
a negated order `¬(a <= b)` or `¬(a < b)` at a word, reads as the order the
other way round (`unsigned_not_le_prop`, `unsigned_not_lt_prop`;
issues/bv-omega-negated-word-order.md).
The check that a window fits without a sum that may wrap,
`word_fits::window_fits(base, len, limit)` (`lib/native/runtime/word_fits.hthr`),
equal to `True` either way round, gives `toNat(base) + toNat(len) <=
toNat(limit)` through `window_fits_sound`, and equal to `False` gives
`toNat(limit) < toNat(base) + toNat(len)` through `window_fits_false`
(issues/bv-omega-fits-through-wrapping-sum.md): a store's `fits` is then
found from `if ok: window_fits(…)`, the test the code runs. The tactic
knows the check by name, as it knows the tests above; only where its law is
in scope.
These bridge facts are available before side conditions and are restated
under the same names when the arithmetic goal generalises composite words.
Words appearing only in a comparison remain optional in the careful attempt.
For a comparison operand built by `ofNat` or `word_of_nat`, an independently
checked fit bound permits its value equation before the side conditions too.
This lets a comparison against `ofNat(c)` justify a subtraction's no-borrow
condition over `c`. When that bound fails, the comparison supplies no equation
equating the operand's value with the Nat it was built from.

### 3.1 Remainders and quotients

A remainder or a quotient of words has no form: its long division
(`bitvec_div`) steps to a match on a comparison of bits, which a reduct
budget only pays for. So `x % d` and `x / d` are leaves, and the walk
states beside each what a hash table's slot index and a span's chunk count
need, every fact a lemma of `bitvec_div` over the words' values:

- `x % d <= x`, whatever the divisor (`toNat_urem_le`): by zero the
  remainder is the dividend.
- A divisor `ofNat(c)` of a positive literal within a literal width has the
  value `c`, through `toNat_ofNat(w, c, trivial)`, and its facts are plain:
  `x % c < c` (`toNat_urem_lt_value`), and for `x / c` the two bounds
  `q * c <= x < q * c + c` (`toNat_udiv_mul_le_value`,
  `toNat_udiv_lt_value`), as `x >> k` is read. Where both `x / c` and
  `x % c` are words of the call, the link `x = q * c + r`
  (`udiv_urem_value`).
- Any other divisor `d` is a word of its own, and its bounds hold only away
  from zero, so each is a disjunction: `d <= 0 ∨ x % d < d`
  (`toNat_urem_lt_or`, the second half of `DivMod::Spec`) and
  `d <= 0 ∨ x / d <= x` (`toNat_udiv_le_or`). `omega` splits a disjunction
  only after refuting without splits has failed, so a call that does not
  need the bound pays nothing for it, and one that does needs the divisor
  known positive: a test `0 < d` on the path, its value's `0 < d.toNat()`,
  or `d ≠ 0`, which is read like the other comparisons in scope, as
  `toNat(d) ≠ toNat(0)` (`toNat_ne_of_ne`).

Not stated: the link over a divisor that is not a literal, `x = q * d + r`,
which is a product of two atoms. `omega` would keep `q * d` as an atom of
its own, so it would serve only a goal that spells that product over Nat;
a goal over words spells it `x / d * d`, a multiplication of words, which
the walk does not take apart. `omega` itself reads Nat `%` and `/` only at
a literal divisor (issues/omega-nonliteral-div-mod-facts.md).

### 3.2 Low masks: arithmetic modulo a power of two

A hash table's slot index is `(j + 1) & 3`, and backward shifting's distance
`(j - i) & 3`: arithmetic modulo four on words
(issues/bv-omega-word-arithmetic-modulo.md). A mask that is a bound only
leaves `omega` a model at `j = 3`, so a mask `ofNat(m)` with `m = 2^k - 1`,
at a literal width of at least `k` and with `bitvec_shift_nat` loaded,
states the remainder instead of the bound:

- over an `add` or a `sub`, through the wrap, with the operation never
  taken apart: `toNat((a + b) & m) = (toNat(a) + toNat(b)) % 2^k`
  (`toNat_band_low_mask_add`) and `toNat((a - b) & m) = (toNat(a) + 2^w -
  toNat(b)) % 2^k` (`toNat_band_low_mask_sub`). A carry or a borrow is then
  a case of the remainder's quotient, which `omega` reads, not a side
  condition: `(j - i) & 3` for slots below four needs no `i <= j`, and
  `(j + 1) & 255` needs no `j + 1 < 2^64`. The operands are words of their
  own.
- over anything else, `toNat(x & m) = toNat(x) % 2^k`
  (`toNat_band_low_mask`), `x` a word of its own.

`2^w` is a literal coefficient of `omega`'s, and only under `% 2^k`, so the
remainder's quotient has a small coefficient. A mask that is not a low mask
is a bound, as before.

## 4. Scope

- Goals: whatever `omega` accepts, over the lifted atoms, and a word's fact
  itself, including as a truncated difference `P - Q` (§2). Word equality
  goals reduce to equality of their Nat values through `ofNat_toNat`;
  equality with `ofNat(c)` uses a value equation directly. An unsigned
  comparison equal to `True` or `False`, in either orientation, reduces to
  the corresponding Nat order, as do the `<=` bit equal to a constructor and
  the propositions `a < b` and `a <= b` at a word (`unsigned_le_of_true`,
  `unsigned_lt_of_nat`, …). Each bridge is an ordinary lemma application
  over a checking-position `bv_omega` subgoal.
- Guards as goals (`guard_goal`): `g = c` for a constructor `c` and `g`
  built by `&&`, `||` and `!` over tests, or an `eq_bit` test, is proved
  connective by connective through `bitvec_omega::guard_*`, each other test
  a smaller `bv_omega` goal the bridges above prove. A conjunction equal to
  `False` is proved as "the right part is `False` under the left part being
  `True`" (`guard_and_false`), a disjunction equal to `True` dually: the
  nested call reads the assumed verdict as a fact, so neither side has to
  be chosen up front. `reflect` reads the same tests through the
  `Reflection`s `reflect_bitvec.hthr` registers.
- Operations: `add`, `sub`, `ofNat`, `word_of_nat`, `take_low`, `drop_low`,
  and definitions that step to them; `x & y` (a low mask as a remainder,
  §3.2), `zero_extend`, `x >> k` at
  a numeral `k`, `x % d` and `x / d` as leaves with facts beside them (§3's
  table, §3.1).
- Width constants and fits (`width_bridges`, `issues/u64-nat-bridge.md`):
  a fact `n.fits(w)` (or `x.fits(w)` of a word) is restated as `n < 2^w`,
  a goal `n.fits(w)` is proved as one, and `U8_MOD` … `U64_MOD`, `U8_MAX` …
  `U64_MAX` are equated to their values where the goal or a fact mentions
  them; `omega` alone reads them as atoms. A goal `a ≠ b` at a word is
  proved from `toNat(a) ≠ toNat(b)` (`word_ne`).
- From a tactic: the request `BvArith(goal, facts)` (`bv_arith_at`) is
  `bv_omega` at a goal with extra facts, as `Arith` is `omega`; `solver_bv`'s
  `bv_mod` tries it once per goal over words, so `cs_grind` closes them.
- Goals read through their reducts: a defined proposition that mentions no
  word (`p.Holds()` whose match is on a constructor) is unfolded until one
  does, as `omega` unfolds one; and a subterm with no source spelling, such
  as `b.next.lo` where `b` is a constructor's payload after a step like
  `Pass::Keeps` reduces, is read as its first reduct that spells, one headed
  by a call where the budget reaches one (`aliased_goal`; a call that steps
  to a local, `s.put(…).len()` of a `Bytes(n)`, is the first case). The
  proof is written for the read goal and checked against the original by
  conversion. A conjunct of an anonymous pair, `⟨bv_omega, …⟩`, meets such
  goals.
- Facts in scope: a comparison whose operands have no spelling in the
  context (a binder another one shadows, as in an `induct` case) is left
  out, not a failure of the whole call. An `if e: y = x` binder, typed by
  the code of its proposition (`decide_true(P, bit)`), is read as the
  equation it decodes to. A record hypothesis's fields that are not
  functions are read as `v.field` beside the record (`local_facts`, a few
  records deep), as `∧`'s sides are, so `v: UfValid(p, n)` gives
  `v.len: p.len() = n.toNat()` with no `let` first.
- As `omega`'s fallback (the `decreases` closer and `known`): when the goal
  mentions a word's `toNat` or is a word's own comparison. Byte extraction and comparison bridges
  are recorded in `issues/bv-omega-bytes-and-comparisons.md`. `split_all` also
  splits matches stuck on unsigned word comparisons and supplies their branch
  equations to the leaf (`docs/tactics/goal-combinators.md`,
  `issues/bv-omega-split-stuck-comparison.md`).

## 5. Failure

The first proof is optimistic: a goal read off a word's fact, and facts
restated without trying their side conditions. If the checker refuses it,
`bv_omega` writes the careful proof — the goal by `omega`, optional facts
tried first — and checks that; a proof that would have succeeded carefully
still succeeds. If the careful proof fails, `bv_omega` re-checks the side
conditions one at a time and reports the first one `omega` refuses, with the word it came from:
"`double(y)` may overflow 64 bits; `omega` could not prove `…`", then omega's
own residual. If every side condition checks, the goal step failed, and its
error is reported with the generated proof.

### 5.1 Words kept whole

A word the walk can take apart is not always one it should. The binary
search's midpoint `lo + ((hi - lo) >> 1)` is an addition, so its fact needs
its no-overflow, and the shift is a leaf: nothing says it is at most
`hi - lo`, so `omega` cannot prove `lo + s < 2^64`. Yet the facts in scope,
`mid < hi`, are about the midpoint itself, and as an atom it needs nothing
else (issues/bv-omega-let-alias-taken-apart.md).

So before reporting a refusal, `bv_omega` re-checks the side conditions,
and for each one `omega` refuses it keeps some words *whole*: leaves
whatever their head, their `toNat` an atom bounded by its range and by the
facts that mention it. Which words: under the failing condition's word
(itself included), the innermost ones whose `toNat` a fact in scope or a
comparison bridge mentions, since a fact is the only thing an atom is known
by. A word no fact mentions would be known by its range alone, so it is
never kept, and a refusal with only such words fails as before; except a
value word `ofNat(c)` with `c` no literal (`xs.len_u64()`), which kept whole
is read through its wrap, `toNat = c % 2^w` (`value_wrap`), so
`xs.len_u64().toNat() <= xs.len()` needs no fit. For `mid + 1 <= hi`, the failing condition
is `mid + 1`'s, and both `mid + 1` and `mid` are mentioned; `mid` is
innermost, so `mid + 1` is still taken apart over it, and its bound follows
from `mid < hi`.

The proof is then written again, carefully, with those words kept whole,
for at most `ATOM_ROUNDS` rounds, each keeping more. It only ever runs
after the careful proof failed, so a goal `bv_omega` proved before is
proved as before. A refusal pays for it where it is common, as in a
`decreases` discharge or a `simp_only` branch the context does not decide:
past the first failing condition, which the diagnosis needs anyway, only a
condition that would keep a new word is re-checked. If no round succeeds, the refusal is the careful proof's,
naming its first failing condition: keeping words whole explains nothing a
user can act on.

### 5.2 Sums that may wrap

A fact in scope about a sum of words, `base + len <= 16`, needs that
sum's no-overflow before it can be restated over `toNat(base) +
toNat(len)`; where `omega` cannot prove it, the careful attempt leaves the
fact out (§3). That is right when the sum may wrap, but it also loses a
fact that rules the wrap out: `base <= base + len` is false exactly where
the sum wrapped (a wrapped sum is below each operand), and it too is a fact
about the sum.

So a sum or a difference at a literal width whose side condition failed
where a fact mentions it is recorded (`Generated::wrapping`), and the next
round (§5.1's loop) keeps it whole and reads it through its wrap:
`toNat(a + b) = (toNat(a) + toNat(b)) % 2^w` (`toNat_add_mod`), `toNat(a -
b) = (toNat(a) + 2^w - toNat(b)) % 2^w` (`toNat_sub_mod`), operands words of
their own, as §3.2 reads a masked sum. The facts about it are then taken
with no side condition, the carry is a case of the remainder's quotient,
and `base <= base + len` beside `base + len <= 16` proves `toNat(base) +
toNat(len) <= 16`. Only words recorded this way are read through their
wrap; a word §5.1 keeps whole for another reason stays a plain leaf, since
walking its operands would add side conditions a proof that succeeded did
not have.

When the proof is still refused, the refusal says the sum may wrap: a
diagnosed `a + b` may overflow, and a goal-step failure after a fact about
a sum was left out, both add that a test of `a + b` does not bound `a` and
`b` (at `a = 2^64 - 1`, `b = 2` the sum is 1) and name spellings that do
not wrap: `b <= limit ∧ a <= limit - b`, `window_fits(a, b, limit)`, or a
carry test beside the sum. The reader's first guess is that the tactic is
weak; at a wrapping model the claim is false (the `¬` theorems in
`lib/_tests/native/runtime/word_fits_tests.hthr`).

## 6. Lifting

A proof inline in a declaration's body is checked, respelled, substituted and
imaged with the whole body, deep under its binders, and the kernel's term
handling there is sized by the context (a profile of `decimal_line`'s
`place_step` is flat across allocation, drops, shifts and substitutions). A
hand proof avoids that by putting its arithmetic in lemmas. `bv_omega` does
the same for itself, and so does a written `omega` (`elab_omega`; the calls
inside a certificate or a generated proof stay inline, since the proof
around them is lifted whole; omega-measure-reduction-design.md §27):

- It stores its checked proof in a *proved slot* of the declaration's goal
  arena (`goals.rs`), over the current context, and returns the slot's
  reference `u^id(Γ)`: the reference a hole gets. `count_holes` reserves one
  slot per `bv_omega` and per `omega` in the source, so no slot forces a restart. A site met
  again in another context (a block cloned into several branches) stays
  inline.
- At the gate, `lift_proved` moves each proved slot out of the goal world into
  Ψ followed by the lifted proofs before it: a later proof may refer to an
  earlier one, since a `let` bound to one is inlined into what follows. Any
  other goal in a lifted proof is refused. The context is kernel-checked, then
  the statement and proof go through the ordinary gate (`gate_bodied`: cache,
  statement, proof inline or on the pool) as an opaque global
  `decl#auxN` in that context.
- The declaration's committed globals are shifted up past the lifted ones
  (`shift_global_above`), the slots are substituted by references to them,
  and the declaration is gated in Ψ extended by them. `commit_decl` pushes
  them just before the declaration's own binding. They carry no name: like a
  key-less generated definition, they travel in the module's Ψ suffix.

The lemma closes over the whole context. What that costs, and a relevance
filter, are `issues/bv-omega-check-cost.md`'s.

### 6.1 Named values: `omega`'s atom list

The same arena holds *transparent* slots, for a value a tactic would
otherwise spell at every use. `omega` is the one user. Its certificate
mentions its atom list in every `basis(i, atoms)`, `zeros(atoms)` and lemma
argument, and each literal copy costs the checker a full list check: on a
small goal the copies were essentially the whole kernel cost. The certificate
instead names the list `__omega_atoms`. The `omega` arm then works in three
steps:

- It elaborates the literal once, checked at `list::List<int::Int>`, since an
  empty list infers nothing.
- It stores the value in a transparent slot (`allocate_transparent`). The
  same value in the same context shares one slot.
- It checks the certificate with the name bound as an alias to the slot's
  reference.

A transparent slot is a definition in both worlds:

- **While the declaration elaborates**, conversion must compute
  `basis(i, atoms)` and the rows built from it. The semantic oracle's δ world
  and the goal world therefore carry the slot's body, scoped in committed Ψ.
  A value or context that mentions a goal cannot be scoped there and stays
  inline.
- **At the gate**, `lift_proved` lifts transparent slots alongside proved
  ones, in slot order, as definitions (`body: Some`). A proof lifted after
  one refers to it like an earlier proof.

Capacity is reserved up front by `count_tactic_slots`: two slots per
`omega`, since an equality goal is two calls, and a few per `bv_omega`, for
the `omega` calls in the proof it writes. An allocation past the reservation
requests a restart with double the capacity and aborts the attempt. A
declaration with a restart pending is never gated: the attempt is discarded
whatever it returns, and gating it had cost a full check of the inline
certificate. Where restarts are off, the list stays inline, as it was.
