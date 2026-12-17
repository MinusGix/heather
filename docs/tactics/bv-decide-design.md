# `bv_decide`: fixed-width claims by SAT, checked by the kernel

`by bv_decide()` proves an equation between words (`a = b` at `BitVec(n)`),
between Booleans (`p = q`), or a Boolean claim (`p = True`) whose atoms are
local words and Booleans. It is Lean's `bv_decide` design carried into
Heather: the bit-blaster and the LRAT checker are proved once; the reader,
the solver and the proof's layout are untrusted generators whose output the
kernel checks.

```
theorem add_comm8(x, y: u8): x + y = y + x { by bv_decide() }
theorem cont_word(c: u8): (word(c) & 0xC0).eq_bit(0x80) = (utf8::bit7(c) && !utf8::bit6(c)) { by bv_decide() }
```

A false claim fails with values that falsify it:
`bv_decide: the claim is false at x = 0, y = 128`.

## The pieces

| Piece | Where | Trusted? |
|---|---|---|
| `BVExpr`, `BVPred`, their `eval` | `lib/std/tactic/bitblast.hthr` | statement only |
| Bit-blaster to an and-inverter graph, Tseitin clauses, `BVPred::unsat_sound` | `lib/std/tactic/bitblast.hthr` | proved |
| The normalizer, `BVPred::norm_eval`, `BVPred::norm_unsat_sound` | `lib/std/tactic/bv_normalize.hthr` | proved |
| LRAT checker and the staged refutation lemmas (`Reaches`, `reaches_*`) | `lib/std/tactic/lrat.hthr` | proved |
| The `Sat(cs, vars)` request: CaDiCaL, the proof's layout as one term | `crates/elab/src/host/sat.rs`, `crates/sat` | no: the kernel checks the term |
| The reader, the layout of the atoms, the read-back | `lib/std/tactic/bv_decide.hthr` | no: an ordinary tactic |

## The proof the tactic builds

1. **Read.** The goal's sides are read into a `BVPred` over atoms, numbered in
   order of first appearance: each local word (with its width, read off its
   type) and each local Boolean. A definition the reader does not recognize
   is unfolded once and read again (`bv_unfolded`), so `utf8::bit7(c)` reads
   as `PBit(8, c, 7)` through `drop_low` and `head_bit`. Atoms are laid into
   one bit stream, words first at the sum of the widths before them, then
   Booleans, one bit each; `K` is the stream's length.
2. **Normalize.** `p.norm()` (below) is what is blasted: chains of one
   associative and commutative operation flattened, sorted and merged, so
   that `x + y = y + x` and `x - y + y = x` arrive as constants.
3. **Decide.** The tactic asks `sat(BVPred::clauses(p.norm(), K), K + 1)`. The host
   evaluates the clause term (closed: the predicate is a literal), runs
   CaDiCaL, and answers with a model or a refutation term
   `reaches_refutes(cs, …) : (v) → all_true(cs, v) = False`.
4. **Bridge.** `BVPred::norm_unsat_sound(p, K, refutation, L)` gives
   `p.eval(λ k => Succ(k).leb(K) && L(k)) = True` at the layout
   `L = lay_word(x, 0, lay_word(y, 8, …, lay_bool(b, 16, no_bits)))`.
   Each side of the claim is abstracted over the word atoms
   (`abstract_over`), and each atom is put back in place of its window by
   congruence (`layout_cong`, `layout_congr`), its window read back by a
   chain of `window_lay_past` steps ending in `window_lay_here`. A Boolean
   atom needs no read-back: its bit is `lay_bool`'s at a numeral, which
   evaluates. `layout_eq`, `layout_iff` or `layout_true` closes the goal.

The predicate's `eval` must meet the claim's own spelling under
conversion, so each constructor's `eval` is the library operation the
reader read it from (`BAdd` is `BitVec::add`, `PXor` is `Bool::xor`). An
operation read as a combination of others (`xor` as `¬(p ↔ q)`) does not
meet, and fails at the kernel; give it a constructor of its own.

## Normalizing first

`lib/std/tactic/bv_normalize.hthr` rewrites the predicate before it is
blasted, and proves once that the result means the same at every input
(`BVPred::norm_eval`), so nothing it does is trusted. A chain of `+`, `*`,
`&`, `|` or `bxor` (`AC`) is flattened (`AC::flat`, with `a - b` as
`a + -b`), its operands sorted by a structural order (`BVExpr::key`:
constants first, a negation just after what it negates), and neighbours
merged (`AC::merge`): constants folded for `+` and `*`, `x & x` and `x | x`
to `x`, `x bxor x` and `t + -t` cancelled, units dropped. The sort compares
anything it likes: a sort is a permutation, and the chain's value
(`AC::fold`) is invariant under permutations of an associative and
commutative operation. An equation whose sides normalize to one expression
(`BVExpr::same`) becomes `PConst(True)`, which blasts to a single clause
refuted in one step.

This is where sharing equal subcircuits pays off most: two spellings of one
word meet before any gate is built. Hash-consing every and gate instead
(issues/bv-decide-shared-subcircuits.md) was built and set aside: each
lookup and insertion in a `NatMap` table costs the kernel several hundred
steps while it builds the circuit inside a conversion, ten times the gate
itself, which put 64-bit circuits past one conversion's budget. A level of
a lookup reads the key's low bit as `Nat::low_bit`, a recursion two at a
time like `half` that the kernel runs on a numeral in a few steps (it was
`n - 2·⌊n/2⌋`, a halving, a product and a difference); that took between a
tenth and a third off each proof check in the probes.

An expression is normalized at the width it is read at
(`BVExpr::norm(e, n)`; a slice's operand at its own), since a constant is
a residue: `255` is all ones at eight bits and a low mask at sixteen. So
a mask of all ones at the chain's width is `&`'s unit and is dropped
(`AC::is_unit`, by `low_mask_eq_ofNat`), and `x & 0` takes the whole chain
to `0` (`AC::and_merge`: the zero sorts first among the constants, the
`x | 0` and `x bxor 0` units were already dropped). The all-ones test
compares with a written-out numeral at 8, 16, 32 and 64 bits
(`AC::ones_at`) rather than computing `2^n`: the normalization runs again
wherever the clauses are computed, once per piece of a refutation, and a
power at every test showed in the step counts of mask-heavy claims. A
64-bit operation
under the generated ISA models' operand-size mask, `((a & m) + (b & m)) &
m` with `m = 2^64 - 1`, is then `a + b` before any gate is built. A low
mask narrower than the word (`x & 0xFFFFFFFF` at 64 bits) is left to the
solver.

A rule is a case of `AC::merge` (with its equation in `AC::merge_ok`) or of
`BVExpr::norm` (with its case in `BVExpr::norm_eval`).

## The refutation as one term

Every obligation in the refutation is `X = True` or `X = literal` by
`refl`, so each is one conversion, inside the kernel's per-conversion fuel.
The host cuts the solver's proof into stages (`refutation` in
`crates/elab/src/host/sat.rs`):

- **Pieces** (`reaches_piece`): the clause list as the tactic wrote it
  (`BVPred::clauses(p, K)`) is met against the host's spelling of it a
  piece of `PIECE` clauses at a time: `cs.take(n) = chunks` by `refl`, the
  rest left as `cs.drop(n)` for the next piece. Meeting a 64-bit adder's
  4193 clauses in one conversion passed the budget; each piece computes the
  list again, which is cheap next to comparing it.
- **Build** (`reaches_build`): the input clauses the proof uses, a run of
  consecutive ones at a time (at most `BUILD_PER`), inserted into the
  formula; every `BUILD_EVERY` runs, and after the last, the formula as a
  literal trie.
- **Drop** (`reaches_drop`): runs of input clauses no step names are never
  inserted. Dropping hypotheses is sound for a refutation.
- **Add** (`reaches_add`): the solver's steps, a chunk at a time, cut by the
  hinted literals they read (`STEP_PER`, 500: on a 64-bit adder's proof
  chunks of 800 passed the budget, since lookups deepen as the formula and
  the variables grow); every `EVERY` chunks the formula
  becomes a literal again (`reaches_add_at`), so a stage replays at most
  `EVERY` chunks of insertions.
- **Done** (`reaches_done`): the last chunk derives the empty clause.

Each stage's statement is read off the lemma instantiated at its
arguments, so a stage's type and the type its parent expects are the same
term; built any other way they are compared by evaluation, which is slow.

### Cost shape

- A step chunk's check is linear in the hinted literals it reads: each is
  a lookup of its variable in the assignment and each hint a lookup of a
  clause by id, both logarithmic. This dominates.
- Replaying an earlier chunk's insertions (`add_all`, no checking) is a
  small fraction of checking it, which is why literals are needed only
  every few chunks.
- A literal checkpoint costs about what inserting its new clauses costs;
  comparing the computed trie with the literal is cheap, since consecutive
  literals share every untouched subtree.
- Pruning a checkpoint to the clauses later steps still name
  (`reaches_keep`, `reaches_trim`) costs a lookup and an insertion per kept
  clause, which at thousands of live clauses is several times the budget;
  it is kept for experiments (`SAT_KEEP=1`) and off by default.
- The solver's proofs are long even for small claims: reassociating three
  4-bit additions takes about 5000 hints (CaDiCaL's options barely move it,
  `HEATHER_SAT_OPTIONS=name=value,…` to try more), and each hinted literal
  costs the kernel several hundred steps. So a claim's check time is the
  proof's length times that constant: a few seconds for chained byte
  arithmetic, tens of seconds for 64-bit `x + y = y + x`. The checker's
  constant (`lib/std/tactic/lrat.hthr`'s lookups through two tries) is the
  lever for every claim at once.
- Multiplication is hard for any SAT solver: blasted, 8-bit `x * y = y * x`
  is over a million hints. The normalizer decides it at any width before
  any solver runs; a claim it cannot close (`x * (y + z) = x * y + x * z`)
  is out of reach past a few bits. Multiplication by a constant is cheap.
- Claims the normalizer closes cost the reader and one tiny refutation:
  64-bit `x + y = y + x` or reassociating three words checks in about a
  tenth of a second.

`HEATHER_SAT_TRACE=1` prints the clause and step counts, each stage, and
the fraction of the budget each obligation needs (found by bisection, so
slow).

## What it reads

Words: `+ - *`, negation, `& | bxor`, `complement`, `<< >>` by a numeral,
numerals, `zero_extend`, `truncate`, `take_low`, `drop_low`,
`sign_extend`, `concat`, `tail_bits`, and changes of width at numeral
widths: `widen_bits(w, n, x, s)` (the generated ISA models' `w2w`), and
`resize` and `sresize` (`sw2sw`), which are it with `s` `False` and the
sign bit. No wider than `n`, it is a slice (`BFrom`), whatever `s` is;
wider, a slice again when `s` is `False` (a zero extension) or a sign
extension (`BSext`) when `s` is `x`'s sign bit; another `s` is refused.
Nothing new is trusted or proved: each meets the call it was read from
under conversion at numeral widths, as `truncate` and `zero_extend` do.
Booleans: `&& || !`, `xor`, `bool_eq`, `eq_bit`,
`unsigned_lt_bit` and `borrow_sub_bit` (the same bit, CMP's CF),
`signed_lt_bit`, `bit_at` at a numeral, `head_bit`.
Atoms are locals, and a word-valued call that takes an argument the
bit-blaster cannot model (a list: `s.byte_within(n, i)`), taken whole: one
atom per call, two calls the same by conversion being one atom
(`bv_term_atom`), abstracted out of a claim's sides by the host's
`Abstract`, which takes any term. An equation whose left side is such a
call is first read as a word chosen by its tests (below), so a byte table
over a list's bytes reads its tests and takes only the reads whole.
Anything else is unfolded, and refused when it cannot be.

A claim is `a = b` between words, `p = q` between Booleans, `p = True`, or
`a < b`, `a <= b`, `a ≠ b` between words (`BVClaim`): `<` reads as
`unsigned_lt_bit`, `a <= b` as `!b.unsigned_lt_bit(a)`, `≠` as the negated
equation. The goal is one; so is every hypothesis the reader can take, and
a local it cannot read (a `Nat`, a claim over other types) is passed over,
which is sound since dropping a hypothesis only weakens what is refuted. The
predicate refuted is `¬h₁ ∨ … ∨ ¬hₖ ∨ goal` over one set of atoms, so a
counterexample names values that meet every hypothesis it read. A model is
reported as "the claim is false at …" only when nothing was passed over and
no word was taken whole: a statement it passed over (an equation, a
comparison, a connective) may be what excludes the model, so the tactic then
says it is undecided and names that hypothesis (`bv_set_aside`); and a word
taken whole may be tied to the others (two reads of one register), so its
value is shown as an assumption the counterexample rests on. A split's case
equation is a hypothesis like any other, which is how a test the reader could
not read once produced a false counterexample
(issues/bv-decide-borrow-bit-false-witness.md). The read-back is
the goal's, below `k` uses of `layout_imp`, each fed its hypothesis's proof
carried to the layout by `layout_*_hyp`, the converse of the goal's
bridge.

**Numbers of words** (2026-11-18). `a.toNat() < b.toNat()`, `<=`, `=` and
`≠`, either side a word's number or a numeral, and `Nat::leb` and
`Nat::same` of them as Booleans, read as a comparison of the two words'
numbers in a circuit wide enough for both (`PNatLe`, `PNatLt`, `PNatEq`,
bridged by `layout_nat_*`). `Succ(n)`, `n + 1` and `ofNat` at either arity are
read.

**Negations** come in both spellings a proof meets: `¬(a < b)` and
`a < b → False` (an arm's refuted test reads the second way). Each
comparison has its negated claim (`CNLt`, `CNLe`, `CNatNLt`, `CNatNLe`),
read as the flipped comparison where that is the same claim (`¬(a < b)` as
`b <= a`), with `layout_nlt`/`layout_nle`/`layout_nat_nlt`/`layout_nat_nle`
and their `_hyp` converses.

**A word chosen by an `if`** (2026-11-18). A program's verdict is often a
word that a test picks (`if c & 0xC0 = 0x80 { … 1 } else { 0 }`); the
reader does not read a `match`. When reading fails, `bv_decide` looks for
such a word: unfolding a word-typed term one definition at a time, as the
reader does (the host's `whnf` would go on into the test, where a word's
own representation is spelled out), to a `match` on a Boolean, inner calls
first. The goal is split on that test (`cases`, which abstracts it inside a
call's unfolding too, `goal_combinators::co_occurrences`, even under a word
operation the search does not unfold), and each case decided again with the
match now at a constructor, whose selected arm the reader reads. Splits
along a path are bounded at eight, and a case that fails says which test it
was a case of. `examples/utf8/utf8_check.hthr`'s `two_decides` relates the
decoder to the program's `utf8_two` this way, with no lemma restating the
program's tests as one Boolean.

**A word chosen by a test, without splitting** (2026-11-18). An
equation `x = k` whose `x` unfolds to a `match` on a Boolean test is read
as the statement `(c ∧ a = k) ∨ (¬c ∧ b = k)` (`SIte`), `a` and `b` the
arms, each read again, so nested `if`s become one predicate and one SAT
call instead of `2^k` cases. The arms are found by abstracting the match
over its test (the host's `Abstract` takes any term now, every occurrence
as written becoming the parameter) and taking that function at `True` and
`False` by β and ι alone (`Unfold` reduces a head that computes without a
definition): the transparent `whnf` gives up spelling an arm that is stuck
on a call that unfolds far, and goes on into a word's representation when
it does not. The bridge states the word as `c.select(a, b)`, which converts
with the program's `if` (both are one `match` on `c`), so no function of
the test enters the proof, and passes each part's predicate as held terms
(`layout_ite_p`): its verdict is then written as the statement's own and
the kernel meets the two without evaluating either. A claim's proof is held
too (`bv_held`), or a table of tests is one returned `Expr` past the host's
read budget. When this reading fails the split above is still tried.

Cost: `lib/_tests/std/tactic/bv_decide_tests.hthr`'s `table_*` (Unicode's
Table 3-7 over four bytes, five levels and two five-way conjunctions)
decide in a few seconds at `u8`. The same table over 64-bit words widened
from bytes is past one conversion: the tactic's clause list is computed by
evaluation once per piece (`reaches_piece`), and a 64-bit comparison's
circuit is eight times a byte's. Narrowing a comparison of zero-extended
words to the width that holds them would retire that.

**Statements joined by connectives** (2026-11-18). A goal or hypothesis
is a tree of `∧ ∨ ↔ ¬` and `False` over claims (`BVStmt`), read to the
Boolean tree of its claims' predicates (`&& || bool_eq !`, `False`), so a
loop's condition written as one Prop (`c & 0xC0 = 0x80 ∧ (b ≠ 0xE0 ∨ 0xA0
<= c)`) and its negation in the refused arm read as they stand. One
structurally recursive bridge (`BVCx::bridge`) carries a proof across each
connective in either direction with `layout_and`/`_or`/`_not`/`_iff_p`/
`_false` and their `_hyp` converses (lib/std/tactic/bitblast.hthr). `∨` and
`¬` as goals, and `∨`, `¬` and `↔` as hypotheses, take their parts' bridges
as functions, so a part nested under another is a λ whose binder the host
places under the enclosing part's (`assume(…, under)`); placed at the root
it is not in scope there. `¬P` reads only as a negation of a statement it
can read; `P → False` with `P` a claim keeps its claim reading.

**A machine's register file and flags** (2026-12-05). A lifted program's
effect is a register read of the state its block computes
(`read_gpr(Rax, c_max_popped(c_max_regs(g)))`), which takes the register
file, a type the blaster cannot model. Before taking such a call whole the
reader spells it on (`Spell`, `bv_spelled_or_whole`) and reads what it
becomes, so a register read reaches the word a write put there. A field of a
record a call builds (`sub_flags(b, a).cf`, `….rax`) has no definition at
its head, so `Unfold` refuses it; the reader spells it on too, to the
field's value (`b.borrow_sub_bit(a)`). A `match` on a closed test that
computes (a register file's dispatch on `same(Rax, Rax)`) is read as the arm
its test's value selects, taken by β and ι on the match abstracted over its
test so it stays in the goal's scope (`bv_computed_arm`), and is not a case
to split on. The statement-level ite reading (`bv_ite_of`) follows the same
steps to a CMOV's select on `condition_holds(cc, flags)`, and is tried
whenever a plain reading had to take a word whole. A split's case runs its
bridge's λs under the case equation's binder (`BVCx::under`): under the
root's, the terms read in the case are in a sibling scope.

A constructor carrying arguments also determines its branch. Reduce the
match with its payloads before continuing to look for a Boolean test.
The reader encodes a conditional on the left of an equation, so if
reading fails, look for a test on the right first. This lets the reader
handle the left in both branches. A model for a fully read claim ends
the run. When the statement reader has already encoded a conditional
and its two arms, report even a conditional model with its qualifications
instead of splitting the same test again. Opaque readings still fall back
to unfolding before any model can be reported.

A word read bit by bit (CMP's ZF is `is_zero_bits(64, a - b)`, `head_bit` of
`tail_bits` of it 64 deep) is read once per bit but memoized by handle
(`BVSeen`), and a slice's tail stays one slice (`bv_tail_of`,
`bv_head_of`), so the predicate is linear in the bits. The blaster does not
share, though, so each bit blasts the subtractor again: the tactic estimates
the circuit (`bv_cost_p`, after normalizing) and declines a claim past
`bv_blast_budget` instead of letting the kernel's evaluator build the
clauses until it runs out of memory (issues/bv-decide-shared-subcircuits.md).
On such a refusal `counterexample.rs` still searches small values and names
an evaluated counterexample, which is how the Mode 1 negative control
(docs/native/verified-drop-in-equivalence-design.md, D3) finds its witness.

**Multiplication by a constant** (2026-12-06). `Circ::mul_words` puts a
constant factor on the multiplier's side (the normalizer sorts constants
first), and `Circ::multiplier` skips a row whose bit is the constant false,
its and gates and its adder with it (`Circ::mul_row`,
`mul_row_skip_makes`): `x * c` is an adder per set bit of `c`, each only as
wide as the bits above it, and the kernel, which builds the circuit again in
every piece of the proof, steps over the clear bits. The cost estimate
(`bv_const_rows`) counts the same. 64-bit `(b & 0xff) * 0x0101010101010101`
went from declined (about 17,500 estimated circuit bits) to deciding (about
1,300). A dense constant is still costly: `k * 0x9e3779b97f4a7c15` (38 set
bits) estimates about 4,700 and blasts to 29,000 clauses, refuted in one
step, but meeting that clause list piece by piece needs about three times a
conversion's fuel.

**Calls read opaquely first** (2026-12-06). A claim about helpers is read
up to three times (`bv_decide_tiers`): first with every call the reader does
not recognize, and that has arguments, taken whole as a word of its own (an
atom, `BVOps::opaque`); if that is falsifiable, with those calls unfolded
one level and the calls in their bodies taken whole (`BVAtoms::depth`);
only then with every call unfolded. `(swiss_hash(k) & 0x7f) < 0x80` holds
whatever `swiss_hash(k)` is, and `swiss_h2(k) < 0x80` once `swiss_h2` is
opened to `swiss_hash(k) & 0x7f`, so the hash's multiplier is never
blasted. A call opened one level is a shared word (below) defined by its
body: the call taken whole inside is written there, where the definition
abstracts it, and not in the claim, which only the conversion would see
through (it ran out of fuel comparing a window with the call). A model of
an opaque reading is no counterexample (the definitions may exclude it), so
it is never reported: the unfolded reading reports its own.

Each reading costs about the same number of host requests whatever it
decides (most of them `View`s of the claim's terms), and a split on a
`match` reads again in each case, so the tiers multiply against the split
(2026-12-07). Past the blasting budget with every call whole, the claim's
own operations are what blast large and opening calls only adds to them, so
the one-level reading is skipped (`BVSized::BVTooLarge`); the unfolded
reading, which re-reads sharing past the budget, still runs. The unfolded
reading still comes before a split, though it fails on the `match` it
splits on when the `match` chooses a word the claim computes with: an
equation on a word chosen by `if`s is read without splitting
(`table_ascii_goal`). The negative control of
`crates/cli/tests/native_lift_obj.rs` (a CMOVBE's `c_max_meets_spec`, its
ZF read bit by bit) had gone past the tactic's 10,000-request budget; it
must report the register words' model within that same budget.

**Statements named by a definition** (2026-12-06). A goal or hypothesis
whose head is a definition the reader does not know (`IsCtrlMask(m)`,
`ValidCtrlByte(b)`) is read as its body, unfolded once, or by head normal
form when it is a type (`bv_alias`); the bridge's proof of the body is a
proof of the name by conversion.

**Shared words** (2026-12-06). The reader memoizes a word by handle, but the
predicate is a tree, so a word used twice blasts twice: a `let`'s value, a
helper's argument it uses twice, and through a chain of helpers each
doubling (`mux_shl32(mux_shl16(mux_shl8(x, c0), c1), c2)`) exponentially. A
reading past the budget is read again sharing (`BVOps::share`): each helper
call becomes an atom defined by its body unfolded once (`bv_shared_call`;
the same call again, by conversion, is that atom), and a word met again
from the memo becomes an atom defined by itself, its earlier reading
replaced by it (`bv_share_all`). Each definition is a hypothesis `t = b`
proved by `refl` (`BVDef`, `bv_under_defs`, `bv_def_bridge`): its left side
the atom's window, its right side `b` abstracted over every other atom, read
through its definition. This works because every term a shared atom stands
for is written where it is abstracted: a helper's call in the claim or in
the body of the helper that calls it, a `let`'s value in the body that binds
it. (Handles are not stable across readings, so the second reading cannot
be keyed by the first's.) The words read back from the stream are held once
each (`bv_tails`, `bv_backs_from`): spelled out per bridge, they were cubic
in the atoms, past the host's read budget at twenty atoms.

Sharing brings the blast under budget, but it doesn't make the refutation
cheap. `set_ctrl_byte(w, 2, b) = set_ctrl_byte_at(w, b, 2)` reads 13,632 bits
plain. Shared, it is under budget with 18 definitions, but its LRAT pieces
(about 17k clauses) need up to 1.4× the kernel's per-piece fuel, and it
hadn't finished after more than 17 minutes. Bit count is not what limits a
shared claim; checking the proof in the kernel is
(`issues/bv-decide-literal-cost.md`).

## Open

- A word chosen by an `if` inside a word operation is decided by the
  split (below) or, as an equation's side, by the `ite` reading; a bitwise
  mux (`BVExpr` selecting by a test's bit) needs the test as a Boolean term
  atom, abstracted out of the claim and read back like a word's window
  (its value laid as a term would not meet the claim's test, whose words
  are windows by then).
- A Boolean call the reader takes whole (`is_utf8(r)` beside the claim)
  is still refused: word calls are atoms now (below), Boolean ones not yet.
- The split is per test, so `k` independent tests make `2^k` cases; an
  equation on a chosen word is read as `ite` now, the split remaining for
  the shapes that reading does not take (a chosen word inside a word
  operation).
- Comparisons of zero-extended words at the wide width: their circuits
  cost the width, and the clause list is computed in one conversion per
  piece. A normalizer rule narrowing them would let a byte table over
  64-bit parameters decide.
