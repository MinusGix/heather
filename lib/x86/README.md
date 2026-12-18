# `lib/x86`: Heather's copy of Rattle's x86-64 model

This directory is a translation into Heather of the x86-64 model of
Anthropic's [Rattle](https://github.com/anthropics/rattle)
(`x86-model/x86/lean` there), made so that Heather's native theorems can
rest on a model of the processor that was measured against processors.
`issues/rattle-x86-model-adoption.md` owns the direction and the order;
`docs/surveys/rattle-x86-model-survey.md` describes the model.

- **Upstream commit:** `3237c1496bb7566637d2bacf51c67d8c984d4e56`
  (2026-12-17). Upstream says it is not maintained, so this is a record of
  what was copied.
- **Licence:** Apache-2.0, upstream's (`LICENSE`, `NOTICE`). The rest of
  Heather is MIT OR Apache-2.0; this directory and its tests are Apache-2.0
  only.
- **The rule of the copy:** it says what the source says. Every choice a
  processor makes, every fault, every stuck state and every assumption of
  the source is carried over. A place where a file here says something
  other than its source is a numbered departure in §4, with its reason.

## 1. What is copied

The source is 414 Lean files under `X86/`, copied in the order they depend
on each other. A file here has the path of its source in lower case
(`X86/Base/Bits.lean` is `base/bits.hthr`, module `x86::base::bits`), the
same declarations in the same order, the same names, and the authors'
comments.

| File | Source | Held to the source by |
|---|---|---|
| `base/prelude.hthr` | `X86/Base/Prelude.lean` | `x86_base_tests` (`zipIdx_*`, `contains_*`); see D1 |
| `base/bits.hthr` | `X86/Base/Bits.lean` | `x86_bits_tests`: 2,003 results of the Lean |
| `base/size.hthr` | `X86/Base/Size.lean` | `x86_base_tests` (`size*`): every case |
| `base/table.hthr` | `X86/Base/Table.lean` | `x86_base_tests` (`table_*`); see D2, D4 |
| `base/address.hthr` | `X86/Base/Address.lean` | `x86_base_tests` (`overlap_*` to `wrap_*`) |
| `base/lts.hthr` | `X86/Base/Lts.lean` | nothing computes; read against the source. See D5 |

Not copied: `X86/Base/Trie.lean` (D2).

Next, in order: the state and configuration records (`State/Cet` to
`State/Apic`, `Config/*`), then `Machine/Memory`, `Machine/Request`,
`Machine/Prog`, then `Sem`.

## 2. How Lean is written in Heather

| Lean | Heather |
|---|---|
| `structure` | `record` |
| `inductive T \| a \| b` | `inductive T { A, B }`: a constructor has the source's name with a capital, because a lower-case name in a pattern would bind a variable |
| a constructor whose name an earlier type of the file has | `Type_Ctor` (`Size16Up_B16`), under a `// workaround:` marker (`issues/constructor-names-shared-within-module.md`) |
| `def`, `abbrev` | `fn`, or `def` for a constant or a name for a type. Lean's distinction (how eagerly a name unfolds) has no counterpart |
| `Prop`, `∀ x, P`, `∃ x, P`, `∧` | `Type`, `(x: A) → P`, `∃ x: A, P`, `∧` |
| a relation `σ → L → σ → Prop` | the same into `Type`; a type of relations is in `Type<1>` |
| `α × β`, `(a, b)`, `p.1`, `p.2` | `Pair<A, B>`, `Pair(a, b)`, `p.fst`, `p.snd` |
| `deriving DecidableEq` | `generate decidable_eq(T);` |
| `[DecidableEq κ]`, and `j == k` at that `κ` | `K: DecEq`, and `K.eq_bit(j, k)` |
| `a <ᵇ b`, `a ≤ᵇ b` (the source's Boolean comparisons) | `a < b`, `a <= b`, which Heather reads as their decisions where a `Bool` is expected (D1) |
| `true`, `false`, `some`, `none` | `True`, `False`, `Some`, `None` |
| `/-- … -/` | `///`. A `//` comment is the translator's |
| a function that makes a word, `Bits.ofNat n v` | a member of `Bits`, called by path: `Bits::ofNat(n, v)` |
| a function of a word, `x.bit i` or `Bits.zext 64 x` | a member of `BitVec`, called with a dot whichever way the source wrote it: `x.bit(i)`, `x.zext(64)` |
| a function of another named type, `loc.place v` (`Loc := List PAddr`) | a member of the name, called by path: `Loc::place(loc, v)` (`issues/alias-members-not-dot-callable.md`) |
| `@[simp]`, `@[expose]`, `@[noinline]`, `@[csimp]`, `Hashable` | nothing: they direct Lean's simplifier and compiler |
| a proof | proved afresh. Upstream's proofs use `propext`, `Classical.choice` and `Quot.sound`; Heather has no axioms, so a statement may need a constructive form, and that is then a departure |

## 3. Lean's core library, in Heather

The model is written against Lean's core library. Each function of it that
a copied file calls is listed here with what stands for it, and the
vectors that hold the two together (§5).

| Lean | Heather | Vectors |
|---|---|---|
| `BitVec n` | `BitVec(n)` (`Bits(n)`) | |
| `BitVec.toNat x` | `x.toNat()` | every row of `x86_bits_tests` |
| `BitVec.ofNat n v`, `v#n` | `BitVec::ofNat(v, n := n)`, written `Bits::ofNat(n, v)` | `ofNat_*` |
| `BitVec.allOnes n` | `BitVec::all_ones(n := n)` | `allOnes_*` |
| `BitVec.getLsbD x i` | `x.bit_at(i)` | `bit_*` |
| `BitVec.toInt x` | `x.toInt()` | `toInt_*` |
| `BitVec.ofInt n i` | `BitVec::ofInt(i, n := n)` | `ofInt_*` |
| `BitVec.sshiftRight x k` | `x.arithmetic_shift_right(k)` | `sshiftRight_*` |
| `BitVec.setWidth m x` | `x.resize(m)` | `zext_*` |
| `BitVec.signExtend m x` | `x.sresize(m)` | `sext_*` |
| `x + y`, `x - y`, `x * y`, `-x` | the same | `add_*`, `sub_*`, `mul_*`, `neg_*` |
| `x / y` | **`Bits::udiv(x, y)`**, not `/` (D3) | `div_*` |
| `x % y` | `x % y` | `mod_*` |
| `x &&& y`, `x \|\|\| y`, `x ^^^ y`, `~~~x` | `x & y`, `x \| y`, `x ⊕ y`, `~x` | `and_*`, `or_*`, `xor_*`, `not_*` |
| `x <<< k`, `x >>> k` | `x << k`, `x >> k` | `shl_*`, `shr_*` |
| `x ++ y` | `y.concat(x)` | `append_*` |
| `x == y`, `x != y` | the same | `beq_*`, `bne_*` |
| `Nat`: `/`, `%`, `-`, `^` | the same (`n / 0 = 0`, `n % 0 = n`, `-` stops at zero) | `nat_div_*`, `nat_mod_*`, `nat_sub_*`, `nat_pow_*`; small operands only, see §6 |
| `decide (a < b)` at `Nat`, `Int` | `a < b` | `ult_*`, `ule_*`, `slt_*`, `sle_*` |
| `List.range`, `map`, `filter`, `foldl`, `foldr`, `length` | `List::range`, `map`, `filter`, `foldl`, `foldr`, `len` | `range_*`, `foldl_*`, `foldr_*` |
| `List.any`, `List.all` | `any_bit`, `all_bit` | `overlap_*`, `holds_*` |
| `List.zipIdx` | `zipIdx` (`base/prelude.hthr`) | `zipIdx_*` |
| `List.contains` | `contains` (`base/prelude.hthr`) | `contains_*` |

## 4. Departures

Each is a place where a file here says something its source does not, or
leaves out something its source has.

- **D1. No `Compare` class.** `Prelude.lean` defines a class of orders
  whose tests return `Bool`, because Lean's `<` is a proposition. Heather
  reads a comparison as its decision, so the class, its two operators, its
  instances and the lemmas `ltb_iff` and `leb_iff` have no counterpart;
  `decide_intro` and `decide_elim` (`bool`) do the lemmas' work. The module
  holds instead the functions of Lean's core library that Heather's
  standard library lacks.
- **D2. Nothing that only makes the Lean run faster.** `Table`'s field
  `stored` and `fastConst`, `fastSet`, `fastMap`, `fastCover`, with the
  `Trie` and `Patched` types under them, are a second form of the same map
  that Lean's compiler runs in place of the first, each proved equal to
  what it replaces. `Table::set` asks for `DecEq` and not `Hashable`.
- **D3. Word division is `Bits::udiv`.** Lean's `x / y` on words is the
  quotient of the values and 0 when `y` is 0. Heather's `/` on `BitVec` is
  long division, which gives all ones there; the test vectors found this.
  The remainders agree. `Bits::udiv` is defined by the long division with
  the zero case apart, not as Lean defines it (`ofNat n (toNat x / toNat y)`),
  because Heather's `/` on `Nat` does not evaluate at machine sizes
  (`issues/nat-divmod-literal-unary.md`).
- **D4. No `Table.ext`.** That tables with the same value at every key are
  equal is function extensionality, which Heather does not assume. The copy
  has the premise as a relation, `Table::Same`. What the source proves
  equal as tables, or as machine states that hold tables, will be proved
  `Same`.
- **D5. `Lts.Steps` and `Lts.Trace` are not inductive.** The source states
  them as families over a first state, a list and a last state. A Heather
  family has one index, of a type without parameters
  (`issues/indexed-families.md`). `Steps` is a function by recursion on its
  labels. `Trace` is "the events of some `Steps`", with `Lts::events`
  (which the source has no need of) picking the events out of the labels.
  The source's five constructors are theorems (`Steps_nil`, `Steps_cons`,
  `Trace_nil`, `Trace_event`, `Trace_silent`); that the two definitions of
  `Trace` agree cannot be stated here, since one of them cannot be written.
  An inductive type cannot be declared under `Lts::`, so `Lts.Reachable`
  is `Reachable` of the module; `Lts.Run`, a structure, is `Lts::Run`.
- **D6. `Bits.toNat` and `Bits.toInt`** are the standard library's
  `BitVec::toNat` and `BitVec::toInt`, not definitions of this directory.
- **D7. `Bits::slice` is called by path**, alone among the functions of a
  word, because the standard library has a `BitVec::slice` of another shape
  (`issues/member-clash-not-settled-by-import.md`).

## 5. How the copy is held to its source

A translation by hand loses accuracy in small ways: a shift taken the other
way, the halves of a concatenation swapped. So each file whose definitions
compute is checked against the Lean itself
(`issues/x86-model-copy-evidence.md`).

`evidence/lean/*.lean` are small Lean programs. Each evaluates the upstream
definitions of some files on chosen inputs and prints a Heather module of
theorems stating the same results of the copy, each proved by evaluation in
the kernel. The printed modules are `lib/_tests/x86/x86_*_tests.hthr`; the
suite checks them, and needs no Lean to do so.

Inputs are chosen where a translation goes wrong: no bits, one bit, the
sign bit alone, all ones, shifts by the width and past it, division by
zero, positions past the end, and a fixed pseudo-random sequence so that
the operators also meet operands nobody chose.

To regenerate (Lean 4.33.1, the toolchain upstream pins), in a checkout of
upstream at the commit above:

```bash
cd x86-model/x86/lean && lake build X86
```

```bash
lake env lean --run <heather>/lib/x86/evidence/lean/BitsVectors.lean > <heather>/lib/_tests/x86/x86_bits_tests.hthr
```

```bash
lake env lean --run <heather>/lib/x86/evidence/lean/BaseVectors.lean > <heather>/lib/_tests/x86/x86_base_tests.hthr
```

Later, once instructions decode: the hardware observations of Sequent's
x86-hol replayed against the copy (`issues/x86-hol-observation-replay.md`),
and the model's tables written by script.

## 6. What the copy asks of Heather

Gaps in the language or library that the copy met, each with its issue.
Where one forced a spelling, the file has a `// workaround: [[issue]]`
marker, so that the spelling can be turned back when the gap closes.

| Gap | Issue | In the copy |
|---|---|---|
| Two types of one module cannot share a constructor name (71 of the model's 356 inductives do) | `constructor-names-shared-within-module` | `Type_Ctor` |
| A member of a name for a type cannot be called with a dot (the model has 33 such names) | `alias-members-not-dot-callable` | `Loc::place(loc, v)` |
| A member declared in two modules cannot be chosen in an import | `member-clash-not-settled-by-import` | `Bits::slice(x, lo, len)` |
| `/` and `%` on `Nat` take a step per unit of the dividend | `nat-divmod-literal-unary` | `Bits::udiv` by long division; vectors for `Nat` division use small operands |
| A family has one index, of a type without parameters | `indexed-families` | D5 |
| Grouped fields in an indexed family's constructor are refused once the family is used | `indexed-constructor-grouped-fields` | fields written apart in `Reachable` |
| An inductive type cannot be declared under an owner's name (a record can) | `inductive-not-declarable-under-owner-path` | `Reachable` for `Lts.Reachable` |
| `j == k` at a type variable with `DecEq` has no decision | `equality-test-at-deceq-type-variable` | `K.eq_bit(j, k)` |
| A type's type arguments are not found through a type former | `type-arguments-not-inferred-through-type-former` | `Reachable<L, S>(sys, s, t)` |
| No function extensionality | `interval-paths-for-funext` | D4 |
| `a < b` decided or not by the state of the cache | `instance-demand-misses-unfolded-carrier` | fixed |
