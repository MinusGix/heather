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

The source is 414 Lean files under `X86/`; 351 hold definitions and the
rest proofs about them. They are copied in the order they depend on each
other. A file here has the path of its source in lower case with `_`
between words (`X86/Base/Bits.lean` is `base/bits.hthr`, module
`x86::base::bits`; `X86/State/GuestSpace.lean` is
`state/guest_space.hthr`), the same declarations in the same order, the
same names, and the authors' comments. A module imports what its source
imports, and passes on (`export import`) what its source passes on.

`base/` was written by hand. Everything after it is printed by
`scripts/lean-import` from what Lean itself understood of each file, by
fixed rules (`scripts/lean-import/README.md`), and no file of it is edited
by hand: a correction is a change to a rule, and the file is printed again.

| Files | Source | Held to the source by |
|---|---|---|
| `base/prelude.hthr` | `X86/Base/Prelude.lean` | `x86_base_tests` (`zipIdx_*`, `contains_*`, and the rows of §3); see D1 |
| `base/bits.hthr` | `X86/Base/Bits.lean` | `x86_bits_tests`: 2,003 results of the Lean |
| `base/size.hthr` | `X86/Base/Size.lean` | `x86_base_tests` (`size*`): every case |
| `base/table.hthr` | `X86/Base/Table.lean` | `x86_base_tests` (`table_*`); see D2, D4 |
| `base/address.hthr` | `X86/Base/Address.lean` | `x86_base_tests` (`overlap_*` to `wrap_*`) |
| `base/lts.hthr` | `X86/Base/Lts.lean` | nothing computes; read against the source. See D5 |
| `config/`: `feature`, `chip_result`, `choice`, `profile`, `vmx`, `config`, `quirk` | `X86/Config/*.lean` | printed by rule; 3,252 results the Lean computed (§5) |
| `state/`: `cet`, `debug`, `fred`, `control`, `guest_space`, `paging`, `mxcsr`, `x87`, `tiles`, `uintr`, `segment`, `svm_exit`, `svm_state`, `vmx_exit`, `vmx_state`, `virt`, `regs`, `translation`, `interrupt`, `apic` | `X86/State/*.lean` | printed by rule; 3,391 results the Lean computed, for the registers, exceptions, segments and tiles (§5) |
| `machine/guest/guest_notice.hthr`, `machine/memory.hthr`, `machine/request.hthr`, `machine/prog.hthr` | the same under `X86/Machine/` | printed by rule; see D8, D9 |
| `sem/interleave.hthr`, `sem/sem.hthr` | `X86/Sem/Interleave.lean`, `X86/Sem/Sem.lean` | printed by rule |

That is 39 of the 351: the words and tables, the configuration of a
processor, its registers and other state, the memory system, the requests
an instruction makes of the rest of the machine, the tree of requests an
instruction's meaning is (`Prog`), and the monad instructions are written
in (`Sem`). These 33 printed files have no theorems in their source; all
of their declarations are printed, none left as a comment.

Not copied: `X86/Base/Trie.lean` (D2).

Next, in order: `Syntax/` (operands and instructions), the rest of `Sem/`
(memory and register access, flags, faults), then `Arith/`, `Insn/` and
`Exec/`.

## 2. How Lean is written in Heather

| Lean | Heather |
|---|---|
| `structure` | `record` |
| `inductive T \| a \| b` | `inductive T { A, B }`: a constructor has the source's name with a capital, because a lower-case name in a pattern would bind a variable |
| a constructor that would be spelled as a type of the model or of the standard library (`Req.choice` beside `Choice`), or as an earlier constructor of its file | every constructor of that type is `Type_Ctor` (`Req_Choice`, `Size16Up_B16`), under a `// workaround:` marker (`issues/type-and-constructor-of-one-name.md`, `issues/constructor-names-shared-within-module.md`) |
| a constructor name that two types in scope share | `Type::Ctor` where it is used |
| a type under another, `Sem.Env`, `Memory.Internal` | `Owner_Name` (`Sem_Env`) for an inductive, and for a record whose owner is declared after it; `Owner::Name` otherwise |
| a name ending in `?` (`linear?`) | `linear_opt` |
| `def`, `abbrev` | `fn`, or `def` for a constant or a name for a type. Lean's distinction (how eagerly a name unfolds) has no counterpart |
| `Prop`, `∀ x, P`, `∃ x, P`, `∧` | `Type`, `(x: A) → P`, `∃ x: A, P`, `∧` |
| a relation `σ → L → σ → Prop` | the same into `Type`; a type of relations is in `Type<1>` |
| `α × β`, `(a, b)`, `p.1`, `p.2` | `Pair<A, B>`, `Pair(a, b)`, `p.fst`, `p.snd` |
| `deriving DecidableEq` | `generate decidable_eq(T);` |
| `[DecidableEq κ]` on a function, and `j == k` at that `κ` | `K: DecEq`, and `K.eq_bit(j, k)` |
| `[DecidableEq π]` on a type | the type's first value parameter, `deq: DecEq<P>`, and `DecEq::of()` where the type is used (D9) |
| an inductive relation with indices | the indices as parameters, and in each constructor an equation for each (D8) |
| `match a, b with`; a row that names the whole value; `p \| q` | a match on `Pair(a, b)`; `_` with a `let` in the arm; a row for each alternative |
| a pattern inside a constructor's, in a recursive function | a match of its own in that constructor's arm, rows in the source's order |
| `f (x := a) b` | `f(b, a)`: each argument in its parameter's place |
| `Unit`, `()`, `Sum α β`, `.inl`, `.inr` | `True`, `trivial`, `Or<A, B>`, `Inl`, `Inr` |
| `do`, `let x ← e`, `(← e)`, `pure e`, `return e` | a block, `let x <- e;`, `(<- e)`, `Pointed::ret(e)` |
| a `do` block that is an argument, `attempt (do …)` | a block of its own, whose `Pointed::ret` names what it is a computation in: `Pointed::ret(e, M := Sem)` |
| `(← e)` under a comparison, or in one branch of an `if` that is a term | bound by name ahead of the statement, with those that run before it |
| `instance : Monad M` | `instance Bind<M>` and `instance Pointed<M>` |
| `a <ᵇ b`, `a ≤ᵇ b` (the source's Boolean comparisons) | `a < b`, `a <= b`, which Heather reads as their decisions where a `Bool` is expected (D1) |
| `true`, `false`, `some`, `none` | `True`, `False`, `Some`, `None` |
| `/-- … -/` | `///`. A `//` comment is the translator's |
| a function that makes a word, `Bits.ofNat n v` | a member of `Bits`, called by path: `Bits::ofNat(n, v)` |
| a function of a word, `x.bit i` or `Bits.zext 64 x` | a member of `BitVec`, called with a dot whichever way the source wrote it: `x.bit(i)`, `x.zext(64)` |
| a function of another named type, `loc.place v` (`Loc := List PAddr`) | a member of the name, called by path: `Loc::place(loc, v)` (`issues/alias-members-not-dot-callable.md`) |
| `@[simp]`, `@[expose]`, `@[inline]`, `@[noinline]`, `@[csimp]`, `Hashable` (derived or given) | nothing: they direct Lean's simplifier and compiler |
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
| `List.flatMap`, `flatten`, `isEmpty`, `takeWhile`, `idxOf`, `lookup`, `filterMap`, `findSome?`, `eraseIdx` | the same names (`findSome`), in `base/prelude.hthr` | `flatMap_*`, `flatten_*`, `isEmpty_*`, `takeWhile_*`, `idxOf_*`, `lookup_*`, `filterMap_*`, `findSome_*`, `eraseIdx_*` |
| `List.reverse`, `take`, `drop`, `range'`, `find?`, `head?`, `headD`, `xs[i]?`, `getD`, `zip` | `rev`, `take`, `drop`, `List::range_from`, `find`, `head`, `head_or`, `nth`, `getD`, `zip` | `reverse_*`, `take_*`, `drop_*`, `range_*`, `find_*`, `head_*`, `headD_*`, `nth_*`, `getD_*`, `zip_*` |
| `Option.any`, `all`, `filter`, `or`, `toList` | the same names, in `base/prelude.hthr` | `option_*` |
| `Bool.toNat` | `toNat` (`base/prelude.hthr`) | `bool_*` |
| `Nat.log2` | `log2` (`base/prelude.hthr`), by doubling: division would not evaluate at machine sizes | `log2_*`, up to `2^200 + 5` |
| `min a b`, `max a b` at `Nat` | `a.min(b)`, `a.max(b)` | `nat_*` |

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
  what it replaces. `Table::set` asks for `DecEq` and not `Hashable`, and
  the `Hashable` instances the source derives or gives for its keys
  (`Agent`, the register names) are left out with it.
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
- **D8. A relation with several indices has them as parameters.** The
  source states the steps of the memory system as inductive families
  (`Memory.Internal p m i : Memory π → Prop`, `Memory.Serve p m i : (e :
  MemEvent) → e.Ans → Memory π → Prop`). A Heather family has one index
  (`issues/indexed-families.md`), so each is an inductive type whose
  indices are parameters, and each constructor has, after the source's
  premises, one equation for each index saying what the source's
  constructor puts there (`memory_is: memory = …`). An index whose type
  depends on the one before it (`e.Ans`) shares an equation of pairs with
  it. The two say the same: a proof of the source's constructor at given
  indices is a value of the copy's with `refl` for the equations, and back.
  A constructor's implicit arguments are fields of the copy's. This cannot
  be done for a relation that refers to itself at other indices; D5 is such
  a one.
- **D9. Decidable equality on a type's parameter is a value.** The source
  has `[DecidableEq π]` in scope for the memory system, and Lean gives it
  to the declarations that compare names: of the types, `Memory.Internal`
  and `Memory.Serve`. A type parameter of a Heather inductive or record
  cannot carry a class (`issues/inductive-type-parameter-bounds.md`), so
  the equality test is the type's first value parameter and a use passes
  the one in scope (`DecEq::of()`).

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

What is held so far:

| Test module | Generator | Results | Of |
|---|---|---|---|
| `x86_bits_tests` | `BitsVectors.lean` | 2,003 | `base/bits` |
| `x86_base_tests` | `BaseVectors.lean` | 658 | `base/{size,table,address,prelude}` |
| `x86_config_tests` | `ConfigStateVectors.lean config` | 3,252 | `config/` |
| `x86_state_tests` | `ConfigStateVectors.lean state` | 3,391 | `state/` |

For `config/` every feature is held to its CPUID leaf, register and bit
(243), every quirk to its vendor and its choice (2 × 93), and each of the
four assumptions about a profile is asked at every one of the 555 choices.
For `state/` each register that has a bit layout is read from a word and
written back, at a word of no bits, of all, of each bit alone and of a few
nobody chose (`Flags`, `SystemFlags`, `Cr0`, `Cr3`, `Cr4`, `Efer`, `Xcr0`,
`Dr6`, `Dr7`, `DebugCtl`, `Mxcsr`, `X87Control`, the x87 status and tag
words, `Selector`, `Star`, `CetControl`, `FredConfig`, `LvtEntry`), so every
bit position meets a word in which it alone is set; the functions on
exceptions, interrupts, segments, accesses, tiles and the APIC's
destinations are asked at values of each constructor.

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

The generators for the printed files do not restate the copy's names. They
print the Lean name of each constructor and definition, and
`scripts/lean-import/vectors.sh` writes the importer's spelling in its
place (`scripts/lean-import/README.md`):

```bash
scripts/lean-import/vectors.sh <upstream>/x86-model/x86/lean lib/x86/evidence/lean/ConfigStateVectors.lean lib/_tests/x86/x86_config_tests.hthr config
```

```bash
scripts/lean-import/vectors.sh <upstream>/x86-model/x86/lean lib/x86/evidence/lean/ConfigStateVectors.lean lib/_tests/x86/x86_state_tests.hthr state
```

The files printed by `scripts/lean-import` are held to their source in
another way as well: the printer reads the names, types and implicit
arguments from Lean's own elaboration and applies one rule to each form, so
a file is wrong only where a rule is, and a wrong rule is wrong everywhere
it applies, where the kernel or a vector meets it. Each batch is checked by
the kernel with and without the cache.

The kernel's check is not a comparison of results, and the first comparison
showed why. All of `config/` held at once. In `state/`, 22 of the 3,391
results did not: `Exception::escalate`, whose text was the source's arm for
arm, gave a different answer at 22 of its 88 inputs. The fault was in
Heather: a `match` with overlapping arms ran another arm's body
(`issues/shared-arm-body-shadowed-by-inner-level.md`, fixed). No rule of
the printer and no reading of the file would have found it.

Not yet compared: `machine/` and `sem/` (the memory system is a relation;
`Prog` and `Sem` are to be run on small programs against scripted answers),
and in `state/` the records that hold tables or guest state (`Regs`,
`Virt`, `Apic`, the VMX and SVM state), whose functions need a whole
register file to be built on both sides.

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
| A constructor spelled like a type takes the type away from modules downstream (the model names a constructor after what it carries: `Req.choice (d : Choice)`) | `type-and-constructor-of-one-name` | `Type_Ctor`, for 26 of the 80 types with constructors printed so far; 36 with the row above and three that would hide a standard constructor |
| A name declared in two modules is resolved differently with and without the cache | `same-name-resolved-differently-under-cache` | `Type::Ctor` at a shared name; every batch checked both ways |
| A member of a name for a type cannot be called with a dot (the model has 33 such names) | `alias-members-not-dot-callable` | `Loc::place(loc, v)` |
| A member declared in two modules cannot be chosen in an import | `member-clash-not-settled-by-import` | `Bits::slice(x, lo, len)` |
| `/` and `%` on `Nat` take a step per unit of the dividend | `nat-divmod-literal-unary` | `Bits::udiv` by long division; vectors for `Nat` division use small operands |
| A family has one index, of a type without parameters | `indexed-families` | D5 |
| Grouped fields in an indexed family's constructor are refused once the family is used | `indexed-constructor-grouped-fields` | fields written apart in `Reachable` |
| An inductive type cannot be declared under an owner's name (a record can) | `inductive-not-declarable-under-owner-path` | `Reachable` for `Lts.Reachable` |
| `j == k` at a type variable with `DecEq` has no decision | `equality-test-at-deceq-type-variable` | `K.eq_bit(j, k)` |
| A type's type arguments are not found through a type former | `type-arguments-not-inferred-through-type-former` | `Reachable<L, S>(sys, s, t)` |
| No function extensionality | `interval-paths-for-funext` | D4 |
| A type parameter of an inductive or record cannot carry a class | `inductive-type-parameter-bounds` | D9 |
| A record under an owner's path cannot come before the owner that is built from it | `type-under-owner-declared-later` | `Sem_Env` |
| A `match` takes one value; a pair in its place hides the recursion; no whole-value name, numeric literal or or-pattern in an arm | `match-on-several-values` | a match on `Pair`; `_` and a `let` |
| A deep pattern is refused in a recursive function's match | `deep-pattern-refused-in-recursive-match` | a match inside the arm |
| `(<- e)` under a comparison is refused | `nested-bind-refused-under-comparison` | bound by name first |
| A comparison under a generic parameter is read as a proposition | `comparison-of-comparisons-not-read-as-bool` | `(a != b: Bool)` |
| `Pointed::ret` in a block argument cannot find what it is a computation in | `carrier-not-read-from-open-expected-type` | `Pointed::ret(e, M := Sem)` |
| `generate decidable_eq` needs the user's module to import `bool` | `generated-decidable-eq-needs-bool-imported` | the import |
| A `match` with overlapping arms ran another arm's body, silently | `shared-arm-body-shadowed-by-inner-level` | fixed; found by the vectors (§5) |
| A comparison inside a call's arguments was refused on the right of `=` | `comparison-refused-in-arguments-after-equals` | fixed |
| An instance made by `generate` was not found on first use under the cache | `instance-demand-misses-generated-instance` | fixed |
| `a < b` decided or not by the state of the cache | `instance-demand-misses-unfolded-carrier` | fixed |
