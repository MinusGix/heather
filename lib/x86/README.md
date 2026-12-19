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
  only. Each printed file begins with its source's own copyright and
  licence lines: Anthropic's, or for the opcode maps, which upstream
  adapted from Intel XED's data, Intel's (`NOTICE`).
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
`state/guest_space.hthr`; an opcode map's bytes stay whole, so
`X86/Decode/Map/Map0F38.lean` is `decode/map/map_0f38.hthr`), the same
declarations in the same order, the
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
| `config/`: `feature`, `chip_result`, `choice`, `profile`, `vmx`, `config`, `quirk` | `X86/Config/*.lean` | printed by rule; 3,252 results the Lean computed, and sampled results (§5) |
| `state/`: `cet`, `debug`, `fred`, `control`, `guest_space`, `paging`, `mxcsr`, `x87`, `tiles`, `uintr`, `segment`, `svm_exit`, `svm_state`, `vmx_exit`, `vmx_state`, `virt`, `regs`, `translation`, `interrupt`, `apic` | `X86/State/*.lean` | printed by rule; 3,391 results the Lean computed, for the registers, exceptions, segments and tiles (§5) |
| `state/`: `mode`, `descriptor`, `vmcb`, `vmcs` | `X86/State/*.lean` | printed by rule; sampled results (§5) |
| `machine/guest/guest_notice.hthr`, `machine/memory.hthr`, `machine/request.hthr`, `machine/prog.hthr` | the same under `X86/Machine/` | printed by rule; see D8, D9; sampled results (§5) |
| `machine/`: `page_entry`, `apic_rules`, `guest/arrival`, `guest/tlb_flush` | the same under `X86/Machine/` | printed by rule; sampled results (§5) |
| `sem/interleave.hthr`, `sem/sem.hthr` | `X86/Sem/Interleave.lean`, `X86/Sem/Sem.lean` | printed by rule; sampled results (§5) |
| `sem/order.hthr`, `sem/physical.hthr` | `X86/Sem/Order.lean`, `X86/Sem/Physical.lean` | printed by rule; sampled results (§5) |
| `syntax/operand`, `arith/lanes`, `arith/ieee`, `chip/chip`, `chip/covered`, `decode/parser`, `delivery/event_kind`, `msr/xsave_offsets`, `theory/ex86` | the same under `X86/` | printed by rule; sampled results (§5) |
| `sem/`: `fault`, `bus_lock`, `segmentation`, `access`, `control_flow`, `registers`, `stack`, `breakpoint`, `segment_load`, `progress`; `machine/walk`, `delivery/tss`, `syntax/general`, `syntax/simd`, `arith/scalar`, `arith/crypto/`: `words`, `polynomial`, `aes`, `galois` | the same under `X86/` | printed by rule; sampled results (§5), 192 held |
| `insn/read_write`, `insn/general/`: `arithmetic`, `bit_ops`, `branch`, `cache_instr`, `decimal`, `exchange`, `flag_change`, `move`, `port_instr`, `segment_instr`, `shift`, `stack_instr`, `string_instr` | `X86/Insn/ReadWrite.lean`, `X86/Insn/General/*.lean` | printed by rule; sampled results (§5): their meanings are computations in `Sem`, which the sampler does not take |
| `syntax/`: `system`, `x87_instr`, `instr`; `decode/`: `head`, `decode_m`, `line`, `field`, `general_field`, `system_field`, `simd_field`, `unmodelled`, `decoder`, `encodable`, `extent`; `decode/map/`: `one_byte`, `x87_escape`, `map_0f`, `map_0f38`, `map_0f3a`, `map4`, `map5`, `map6`, `map7` | the same under `X86/` | printed by rule; sampled results of their small functions (§5), 3 held. No string of bytes is decoded on both sides yet |

That is 114 of the 351. The first 39: the words and tables, the
configuration of a processor, its registers and other state, the memory
system, the requests an instruction makes of the rest of the machine, the
tree of requests an instruction's meaning is (`Prog`), and the monad
instructions are written in (`Sem`). The next 19: the syntax of operands,
the processor's mode and its descriptors, the layouts of the VMCB and the
VMCS, the order of one instruction's accesses and the way from a linear
address to memory requests (`Sem/Physical`), lanes and binary floating
point (`Arith/Ieee`: the exact rational result, rounded once), the chips
the model covers, the byte-at-a-time parser instructions are decoded with,
the kinds of event, page-table entries, the interrupt controller's rules,
the events that arrive between instructions, a hypervisor's flushes, the
XSAVE layout, and the reference memory model, x86-TSO as Ex86 states it
(`Theory/Ex86`). The next 33 are the general-purpose instructions and
what they are written with: the faults, bus locks, segmentation, memory
accesses, control transfers, registers, stack, breakpoints and segment loads
of `Sem`, the page walk, the task-state segment, the syntax of the general
and SIMD instructions, scalar arithmetic, the words, polynomials, AES and
Galois fields of the crypto instructions, the reading and writing of
operands (`Insn/ReadWrite`), and thirteen files of instructions under
`Insn/General`: arithmetic, decimal adjustment, bit operations, moves,
exchanges, the stack, strings, ports, segment registers, shifts, branches,
flags and caches. The next 23 are the decoder: the syntax of the system
and x87 instructions and of an instruction whole (`Syntax/Instr`), the
prefixes and opcode byte (`Decode/Head`), the monad that reads what
follows the opcode (`Decode/DecodeM`), the lines of an opcode map and the
readers of their operands (`Decode/Line`, `Decode/Field` and the general,
system and SIMD fields), the nine maps themselves (`Decode/Map/`: the
one-byte map, the x87 escapes, `0F`, `0F38`, `0F3A` and the maps of APX
and AVX10, 4 to 7), the opcodes of extensions the model leaves out
(`Decode/Unmodelled`), the decoder (`Decode/Decoder`), the decoder as a
function of bytes (`Decode/Encodable`), and how many bytes a processor
fetches before it finds bytes invalid (`Decode/Extent`). None of these
108 printed files has a theorem in its source; all of their declarations
are printed, none left as a comment.

Not copied: `X86/Base/Trie.lean` (D2). Held back: `X86/Virt/Vmx/Refused.lean`,
whose `readsFirst` recurses through a request's continuation after a
`match` on the request, which Heather refuses
(`issues/recursion-through-refined-function-field.md`); it prints, and is
copied when that is fixed. Only `X86/Virt/Vmx/GuestInsn.lean` imports it.

Next, in order: `Fetch`, which reads an instruction's bytes through the
memory system and needs nothing more; then what `Cycle` needs, which
fetches, decodes and runs one instruction: 100 files besides itself, most of
the rest of `Insn/` (49), `Msr/` (21), `Arith/` (12) and `Delivery/` (8);
then the run loop, the 26 files `Exec/Run` needs (the machine, its MMU,
TLBs, timers and routing of a guest's accesses), of which `Cycle` shares
6. `Base/Trie` is left out of each count.

## 2. How Lean is written in Heather

| Lean | Heather |
|---|---|
| `structure` | `record` |
| `structure B extends A`, and a method of `A` called on a `B` (`t.present`) | `record B extends A`, whose fields are `A`'s and then its own, and the method called on the part read back: `t.SystemSegment().present()` |
| `{ s with toA := a }`, `{ toA := a, … }`: the part a structure extends, written whole | `A`'s fields, each read from `a` (`issues/record-parent-part-not-written-whole.md`) |
| `{ s with debug.dr6 := a, debug.dr7 := b }` | one update of the field, `s with { debug = s.debug with { dr6 = a, dr7 = b } }` |
| `inductive T \| a \| b` | `inductive T { A, B }`: a constructor has the source's name with a capital, because a lower-case name in a pattern would bind a variable |
| a constructor that would be spelled as a type of the model or of the standard library (`Req.choice` beside `Choice`), or as an earlier constructor of its file | every constructor of that type is `Type_Ctor` (`Req_Choice`, `Size16Up_B16`), under a `// workaround:` marker (`issues/type-and-constructor-of-one-name.md`, `issues/constructor-names-shared-within-module.md`) |
| a constructor name that two types in scope share | `Type::Ctor` where it is used |
| a name in `X86.Insn`, the namespace of instruction syntax and meaning (`Insn.Reg`, `Insn.Address`) | the name without it (`Reg`, `Address`), as the source writes it in the 196 files that open the namespace or are in it. No name of `X86.Insn` is also a name of `X86`; `model_types.py` refuses the tables if one becomes so |
| a type under another, `Sem.Env`, `Memory.Internal` | `Owner_Name` (`Sem_Env`) for an inductive, and for a record whose owner is declared after it; `Owner::Name` otherwise |
| a type under another that has functions of its own, `Sem.Breakpoint` | `Owner_Name` (`Sem_Breakpoint`): a type under an owner can have no members (`issues/nested-type-has-no-members.md`) |
| a definition under a namespace that is not a type, `Vmcb.Save.start` (`Vmcb` a type, `Vmcb.Save` not), `VectorOf.debug` | the longest part of the name that is a type is the owner, and the rest one name joined by `_`: `Vmcb::Save_start`, `VectorOf_debug` (`issues/path-owner-must-be-a-type.md`) |
| a name ending in `?` (`linear?`) | `linear_opt` |
| `def`, `abbrev` | `fn`, or `def` for a constant or a name for a type. Lean's distinction (how eagerly a name unfolds) has no counterpart |
| `Prop`, `∀ x, P`, `∃ x y, P`, `∧` | `Type`, `(x: A) → P`, `∃ x: A, ∃ y: B, P`, `∧`, with the types Lean found |
| a relation `σ → L → σ → Prop` | the same into `Type`; a type of relations is in `Type<1>` |
| `α × β`, `(a, b)`, `p.1`, `p.2` | `Pair<A, B>`, `Pair(a, b)`, `p.fst`, `p.snd` |
| `deriving DecidableEq` | `generate decidable_eq(T);` |
| `[DecidableEq κ]` on a function, and `j == k` at that `κ` | `K: DecEq`, and `K.eq_bit(j, k)` |
| `[DecidableEq π]` on a type | the type's first value parameter, `deq: DecEq<P>`, and `DecEq::of()` where the type is used (D9) |
| an inductive relation with indices | the indices as parameters, and in each constructor an equation for each (D8) |
| a type of data with one index, `inductive Reg : Size → Type \| low {sz} (r : Gpr) : Reg sz \| high (r : HighByte) : Reg .b8` | a family: `inductive Reg: (size: Size) → Type { Low(sz: Size, r: Gpr): Reg(sz), High(r: HighByte): Reg(B8) }` |
| a constructor's implicit argument (`{sz : Size}` above) | a field like the others: where the source leaves it out, the value Lean found is written (`Low(B32, Rax)`), and in a pattern `_` (`issues/implicit-constructor-fields.md`) |
| `_` in a term, for a value Lean works out | the value Lean found (`old.zext(8 * loc.len())`) (`issues/term-hole-argument.md`) |
| `let x := [a, b]` | `let x: List<T> = [a, b];`, the type from Lean: a list literal is read only against a type it is expected at |
| `xs[i]?` on a list | `xs.nth(i)` |
| `match a, b with`; a row that names the whole value; `p \| q` | a match on `Pair(a, b)`; `_` with a `let` in the arm; a row for each alternative |
| `match q, v with` where the type of `v` names `q` (`v : q.Ans`) | a match on `q`, and in each of its arms a match on `v`, whose type is known there; a row that takes any `q` is in each arm after the rows before it |
| a `match` on a value of a family whose index another argument's type names (`writeReg (r : Reg sz) (v : Bits sz.bits)`) | the other arguments taken by each arm, as in Lean's equation compiler: `let go: Bits(sz.bits()) → Sem(True) = match r { Low(sz, g) => λ v => …, … }; go(v)`. Matching does not yet refine those arguments' types (`issues/indexed-match-leaves-index-typed-locals.md`) |
| a pattern inside a constructor's, in a recursive function | a match of its own in that constructor's arm, rows in the source's order: one `match` a column at a time, constructors in the order the rows name them |
| `x :: xs`, `[]`, `⟨a, b⟩` in a pattern | `Cons(x, xs)`, `Nil`, the structure's constructor (`Pair(a, b)`), the type from Lean |
| a pattern variable that rebinds a parameter's name, in a recursive function (`\| .succ left => … upTo left`) | the name with a number, `Succ(left2)`: a recursion is read differently when an arm rebinds a parameter's name (`issues/recursion-rebound-parameter-name.md`) |
| `\| t => e` in a recursive function, where `e` reads `t` | an arm for each constructor the rows before it left, in which `t` is that constructor of the arm's fields: Heather's recursive `match` does not let an arm read the value matched (`issues/fn-recursion-means-the-function.md`) |
| `let (a, b) := e`, `let (a, b) ← e` | the same: `let (a, b) = e;`, `let (a, b) <- e;` |
| `let (a, b, c) ← e`, `let ((a, b), c) ← e` | the rest, or the inner tuple, named and taken apart by a `let` of its own: `let (a, v) <- e; let (b, c) = v;` (`issues/nested-let-pattern.md`) |
| `let x ← if c then a else b` | `let x <- if c { a } else { b };` |
| `let x ← if c then pure a else pure b`, and an `if` passed as an argument, when every branch is `pure` or a list literal | the type Lean found written, `let x: T <- if …` and `(if …: T)`: such an `if` names no computation of its own for Heather to read the carrier from |
| `let f := fun k => e` | `let f: A → B = λ k => e;`, the type from Lean: a function without one has its body read with nothing expected of it |
| `fun (x : A) => e` | `λ (x: A) => e` |
| `fun x => e` where the callee leaves `x`'s type to its result (`modifyMem lock dst (fun a => a + b)` with `f : Bits n → Bits n`) | `λ (a: Bits(size.bits())) => a + b`, the type Lean found: the argument is checked before anything fixes `n` |
| `f <\| x`, `x \|> f` | `f(x)` |
| a local `j` that is applied, `j b` | `jx`, in that declaration: `j(…)` is the J eliminator (`docs/language/let-and-blocks-design.md` §5.3, `issues/special-forms-as-declarations.md`) |
| a name Lean made hygienic (`a✝`, for a pattern the source did not name) | the name it stands for; `_` in a pattern that never reads it; in a `_` arm whose one such name is the whole value, the name of the value matched |
| a local named `split`, `match`, `fun`, `if` or `Type` | `splits`, `matched`, `func`, `iff`, `ty`: Heather's grammar keeps those words, and no binder may take them (`docs/language/let-and-blocks-design.md` §5.2) |
| `f (x := a) b` | `f(b, a)`: each argument in its parameter's place |
| a call whose type parameters only the expected type fixes, where the result is written with an alias (`ex86Memory p : MemorySystem π …`) | the type arguments Lean found, written: `ex86Memory<P>(p)` (`issues/type-function-result-hides-type-argument.md`) |
| a call bound by `←` whose implicit arguments only a later use fixes (`.reg (← rmReg)`, `(← form invalid)`) | the arguments Lean found, written, a value by name and a type in angle brackets: `RegMem_Reg(<- Decode_Field_rmReg(sz := sz))`, `Decode_Field_form<False>(invalid)` (`issues/bound-call-type-argument-fixed-by-later-use.md`) |
| such an argument that names another `(← e)` of the statement (`.reg (← opSizeOrByte)` with `rmReg` beside it) | that action bound by name first, `let v <- opSizeOrByte; … rmReg(sz := v)` |
| `f a b` where `f`'s result is a function under an alias (`sse needs .np`, with `sse : List Feature → Encodings` and `Encodings := MandatoryPrefix → List Variant`) | one call, `Decode_sse(needs, Np)` |
| `Lts.Steps`, `Lts.Trace` | the functions `Lts::Steps`, `Lts::Trace` of `base/lts.hthr`, whose type parameters are in another order (D5) |
| `Unit`, `()`, `Empty`, `Sum α β`, `.inl`, `.inr` | `True`, `trivial`, `False` (with `import logic;`: without it `False` is `Bool`'s constructor), `Or<A, B>`, `Inl`, `Inr` |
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
| `min a b`, `max a b` at `Nat`; `max` as a function | `a.min(b)`, `a.max(b)`; `Nat::max` | `nat_*` |
| `List.set xs i a` | `xs.set(i, a)` (`base/prelude.hthr`) | `set_*` |
| `Sum.getRight? s` | `s.getRight_opt()` (`base/prelude.hthr`) | `getRight_*` |
| `Nat.sqrt n` | `n.sqrt()` (`base/prelude.hthr`), by squaring from the highest bit down: Lean's Newton steps divide | `sqrt_*` |
| `Int.ofNat n`, `-i`, `Int.natAbs i` | `OfNat(n)`, `i.neg()`, `i.natAbs()` (`int`) | |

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
| `x86_sampled_state_tests` | `ModuleVectors.lean` | 2,735, and 80 held | `config/`, `chip/`, `state/` |
| `x86_sampled_machine_tests` | `ModuleVectors.lean` | 745, and 6 held | `machine/`, `sem/`, `delivery/`, `msr/`, `theory/` |
| `x86_sampled_insn_tests` | `ModuleVectors.lean` | 901, and 80 held | `syntax/`, `arith/`, `decode/` |
| `x86_sampled_general_tests` | `ModuleVectors.lean` | 1,876, and 192 held | the third batch: `sem/`, `machine/walk`, `delivery/tss`, `syntax/`, `arith/`, `insn/` |
| `x86_sampled_decode_tests` | `ModuleVectors.lean` | 162, and 3 held | the decoder: `syntax/`, `decode/` |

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

`ModuleVectors.lean` is not written for one file: given modules of the
model, it asks every definition in them at sampled arguments and prints
the value Lean reduces each call to. It samples numbers, Booleans,
integers, words (no bits, one, all, the sign bit, every other, two chosen
by no one; widths 8 to 64 where the width is an argument), the model's
enumerations and named values, and its other types built from samples of
their fields, two levels down. A definition is left out, and counted, when
an argument is a type, a function or a record that holds one (`Regs`,
`CpuModel`, `Sem.Env`), or when its value is not data: 332 of the
definitions of the first two batches, listed by the generator with the
reason (the third batch's list goes to the terminal and was not kept; the
next run of the generator counts it). Words wider
than 256 bits are sampled only at values of 64 bits, so the high fields
of a VMCB are not compared: a field read from a 16384-bit literal of full
size takes the kernel minutes
(`issues/bitvector-literal-entry-cost.md`).

A result Heather's kernel cannot decide yet is not dropped. It stays in
the test module as a comment that names the issue in the way
(`// blocked by [[nat-divmod-literal-unary]]: theorem …`), listed in
`evidence/blocked/<test module>.tsv`, and becomes a theorem again when the
issue is closed and the row is taken off the list. Of the 166 held now,
100 wait on division of naturals (the floating point of `arith/ieee`
divides throughout; the VMCS field codes, lane positions and alignment
take remainders) and 66 on shifts by hundreds of places in a 16384-bit
word or 16 thousand in a 16-bit one (`issues/bitvec-rotates-and-wide-ops.md`).
Heather's untrusted evaluator (`heather eval`) was asked each of them as
well, which proves nothing but would show a difference: 73 agree with the
Lean, none differs, and on the other 93 (the floating point, and VMCB
words written at high offsets) it runs out of fuel too.

The third batch holds 192 more (`x86_sampled_general_tests`). 12 wait on
division: an access crossing a cache line, a port's alignment, and the
64-bit rotates, shifts and bit tests at a count of 4095, which reduce the
count modulo the width. 180 wait on wide bit-vector work: the AES S-box,
rounds and key schedule, the GF(2⁸) inverse and the affine maps over it,
carry-less multiplication and reduction, CRC32C, and page frames retyped
at the PAT's last lane. On the GF(2⁸) inverse the kernel gives up from the
sixth of its seven rounds, after about an eighth of its step budget
(`issues/bitvec-rotates-and-wide-ops.md`). The evaluator agrees with the
Lean on 181 of the 192 and differs on none. On four inverses it runs out
of memory. The seven retyped frames have no Boolean equality to ask, and
it runs out of fuel computing them. The kernel's own refusal of each of
these used to call the claim "likely false"; it now says that it ran out
of fuel (`issues/fuel-note-calls-true-claim-likely-false.md`).

The decoder's batch is the least held by its vectors so far. The sampler
asks only what takes data: the fields of a ModRM byte, REX and the
mandatory prefixes, the inverted fields of the VEX and EVEX prefixes
(`inverted`), the condition, comparison predicate and rounding mode an
opcode or immediate names, the half of a lane an immediate selects, the
size of an EVEX memory operand and its displacement's scale, the default
segment, the features of the extensions the model leaves out, and the
zeroing choice of each kind of instruction (162 results). It leaves out
387 definitions: those that take a `Dialect` (which holds a whole
`CpuModel`), the decoder's state or the parser, and those whose value is a
reader rather than data, which are the opcode maps' lines and the decoder
itself. 3 more are held on `bitvec-rotates-and-wide-ops` (`inverted` at a
field read at bit 4095: a shift by k places is k shifts of one); the
evaluator agrees with the Lean on all three. So the tables are held to the
source only by the printer's rules and the kernel's check. Decoding
strings of bytes on both sides, under a processor model built on both, is
the comparison they need, and is next. It is in reach: with upstream's
`Encode.baseline` processor (long mode, no features) restated in Heather,
the kernel decides by `refl` that `48 01 C8` decodes to `add rax, rcx`,
upstream's own example, in about two seconds, nearly all of it
elaboration. `heather eval` decodes as well, but runs out of its budget
printing a decoded instruction, so such rows are to be stated as
equalities, not printed.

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

and each `x86_sampled_*_tests` with `ModuleVectors.lean` and the modules
its header lists:

```bash
scripts/lean-import/vectors.sh <upstream>/x86-model/x86/lean lib/x86/evidence/lean/ModuleVectors.lean lib/_tests/x86/x86_sampled_machine_tests.hthr X86.Machine.Guest.GuestNotice X86.Machine.Memory …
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

Not yet compared: the decoding of strings of bytes (above); the memory
system's relations, and `Prog` and `Sem`,
which are to be run on small programs against scripted answers; the
functions of a whole register file or a processor model (`Regs`,
`CpuModel`, the APIC's tables), which need one built on both sides; and
the 166 held rows above.

Later, once decoding is compared: the hardware observations of Sequent's
x86-hol replayed against the copy (`issues/x86-hol-observation-replay.md`),
and the model's tables written by script.

## 6. What the copy asks of Heather

Gaps in the language or library that the copy met, each with its issue.
Where one forced a spelling, the file has a `// workaround: [[issue]]`
marker, so that the spelling can be turned back when the gap closes.

| Gap | Issue | In the copy |
|---|---|---|
| Two types of one module cannot share a constructor name (71 of the model's 356 inductives do) | `constructor-names-shared-within-module` | `Type_Ctor` |
| A constructor spelled like a type takes the type away from modules downstream (the model names a constructor after what it carries: `Req.choice (d : Choice)`) | `type-and-constructor-of-one-name` | `Type_Ctor`: with the row above and the constructors that would hide a standard one, 72 of the 139 types with constructors printed so far |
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
| `_` cannot stand for an argument the elaborator could infer | `term-hole-argument` | the term Lean found |
| A constructor cannot take a field implicitly | `implicit-constructor-fields` | the field written; `_` in a pattern |
| A `let` cannot take a nested tuple pattern apart | `nested-let-pattern` | a `let` for the inner tuple |
| A declaration path's owner must be a type | `path-owner-must-be-a-type` | `Vmcb::Save_start`, `VectorOf_debug` |
| A recursion is read differently when an arm rebinds a parameter's name | `recursion-rebound-parameter-name` | `Succ(left2)` in `Decode_Parser::upTo` |
| A self-call through a function field after a `match` on the field's index is refused | `recursion-through-refined-function-field` | `Virt/Vmx/Refused` held back (§1) |
| A type argument is not inferred through a result type written with an alias | `type-function-result-hides-type-argument` | `ex86Memory<P>(p)` |
| A bound call's implicit arguments are settled before a later use can fix them | `bound-call-type-argument-fixed-by-later-use` | `Decode_Field_rmReg(sz := sz)`, `Decode_Field_form<False>(invalid)`: about 360 in the decoder |
| A type declaration nothing in its module uses is not checked | `unused-type-declaration-unchecked` | none needed; it let `syntax/simd` be committed with a bare `False` (Bool's constructor) in 15 fields, found a batch later |
| A record that extends another cannot set the part it extends as one value | `record-parent-part-not-written-whole` | the part's fields, each read from the value |
| Matching a family's value does not refine the types of other locals that name its index | `indexed-match-leaves-index-typed-locals` | the convoy (§2) in `insn/read_write` |
| A type under an owner's name can have no members | `nested-type-has-no-members` | `Sem_Breakpoint`, `Sem_AccessLog` |
| A shift by `k` places costs `k` passes over the word | `bitvec-rotates-and-wide-ops` | 180 sampled results of the GF(2) arithmetic held (§5) |
| A `match` with overlapping arms ran another arm's body, silently | `shared-arm-body-shadowed-by-inner-level` | fixed; found by the vectors (§5) |
| `let x: T <- e` did not check `e` at the carrier, so an `if` of `pure`s was refused with its type written | `annotated-bind-not-checked-at-carrier` | fixed |
| `(<- e)` inside an ascription or a record update was left unlowered | `nested-bind-in-ascription-left-unlowered` | fixed |
| A list literal that only it could type waited for ever as an argument | `collection-literal-argument-never-falls-back` | fixed |
| A list literal at `List<Sem(A)>` checked its items at `Sem`'s unfolding | `collection-literal-element-unfolds-type-function` | fixed |
| `Cons(Pointed::ret(x), f(xs))` was refused: a call's result was not recognized as the list it is | `constructor-child-type-read-only-inline` | fixed |
| A comparison inside a call's arguments was refused on the right of `=` | `comparison-refused-in-arguments-after-equals` | fixed |
| An instance made by `generate` was not found on first use under the cache | `instance-demand-misses-generated-instance` | fixed |
| `a < b` decided or not by the state of the cache | `instance-demand-misses-unfolded-carrier` | fixed |
