---
title: Adopt Rattle's x86-64 model as the Primary model of the processor
status: open
labels: [native,x86,semantics,design]
area: heather-in-heather
milestone: [hih-program-logic]
degraded-by: [constructor-names-shared-within-module, alias-members-not-dot-callable, member-clash-not-settled-by-import, nat-divmod-literal-unary, indexed-families, indexed-constructor-grouped-fields, inductive-not-declarable-under-owner-path, equality-test-at-deceq-type-variable, type-arguments-not-inferred-through-type-former, comparison-of-comparisons-not-read-as-bool, type-and-constructor-of-one-name, same-name-resolved-differently-under-cache, inductive-type-parameter-bounds, type-under-owner-declared-later, match-on-several-values, deep-pattern-refused-in-recursive-match, nested-bind-refused-under-comparison, carrier-not-read-from-open-expected-type, generated-decidable-eq-needs-bool-imported, term-hole-argument, implicit-constructor-fields, nested-let-pattern, path-owner-must-be-a-type, recursion-rebound-parameter-name, recursion-through-refined-function-field, type-function-result-hides-type-argument, record-parent-part-not-written-whole, indexed-match-leaves-index-typed-locals, nested-type-has-no-members]
created: 2026-12-18
updated: 2026-12-19
---

Minus's direction (2026-12-18, `docs/surveys/rattle-x86-model-survey.md`
§9): adopt the x86-64 model from Anthropic's Rattle as Heather's Primary
model of the processor, keep the models generated from Sequent's HOL4
theories as an independent check on it, and have Heather's native theorems
come to rest on it. In his words the value is that "it gives us a very
accurate model of x86-64". Accuracy is the measure of this work; what the
copy teaches about the language is a consequence and is filed as it is met.

This issue owns the direction and the order. The survey owns the facts
about the model (what it covers, how it is shaped, what its authors proved
and measured, its licence).

## What is decided

1. **A Heather copy, not a vendored Lean tree.** The model is translated
   into Heather and kernel-checked here. The Lean is not brought along and
   no equivalence with it is proved; both would be more code and more proof
   than a first release needs (Minus, 2026-12-18).
2. **The copy loses nothing.** Every named choice the processor makes
   (341 for Intel, 382 for AMD at the commit surveyed), every fault, every
   stuck state, every difference between vendors and every numbered
   assumption is carried over as written. Nothing is simplified to the
   subset the compiler emits. A departure is an entry in the ledger in
   `lib/x86/README.md` with its reason, never a silent edit.
3. **Readable source.** Same file layout, same declaration order, same
   names, the authors' comments kept. A reader with the upstream file open
   beside ours finds each definition in the same place.
4. **Evidence that the copy is accurate ranks with the text.**
   [[x86-model-copy-evidence]].
5. **Heather's rules become theorems about it.**
   [[x86-rules-proved-from-primary-model]].
6. **The Linux process model comes with it.**
   [[x86-user-linux-process-model]].
7. **Sequent's models stay** as a second, independently derived
   description ([[hol-generated-isa-models]]), and stay the route to A64.
   Where the two disagree, that is a finding about one of them, to be
   settled against hardware observations and the vendors' manuals.
8. **Language gaps met on the way are fixed or filed, not built around in
   silence** (`docs/agent-policy.md` §2, §4). The ones met so far are the
   `degraded-by:` links of this issue.

## Where it lives

`lib/x86/` (package `x86`, root `lib/x86.hthr`), outside `lib/std`. One
directory under one licence (Apache-2.0, upstream's), with its own `NOTICE`
and a per-file header naming the upstream path and commit.
`lib/x86/README.md` has the translation conventions, the table of Lean core
functions and the Heather functions that stand for them, the ledger of
departures, and the list of files done. Upstream is pinned by commit in
that README; upstream says it is "not maintained", so the pin is a record
of what was copied and not a subscription.

## Order

1. **The user-mode machine**, in the dependency order of the Lean modules:
   `Base`, then the state and configuration records up to
   `Machine/Request` and `Machine/Prog` (37 modules), then `Sem`, then
   decode, the instruction families and the encoder. Each family lands
   with its evidence.
2. **The bridge**, starting with the instruction forms the compiler emits.
3. **The Linux model** (`x86-user`).
4. **SIMD, floating point, threads** (the store-buffer memory and its
   theorems `MemoryIsEx86`, `RunsAreEx86`, `Ex86IsTso`).

The model's own theorems (the encoder and decoder round trips,
`InterpreterExact`, `ProfileMonotone`, `SubsetMonotone`, `SubsetSuffices`)
are proved afresh in Heather as their subjects land. Upstream's proofs use
classical axioms (`#print axioms` on the 2026-12-18 build shows
`propext`, `Classical.choice`, `Quot.sound` and nothing else); ours may
not, so each is a new proof and some statements will need a constructive
form.

## Not decided

- Whether the first release's stated assumption about the processor is the
  new model (assumed so until Minus says otherwise), and what happens to
  `lib/std/arch/x86_64/` once its rules are theorems.
- Whether the tables of the model (opcode maps, the list of choices) are
  generated by script from the Lean on each change or translated once and
  kept by hand. Generating is preferred where a table is large and
  regular; the first candidate is `Config/Choice` (1,110 lines).

## Relation to existing issues

[[isa-model-platform-assumption]] states the assumption a compiler theorem
is relative to; this issue changes which text that assumption names.
[[x86-64-machine-model]] asked for one canonical step relation for the
emitted subset; the adopted model is that relation for the whole
instruction set, and that issue's "simpler models prove into it" is item 5
here.

## Log

- 2026-12-18: Filed with its three parts ([[x86-model-copy-evidence]], [[x86-rules-proved-from-primary-model]], [[x86-user-linux-process-model]]). Dependency requests (`docs/agent-policy.md` §2), both *degrades*: [[constructor-names-shared-within-module]], because 71 of the model's 356 inductives reuse a constructor name of an earlier type in their file, so the copy spells the later one `Type_Ctor` and reads unlike its source at the most-used types; [[alias-members-not-dot-callable]], because the model calls its word operations with a dot on `Bits n := BitVec n` and the copy has to call them by path. Also met: a family with more than one index is refused ([[indexed-families]] lists multi-index as remaining), so `Lts.Steps` is a recursive function on its label list. (Xor is `⊕` on `BitVec`; `^` is power.)
- 2026-12-18: `X86/Base` is copied (`lib/x86/base/`: prelude, bits, size, table, address, lts) and kernel-checked, with 2,430 results computed by the Lean on the same inputs checked against it (`lib/_tests/x86/`, generators in `lib/x86/evidence/lean/`). The vectors found one difference on their first run: Lean's `/` on words gives 0 for a zero divisor and Heather's gives all ones, so the copy has `Bits::udiv`. Four more dependency requests, all *degrades*: [[nat-divmod-literal-unary]] (Lean defines word division through `Nat` division, which here does not evaluate at machine sizes, so `Bits::udiv` is defined by the long division instead; the model divides and takes remainders of naturals throughout, so this will come back); [[member-clash-not-settled-by-import]] (the model's `slice` on words meets the standard library's, so it alone is called by path); [[indexed-families]] (one index, of a type without parameters: `Lts.Steps` and `Lts.Trace` are stated by recursion on the labels and as the events of some `Steps`, with the source's constructors as theorems); [[indexed-constructor-grouped-fields]]. Fixed on the way: [[instance-demand-misses-unfolded-carrier]], which had `a < b` decide or not by cache state. Not provable here: `Table.ext`, which is function extensionality; the copy has `Table::Same` in its place, and the model's theorems that equate machine states will be stated up to it.
- 2026-12-18: Three more gaps from `X86/Base`, each filed and requested (`degraded-by`): an inductive type cannot be declared under an owner's name though a record can ([[inductive-not-declarable-under-owner-path]]; `Lts.Run` keeps its name, `Lts.Reachable` is a top-level `Reachable`); `j == k` at a type variable with `DecEq` has no decision ([[equality-test-at-deceq-type-variable]]; the copy writes `K.eq_bit(j, k)`); and the type arguments of a type with value parameters are not found through a type former ([[type-arguments-not-inferred-through-type-former]]; the copy writes `Reachable<L, S>(sys, s, t)`). `lib/x86/README.md` is the ledger of every departure and gap.
- 2026-12-19: First 33 modules after `X86/Base` are in (`config/`, `state/`, `machine/{guest/guest_notice,memory,request,prog}`, `sem/{interleave,sem}`), exported from `lib/x86.hthr`: the processor's configuration and state, the memory system, requests, `Prog` and `Sem`. They are printed by `scripts/lean-import` from Lean's own elaboration of each file (the dump holds, for every term, the constant and type Lean resolved it to), by fixed rules, with nothing edited by hand; all declarations print, and the whole package checks in the kernel with and without `--cache`. No results are compared with the Lean for these files yet: [[x86-model-copy-evidence]] is next for them. Fixed on the way: [[instance-demand-misses-generated-instance]] (an instance from `generate` not found on first use under the cache) and [[comparison-refused-in-arguments-after-equals]] (the parser). Nine more dependency requests, all *degrades*: [[type-and-constructor-of-one-name]] (the model names a constructor after what it carries, `Req.choice (d : Choice)`; a module downstream then lost the type `Choice`, by a re-export rule that does not look at kinds, so every constructor spelled like a type of the model is `Type_Ctor`; with the two rules beside it, 36 of 80 types so far, the largest way the copy reads unlike its source); [[same-name-resolved-differently-under-cache]] (two small cases where the verdict depends on `--cache`; every batch is checked both ways); [[inductive-type-parameter-bounds]] (D9); [[type-under-owner-declared-later]] (`Sem_Env`); [[match-on-several-values]]; [[deep-pattern-refused-in-recursive-match]]; [[nested-bind-refused-under-comparison]]; [[carrier-not-read-from-open-expected-type]] (`Pointed::ret(e, M := Sem)` in a block argument); [[generated-decidable-eq-needs-bool-imported]]. The relations of the memory system are inductives with their indices as parameters and an equation for each (D8), since [[indexed-families]] has one index. One translation rule was wrong in a way that changed meaning and is worth remembering: a `do` block passed as an argument was printed without its braces, so its actions ran in the block around the call; `refl` between the two forms fails, and the rule now keeps the block.
- 2026-12-19: The first comparison of the printed files with the Lean ([[x86-model-copy-evidence]], 6,643 results) found a fault in Heather and none in the copy: a deep `match` with overlapping arms ran another arm's body, silently ([[shared-arm-body-shadowed-by-inner-level]]). The pattern compiler parked a shared arm body under a name built from the arm's index, and an inner generated level reused the name. Fixed in `crates/elab/src/patterns.rs`, with `lib/_tests/lang/overlapping_arms_tests.hthr` stating four such functions at every value. This is the case for comparing results and not only checking: the copy's text was right, the kernel accepted it, and it computed something else.
- 2026-12-19: The second batch (decode, more of `machine/`, `theory/ex86`, the VMX notices) prints and checks in scratch. Seven more gaps met there, each a *degrades*, each worked around in the importer under its slug: [[term-hole-argument]], [[implicit-constructor-fields]], [[nested-let-pattern]], [[path-owner-must-be-a-type]], [[recursion-rebound-parameter-name]] (the parser's `upTo`; the importer renames the arm's variable), [[type-function-result-hides-type-argument]] (`ex86Memory<P>(p)`), and [[recursion-through-refined-function-field]], which holds back `Virt/Vmx/Refused` and the one module that imports it, `Virt/Vmx/GuestInsn`.
- 2026-12-19: 2026-12-19: The third batch is in: 33 more modules, the general-purpose instructions and the semantics they stand on (`sem/{fault,bus_lock,segmentation,access,control_flow,registers,stack,breakpoint,segment_load,progress}`, `machine/walk`, `delivery/tss`, `syntax/{general,simd}`, `arith/scalar`, `arith/crypto/{words,polynomial,aes,galois}`, `insn/read_write`, and the fourteen files of `insn/general/`). 91 of upstream's 351 files are now copied, every one printed by the importer with nothing edited by hand, and `lib/x86.hthr` checks in the kernel without `--cache`. Four elaborator faults met on the way are fixed, each with a test: a bind nested in an ascription or a record update was left unlowered ([[nested-bind-in-ascription-left-unlowered]]); an annotated bind's computation was not checked at the block's carrier ([[annotated-bind-not-checked-at-carrier]]); a list literal that alone fixes its parameter never fell back to a list ([[collection-literal-argument-never-falls-back]]); and a constructor's child whose type came off a callee's statement was read only in its inline spelling, so `Cons(Pointed::ret(b), f(xs))` was refused ([[constructor-child-type-read-only-inline]], [[collection-literal-element-unfolds-type-function]]). Three gaps are worked around in the importer under their slugs: [[record-parent-part-not-written-whole]], [[indexed-match-leaves-index-typed-locals]], [[nested-type-has-no-members]]. The batch is compared with the Lean at 2,068 sampled results ([[x86-model-copy-evidence]]). Next: the run loop (`Exec/Run` and the 27 files it closes over), then the decoder (23).
- 2026-12-19: The fourth batch is in: the decoder, 23 modules (`syntax/{system,x87_instr,instr}`, `decode/{head,decode_m,line,field,general_field,system_field,simd_field,unmodelled,decoder,encodable,extent}` and the nine opcode maps under `decode/map/`), so 114 of upstream's 351 files are copied, each printed by the importer with nothing edited by hand. Every workaround is in the importer; no elaborator change was made for this batch. Two gaps filed: [[bound-call-type-argument-fixed-by-later-use]] (a call bound by `<-` is elaborated with nothing expected of it, so an implicit only a later use fixes is refused; the importer writes the ~360 the decoder has, reading them off the type Lean gave the call where it stands, and `Dump.lean` now records each `(← e)` Lean lifts so that a found term naming one can be printed with the action bound by name first) and [[unused-type-declaration-unchecked]] (a type nothing in its module uses is never checked: batch 3's `syntax/simd` was committed with `Empty` printed as a bare `False`, which without `import logic` is Bool's constructor, in 15 fields, and the failure surfaced a batch later as "`Instr` cannot be used here"; the importer now imports `logic` for it). Also fixed in the importer: each printed file now begins with its source's own copyright and licence lines, which matters for the opcode maps, adapted upstream from Intel XED and Intel's copyright; `lib/x86/NOTICE` now carries upstream's XED notice and its notice of facts taken from other systems. Next: `Fetch` (one file), then what `Cycle` needs to fetch, decode and run one instruction (100 files), then the run loop (26).
