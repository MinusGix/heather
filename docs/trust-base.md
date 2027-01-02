# What you trust when Heather says "proved"

When Heather accepts a theorem, what could still be wrong? This page answers
that. It lists everything a result rests on, what has been done to check each part,
and what hasn't.

It describes the K1 toolchain on 2026-12-31, with the lazy fast kernel and bytecode VM. If the code and this
page disagree, the page is wrong and needs fixing.

## The short version

**For a theorem, you trust three things:**

1. **The rules.** The logic itself doesn't allow a proof of something false.
2. **One kernel.** The program that checks proofs against those rules has no bug
   that lets a false one through.
3. **The statement.** The theorem says what you think it says.

You don't have to trust the tactics, the solvers, the library or whoever wrote the
proof, human or AI. They only produce proofs, and the kernel checks every one.

**For a compiled program, you trust a little more:** what is written down about the
processor, the linker and the caller. See [Compiled programs](#compiled-programs).

## From source to verdict

```
 source text
     |   parser and elaborator      turn text into precise terms
     |   tactics and solvers        look for proofs
     v
 precise statement + proof
     |
     |   kernel                     checks the proof against the rules
     v
 accepted or refused
```

A mistake above the kernel can make a proof fail. It can't make a bad proof pass.
But the parser and elaborator also decide what your *statement* means, so they
matter for point 3.

## The two kernels

| | `k1` | `k1-arena` |
| --- | --- | --- |
| Purpose | small and easy to audit | fast |
| Size, without tests and command-line tools | 2,783 lines of Rust | 17,379 lines of Rust |
| Used by | `heather replay` | `heather check`, `heather replay --arena` |
| Shortcuts | [two](#the-shortcut-in-the-small-kernel) | [listed below](#shortcuts-in-the-fast-kernel) |

Neither uses `unsafe` Rust or any outside library.

During `heather check`, tactics query the fast kernel's `Arena` directly through `KernelEnv`,
and elaborator conversion/matching questions (`ask.rs`) query `k1_arena::Arena` directly on
arena IDs via `evaluate_with` / `agree_with` / `matching_with` (validating every caller-supplied
`ExprId` via `validate_ids` inside `transaction_metered` without copying declarations into a
`k1::Draft` mirror or round-tripping `k1::Expr`). Standalone tactic tests still use a
`k1::Draft`, which can take over what the fast kernel has checked without checking it again.
Nothing a tactic computes, a question returns, or a `Draft` accepts counts as checked: the
finished proof still goes to a kernel. `heather replay` never uses any of them.

`heather check` uses only the fast kernel. You can have the small one check the same
result, without relying on the fast one:

```sh
heather check lib/std/std.hthr --root lib --wire-out std.k1
heather replay std.k1
```

The tests do this for all of `lib/std` and `lib/k1` (`crates/k1-cli/tests/library.rs`).
On 2026-12-23 the small kernel accepted **all of the mathematics, category theory and
the kernel written in Heather, with no axioms** and nothing left over.

Proofs about machine words are too slow for it. `heather replay` lists each proof it
couldn't finish, and everything that rests on one, then fails. `--partial` accepts
that result. In the rest of `std` some don't finish in the 5 million steps that the
test gives each. Their names are in
[crates/k1-cli/tests/unfinished](../crates/k1-cli/tests/unfinished/README.md), with a
reason for each area. The ones that no limit finishes rest on the
fast kernel alone. So do the libraries outside `std` that work on words, `native` and
`x86`, which this test leaves out.

**They are not fully independent.** The fast kernel borrows the small one's code for
universe levels, so a bug there would affect both. The same project wrote both, so
they may also share a misunderstanding.

## Each thing you trust

### 1. The rules

K1 is a small type theory with functions, pairs, equality, natural numbers,
user-defined data types and universes ([specification](kernel/k1-spec.md)). It has no
classical axioms, no function extensionality and no assumption that all proofs of an
equality are equal.

Lean proofs in [`lean/k1`](../lean/k1/README.md) cover part of it:

| Shown in Lean | Not covered |
| --- | --- |
| The core rules can't prove falsehood, in `Sort(0)` to `Sort(2)` | higher universes in that same proof |
| The same for all universes, when there are no earlier definitions | the two combined |
| A checker written in Lean follows all of these rules, and [runs on the library](../lean/k1/README.md#a-checker-that-runs) | the two Rust kernels, and the proofs it is too slow for |
| Definitions, inductive types, structures and coinductive records keep the logic consistent, in the lowest universes ([how](kernel/k1-metatheory.md#plan-data-types-keep-the-logic-consistent)) | **that the Rust kernels follow these rules** |

The last row matters most, because nearly all of the library uses data types. The theorem
(`Checked.empty_needs`) says: take any list of declarations without axioms, where each one was checked once
by the rules. A proof of `Empty` from them would need `Sort(3)` or higher somewhere.

**What still separates this theorem from the Rust code:**

1. **Nobody proved that `crates/k1` follows the rules.** They were written down in Lean by hand. If the program has
   a bug, or a rule in Lean says something else, the theorem doesn't notice. A test compares the generated
   types and reductions on three examples. The rest is reading and other tests.
   A declaration that the [checker in Lean](../lean/k1/README.md#a-checker-that-runs) accepts doesn't need this step:
   that checker is proved to follow the rules. It accepts 20,444 of the 20,498 declarations of `std`, and 20,388 of them
   use nothing that it hasn't accepted. The others need [more time than we gave it](../issues/k1-lean-checker-too-slow.md). It refused none.
2. **Universes from `Sort(3)` on** are left out. Nothing in `lib/` needs them. The test `the_library_needs_no_sort_3`
   starts from every declaration (43,189 on 2026-12-24) and follows each generic definition to the levels it is used at. The highest
   sort is `Sort(2)`, once: for `Category.[1]`, the type that the category of small setoids has. Everything else stays at `Sort(1)`
   or below, except eliminators into `Sort(1)`, whose types name `Sort(2)`. So the theorem covers the whole
   library. If a declaration goes higher one day, that test fails.
3. **Axioms.** The theorem allows none, so it says nothing about a development that has one.
4. **`heather check` runs the fast kernel**, `k1-arena`. Only tests connect it with `k1`.
5. **Lean.** You trust its kernel, and its three standard axioms.

### 2. The kernel program

No proof says either Rust kernel follows the rules. The [checker in Lean](../lean/k1/README.md#a-checker-that-runs) has
such a proof, but it is slow. A test runs it on `std/core` where Lean is installed. For everything else, the evidence for the Rust kernels is that they are
small, have never disagreed on a library proof that both could finish, and pass tests
that feed them bad proofs. Some tests break library proofs at random, or make up terms
and types, and compare the two kernels' answers. The
[review of December 2026](kernel/k1-review-2026-12.md) says what that found, which
rules have a test and what nobody has checked.

You also trust the Rust compiler, the operating system and the hardware.

### 3. The statement

The kernel checks the statement it is given. It can't tell whether that's the one
you meant. Two things can go wrong:

- **You wrote the wrong thing.** For example, an assumption that can never hold
  makes a theorem true and useless. Read the statement and every definition it uses.
- **Heather misread it.** The parser and elaborator turn your text into the precise
  statement. They're much larger than the kernel, and `heather` has no
  command that prints the kernel's version back for you to compare.

### 4. Axioms

An axiom is accepted without proof. The standard library has none.

- `heather check` reports named axioms from the source and verifies the kernel
  `Decl::Axiom` counts stored in each compiled `.k1s` segment (persisted in `.k1t`
  receipts for cached checks, and re-checked on linked `Decl::Axiom` entries before
  writing `--wire-out`). By default it refuses if either source axioms or kernel
  axioms are non-zero; pass `--allow-axioms` to allow them while still listing them.
- `extern C fn` declarations elaborate to kernel `Decl::Axiom`s (or for `&mut List<uN>`
  parameters, a single `Sigma` axiom projecting the function `Def` and its `<name>_len`
  length-preservation theorem). They are refused by default in `heather check`,
  `heather wire`, and `heather replay` (requiring `--allow-axioms`), refused in standalone
  executables and `heather run`, and permitted only in C-callable object builds
  (`heather build`), where every imported symbol and assumption is surfaced explicitly
  (see [Object files](#object-files)).
- `heather replay` counts `Decl::Axiom` entries directly in the kernel (either the
  small kernel or `--arena`). By default it fails non-zero if any axiom is present;
  with `--allow-axioms`, `heather replay` prints the count and exits 0. It is still
  the stronger check because it does not rely on cached segments or receipts.

### 5. What modules take from each other

`heather check` gives each module a kernel of its own. That one takes what the imports
declare, without their proofs. So a theorem has to say the same where it is used as where it
was proved. In December 2026 we found two ways in which it didn't, and each let `heather check` accept a proof of `3 = 4`, and so of anything:
two declarations with one name, and a result from the cache that rested on an instance
which had changed since. The kernels were right each time. They had been given different statements.

Now `heather check` compares all of it, instead of each way being closed by itself. For each declaration there
is a hash of what the kernel that checked it had: its type, its definition if others can
unfold it, its part in a data type, its name, and the same for every constant in it. Each module's kernel is compared
with that before its result counts, and so is what a module from the cache rests on
([how](../crates/k1-modules/README.md#an-importer-has-what-was-checked)). This costs no time that we could measure.

| What a module takes | What notices a mistake in `heather check` | Does `heather replay` notice? |
| --- | --- | --- |
| Statements, definitions and data types | the comparison | yes: it checks every proof with what it really refers to |
| Which declaration each constant in them is | the comparison | yes |
| What is elaborated or generated again, such as declarations with default arguments and the lemmas of `omega` | the comparison | yes |
| A result from the cache, after something changed | the comparison, for everything that the statements, definitions and proofs mention | yes, if a proof is wrong now |
| That a theorem was proved | nothing: the cache says so ([below](#6-the-cache)) | yes |
| That there are no axioms | kernel `Decl::Axiom` count in each segment, persisted in `.k1t` receipts (and checked on linked `--wire-out`), refused by default | yes: it counts and refuses them by default |
| What a name, an operator, an instance, a `register` line or a default argument means in the module's own text | **nothing** | **no** |

The last row can't make the kernel accept a false statement. It decides what your text says, so it belongs to [the
statement](#3-the-statement). An import can't change it without a word: if instances of two modules fit, they have to be
[equal by computing](../crates/k1-modules/README.md#names), or it is an error. The exception is a `designation`, which only
the x86 model [exports](../issues/x86-import-changes-number-operators.md). A module from the cache has the meaning that it had when it was
checked, and only its key says that a new check would give the same.

**`--wire-out` with `heather replay` is the stronger check.** It puts all modules in one file with one numbering, and one
kernel checks every proof in it from the beginning. It takes nothing without a proof, so it needs neither the comparison
nor the cache to be right. But the file has no names. It says that everything in it is proved, and not
which of it is the theorem that you read.

### 6. The cache

`heather check --cache` skips files that passed before, storing compiled modules in a 2-tier
packed segment store (`seg-hot` hot metadata/signatures/reducible bodies and `seg-cold` opaque
proof bodies, compacted via `heather gc`, with legacy `.k1s` fallback) and packing receipts into
indexed `idx`+`tail` files (with inline registry deltas and legacy `.k1t` fallback). When an
imported module's receipt stamp matches (`KEY`, source hash, and direct dependency offers),
its receipt also pins the segment key, module header digest, and exported-row interface digest so
its hot segment opens directly without re-parsing its AST or re-planning transitive import slots;
any mismatch in pack checksums, cold bounds, header digest, inline registry delta digest, row
layout, or exported-row digest falls back to full import planning and re-checking. Cold opaque
proofs are only read on demand for `--wire-out` or `heather replay`. The cache notices accidental
damage via per-record/per-blob checksums and source or dependency changes via hashes, but not a
file in the cache that someone changed on purpose.

`heather build` and `heather run` also keep evaluated closed-term answers (`.k1a`)
and compiled binary or object outputs (`.k1b`) in the cache
([`answers.rs`](../crates/k1-modules/src/answers.rs)). On a `.k1b` cache hit,
`heather build` returns the previously written bytes without re-opening or re-checking
the compiler proof in the kernel, and currently fingerprints the `heather` executable
by `(size, mtime)` ([`build/native/mod.rs`](../crates/k1-cli/src/build/native/mod.rs)), which
can collide on reproducible stores (such as NixOS `/nix/store`) where mtimes are
pinned. For a result that matters, omit `--cache` (or use `--proof` with a fresh
check and `heather replay`).

## Shortcuts in the fast kernel

A shortcut gives the same answer as the rules, sooner. If it's right, it lets you
prove nothing new. If it's wrong, it is a false rule. So every shortcut is part of
what you trust, and every one belongs in this table.

| Shortcut | Stands for | Why we believe it | Status |
| --- | --- | --- | --- |
| Sharing exported subterms across declarations in a [batch](../crates/k1-arena/src/convert.rs) | rebuilding the same K1 expression at each root | Each exporter borrows one immutable arena. A validated ID names the same node and children throughout that borrow. Rewinding or replacing the arena requires a new exporter. [Tests](../crates/k1-arena/src/tests.rs) check reuse after rewind and replay a valid and an invalid proof in both kernels. The [bridge test](../crates/elab-v2-arena/src/bridge.rs) compares the bytes with separate exports. | in use |
| Numbers stored as binary values, of any size | that many successors of zero | the small kernel stores them too, but only adds or takes away 1 | in use |
| Holding `1000 + x` as "1000 successors, then `x`" | the same successors, one at a time | code review, and tests with unknown `x` | in use |
| Adding a known number in one go | addition's own steps | the step is matched exactly: it adds one successor and does nothing else | in use |
| Repeating an addition of a known number in one go (`add_step` / `fire_add_step` in [`value.rs`](../crates/k1-arena/src/value.rs)) | `n` steps of `λ _ ih. add c ih` (or inline `ElimNat` addition) | `add` is matched syntactically as `λ x y. ElimNat _ y (λ _ ih. Succ ih) x`, `c` mentions neither binder (`Node::free`) and evaluates to a known numeral `m`, so `n` steps add `n * m` successors (or leave the base unchanged for `m = 0`); tests with unknown `x`, reversed/dependent steps, and damaged definitions in [`shortcuts.rs`](../crates/k1-arena/tests/shortcuts.rs) | in use |
| Counting two numbers down together, for subtraction and comparisons | the same steps, one at a time | code review and tests | in use |
| Fast multiplication, powers (including `2^n` by bit placement in [`value.rs`](../crates/k1-arena/src/value.rs)), division with remainder, and halving, also when the function is passed around as a value | the Heather definition | [the kernel checks equations](#how-fast-arithmetic-is-checked) for each definition; tests with damaged definitions, called directly and through a value | in use |
| Collapsing `(n + x) * m` with unknown `x` and known `m` into `n * m + x * m` (or `x * 0` when `m = 0`) (`mul_stuck` in [`value.rs`](../crates/k1-arena/src/value.rs)) | `n` steps of the checked multiplication rule `mul (Succ k) m = m + mul k m` | follows by induction on `n` from the equation already checked for `Op::Mul`; tests with unknown `x`, `m = 0`, and damaged definitions in [`shortcuts.rs`](../crates/k1-arena/tests/shortcuts.rs) | in use |
| Stopping `(4034 + x) / 256` with an unknown `x` after one step | going down 4034 steps, each of which waits for the next | the kernel checks that a step gives no answer before it has the last one; comparing takes the same single steps; tests with unknown `x` | in use |
| Working out an argument once, when first needed | substituting it everywhere | compared with the previous evaluator on 17 libraries, and with the small kernel | in use |
| Treating two terms with the same spelling as equal (including settled neutral `Val::Var` and `Val::App` values in [`value.rs`](../crates/k1-arena/src/value.rs)) | comparing them piece by piece | code review and tests | in use |
| Comparing the arguments of two calls or eliminators before unfolding or forcing them, including stepping structure projections (`unlike` / `project` / `same_elim_nat` in [`calls.rs`](../crates/k1-arena/src/calls.rs)) | unfolding or reducing both and comparing what comes out | Equal arguments give equal results for definitions, closed `Rec`/`Proj`/`ElimNat` spines, and closed `StructProj` heads before eta-expansion. Only compare `ElimNat` operands outside hole matching and with equally long spines. A saturated `StructProj` on a constructor extracts the field without unfolding it. Failure to prove congruence leaves the ordinary comparison to decide. [Tests](../crates/k1-arena/tests/agree.rs) vary arguments, operands, fields and universes. | in use |
| Selecting a match arm before comparing calls (`select` in [`calls.rs`](../crates/k1-arena/src/calls.rs)) | one iota step as in `choose` in [`value.rs`](../crates/k1-arena/src/value.rs) | Outside hole matching, the target after the prefix and indices must be a saturated constructor of this recursor with no recursive fields. Apply its minor premise to the fields in order, skipping parameters, then to all arguments after the target. Leave the result delayed. Choosing the wrong arm or argument can equate distinct terms. [Both kernels](../crates/k1-arena/tests/agree.rs) compare both arms and vary each input to a parameterized indexed match returning a function. | in use |
| Comparing fields of an eta structure directly (`as_made` in [`calls.rs`](../crates/k1-arena/src/calls.rs), used in `same_struct` in [`judge.rs`](../crates/k1-arena/src/judge.rs)) | applying each structure projection and reducing `proj (ctor args...)` | `as_made` only unfolds definitions and steps structure projections until the structure's constructor is at the head and extracts argument `params + j`, falling back to projections otherwise; code review and tests | in use |
| Remembering results while checking one declaration | doing the same work again | code review and tests | in use |
| Remembering the inferred type of an open term across contexts ([`judge.rs`](../crates/k1-arena/src/judge.rs)) | re-inferring the term under each binder it doesn't mention | keyed by `(node, env_from(n.innermost()))` using `Node::free`, which fixes every free variable the term mentions; cross-checked on the library by `Arena::doubts` ([`recheck.rs`](../crates/k1-arena/src/recheck.rs)) and [`contexts.rs`](../crates/k1-arena/tests/contexts.rs) | in use |
| Remembering an open call across contexts ([`value.rs`](../crates/k1-arena/src/value.rs)) | building and evaluating the call again under each binder it doesn't mention | keyed by `(node, outside(env, n.innermost()))`, dropping only inner entries the call cannot mention; cross-checked by `Arena::doubts` ([`recheck.rs`](../crates/k1-arena/src/recheck.rs)) and [`contexts.rs`](../crates/k1-arena/tests/contexts.rs) | in use |
| Words stored as packed bits | the same `BitVec`, bit by bit | the kernel checks equations for each operation, as for arithmetic; code review and tests for packing and opening | in use |
| Reusing declarations, nominal blocks, and justified fast/word shortcuts already checked by another arena in the same process ([`facts.rs`](../crates/k1-arena/src/facts.rs)) | checking the declaration, nominal block, or shortcut equations again in the new arena | exact byte-for-byte canonical syntax DAG and dependency `FactRef` array equality (hashes only pick buckets, never decide); enforces bijective slot sharing, backwards-only non-vacant slots (`Prefix::occupied` bitset in [`slots.rs`](../crates/k1-arena/src/slots.rs)), declaration-kind separation (`Axiom` vs `Def` vs `Theorem`), and remaining `Fuel`; maps word-shortcut families through the verified dependency slot table; bypassed by `replay` and `Arena::doubts`; negative tests in `facts.rs` | in use |
| Importing opaque kernel-minted [`CheckedEntry`](../crates/k1-arena/src/facts.rs) snapshots directly across arenas (`capture_checked_*` / `import_verified_*`, including process-cached `#nat`/`#acc` support preludes) and eliding `Speller` re-serialization when every dependency matches both its `FactRef` and verified content hash ([`content.rs`](../crates/k1-modules/src/content.rs), [`lazy.rs`](../crates/k1-modules/src/lazy.rs)) | wire decoding, `FactTable` lookup, re-checking, and re-spelling the imported declaration or nominal block | `CheckedEntry` can only be minted by `k1-arena` from a committed checked entry; `import_verified_*` verifies exact dependency `FactRef` equality, strict bijection (no aliasing of distinct dependencies), backwards-only non-vacant slots, gap bounds, payload kind, and remaining `Fuel`, falling back to full decode/check on any mismatch; bypassed by `replay`, `Arena::doubts`, and `no_fact_cache`; `k1-modules` only marks a slot (or `#nat`/`#acc` support run) compared after `import_verified_*` succeeds and every dependency content hash and slot symbol matches the defining segment; negative misuse tests in [`facts.rs`](../crates/k1-arena/src/facts.rs) and [`lazy.rs`](../crates/k1-modules/src/lazy.rs) | in use |
| Sharing a call between a test and a branch in [the VM](../crates/k1-arena/src/vm.rs) | delaying and forcing the call again in the selected arm | Only look through an arm without field binders. A child with zero arguments has exactly its parent's environment, so it may reuse the parent slot even when that expression is its whole body. Install the slot after compiling its thunk. The [arm test](../crates/k1-arena/tests/vm.rs) checks the two branches against the ordinary evaluator, compares a shorter run to the small kernel and refuses a swapped result. |
| Safe-Rust call-by-need stack bytecode VM for closed and open reduction ([`vm.rs`](../crates/k1-arena/src/vm.rs)), with 12-byte opcodes, fused `LoadForce` slot writeback, inline `FastCall` (including `Op::Pow` and wide borrowed-digit `WordOp`s)/`BranchRec`/`StructProj` (via `ProjSite` with lazy `stuck_chunk` fallback so unused type parameters are never materialized on constructor hits)/`Apply`, head-strict argument emission (`head_strict_var`), compile-time loop-invariant hoisting (`compile_closure_with_licm`), on-demand compilation of large lazy subterms (`MakeLazyAst` / `vm_open_code`), in-place `TAG_PLUS` chain collapse (`gather_vm_nat` / `PLUS_EXACT`, matching `value.rs::gathered`), and transaction-scoped `WordOp::Zip` gate, `call_memo`, and `divmod_memo` tables | evaluating the same term to WHNF in the NbE evaluator ([`value.rs`](../crates/k1-arena/src/value.rs)) | compiled lazily per committed `Def` or open term (evicted on rollback/`close`), skipped while `Arena::open` is active, with the restrictions below for open terms, uses the same justified `Op`/`WordOp` equations, fuel accounting, and call-by-need sharing, falls back cleanly to NbE on bail via lossless `BlackHole` unwind without mutating NbE state, and is differentially verified against NbE on every force under `Arena::doubts` (`vm_recheck`), [`vm.rs`](../crates/k1-arena/tests/vm.rs), `scripts/kernel-damage --fast`, and `scripts/kernel-mutants --kind chosen` | in use |
| Comparing delayed calls and Nat recursions during [VM verification](../crates/k1-arena/src/recheck.rs) | forcing both copies, which can expand a symbolic product into one comparison per predecessor | In `Arena::doubts` both copies must still be unevaluated, either the same application in two environments or two delayed Nat eliminators. Require an independent equality check in the ordinary evaluator with the VM disabled. If it cannot establish equality, force and compare as before. Keep the comparison of computed values and full-environment replays. The delayed product test checks both kernels, including unequal inputs, an ignored argument and a deliberately wrong stored result. | tests only |
| Sharing invariant arguments in a partially applied definition ([`vm.rs`](../crates/k1-arena/src/vm.rs)) | substituting the supplied arguments each time the remaining lambda is applied | Peel exactly the supplied binders. Capture free variables by their original de Bruijn indices in reverse argument order, with the same universe levels. A shared lazy computation can only mention those captures, never the remaining binders. Walk the arguments of the same flattened calls that the emitter generates. [Parity tests](../crates/k1-arena/tests/vm.rs) compare with the small kernel and NbE, change an input, and skip an expensive middle argument. | in use |
| Compact closures and lazy induction hypotheses in [the VM](../crates/k1-arena/src/vm.rs) | storing a fresh copy of the code, environment, recursive prefix and child on each use | Only empty closures with an eleven-bit level list index fit inline. The heap tag range is disjoint and larger indices keep all their bits. Recursive calls share the immutable motives, minors, parameters and universe levels of the same block. The recursive argument is the original field at its own index, and the member still selects its own recursor. [Tests](../crates/k1-arena/tests/vm.rs) compare a tree with two different children and a captured parameter against NbE and the small kernel, and reject a changed parameter or child. The closure layout test crosses the level index boundary. | in use |
| Reducing calls below binders in [the VM](../crates/k1-arena/src/vm.rs) | forcing the same open term in the ordinary evaluator | Delay an open argument in its original environment, including the universe list. Only the lambda body sees the extra entry. Never reuse the closed syntax caches for open arguments. A mask is an exact capture list only when bit 63 is clear. Preserve neutral variables and return to NbE for unsupported heads. An open query may leave the original application in NbE to retain its sharing. This choice must preserve both the head and which local it refers to. Rechecks run outside the VM. [Parity tests](../crates/k1-arena/tests/vm.rs) pass a neutral function through a constructor, change which binder it reads, and distinguish arguments of a long call. The query test compares both input formats with the small kernel on either side of the spine limit. The capture test shifts variables through the mask boundary. | in use |
| Shared children below binders ([`fire_switch_rec`](../crates/k1-arena/src/vm.rs)) | evaluating the original application in NbE | For unindexed recursion below a binder the VM can return to the ordinary evaluator on seeing two identical children, or a repeated constructor with the same recursive prefix among the last two branching calls. These addresses only select an evaluator. Never reuse a result on their account. Forget them after a force, on bail and when [collection](../crates/k1-arena/src/vm/collect.rs) moves the objects. The original arguments must reach NbE even when the functions returned by recursion are applied at different positions. [Both kernels](../crates/k1-arena/tests/vm.rs) check equal, different and overlapping children and reject wrong results at both positions. | in use |
| Collecting temporary values [between VM instructions](../crates/k1-arena/src/vm/collect.rs) | keeping every allocation until the reduction finishes | Every live object and suspended computation moves once, with its sharing intact. The two registers, stacks, saved thunks and pending results are roots. Trace only tagged fields. Keep code, environments and numeric limbs unchanged. Discard caches keyed by old addresses. Tests force collections while projecting through recursion, check the result with both evaluators and restore a suspended call after a failed attempt. A deep list contains digits that look like pointers. | in use |
| Arithmetic on borrowed [VM digits](../crates/k1-arena/src/vm.rs) | copying the digits before each operation | The input slice ends before the result starts. A register or a heap slice supplies little-endian digits. Zero has none. Two 64-bit inputs fit a 128-bit sum or product, with the existing charge on overflow of the low limb. Mask the result to the requested width before trimming zeros. Apply a cached gate only when every input pair present is known. Count an omitted pair of high limbs as input 00. Shorten the result only where every possible input pair yields zero or the actual difference cancels. Tests compare all 16 tables with individual bits and [check](../crates/k1-arena/tests/vm.rs) wide carries, missing limbs and truncation with VM rechecking. | in use |
| A [VM match](../crates/k1-arena/src/vm.rs) that ignores its induction hypotheses | passing lazy recursive results to every minor premise | Skip the innermost hypotheses only if all recursive arms bind them explicitly and none occurs in the body. Count them when capturing outer variables and subtract them when resolving slots. An attempt to load a missing slot declines compilation. Keep the full recursor for a neutral target. [The tree test](../crates/k1-arena/tests/vm.rs) compares two omitted hypotheses, a field, an outer variable and a further argument with both evaluators. It also distinguishes stuck matches. | in use |
| Tail calls on a literal in [the VM](../crates/k1-arena/src/vm.rs) | making and immediately forcing a recursive function for each predecessor | Match the entire bytecode of two unapplied closures. The base returns its sole argument. The step applies its induction hypothesis to one delayed expression, whose slots may contain only the step's environment, predecessor and accumulator. Thus `F(k+1, a) = F(k, body(k, a))`. Build those thunks in descending order with the original level arguments. Charge three ticks per step only if all fit before the next collection and in the remaining fuel. Otherwise take the ordinary path. [Tests](../crates/k1-arena/tests/vm.rs) vary the base, use the hypothesis again inside the argument and compare wrong answers with the small kernel. [Direct bytecode tests](../crates/k1-arena/src/vm.rs) compare both paths at the fuel boundary and require ordinary recursion for `F(k, F(k, a+1))` without falling back to the evaluator. | in use |

**Rules for adding one:**

1. It makes an existing rule faster. It never adds a new way to prove something.
2. It is simple. Solvers and search stay outside the kernel and hand it proofs.
3. It is checked against the definition it replaces, for every input. Trying a few
   inputs isn't enough. Our previous kernel did that, and in November 2026 that let it
   accept a
   [proof of `False`](../issues/fold-probe-nested-probe-variable-collision.md).
4. It goes in this table in the same change, with a test that tries to misuse it.
5. The small kernel doesn't get arithmetic, word, or caching shortcuts (it keeps only the two syntactic/congruence checks below).

### The shortcut in the small kernel

Two terms that are written the same are equal. The small kernel says so without
evaluating them. The rule behind it is that a term is equal to itself. It needs no
type and no other rule, and the kernel only compares what it has already typed in
one context, so the same text means the same there.

It is the function `same` in `crates/k1/src/check.rs`, about 20 lines. If it took two different
terms for the same, the kernel would accept a false proof, so you do trust it. A
"no" decides nothing. The hashes in it are there for speed: two numbers with the same
hash can be found in a few seconds, so equal hashes never decide either. The tests in
`crates/k1/src/tests.rs` give every kind of term the same hash and change one part at a time.

Alongside `same`, `same_calls` in `crates/k1/src/check.rs` applies congruence before opening
structures or unfolding head definitions: after cheap β, `StructProj`/`Rec` ι, and single-step δ
reductions, if both sides meet at the same constant with equal universe levels and equal arguments
(checked at the constant's exact telescope domains), it answers yes without unfolding the call
body. Like `same`, a "no" or trial-fuel exhaustion decides nothing and falls back to ordinary
reduction; it uses no caches or hashes, mirrors the formally verified strategy in
[`lean/k1/K1/Checker.lean`](../lean/k1/K1/Checker.lean), and is covered by negative tests in
`crates/k1/src/tests.rs` and `scripts/kernel-mutants`.

**After a change to a kernel,** two scripts test it beyond the ordinary tests. `scripts/kernel-damage --base COMMIT`
damages the library in many places and compares what the small kernel says with and without the change, or with `--fast` the
fast one. `scripts/kernel-mutants --kind chosen` puts mistakes into both that were picked by hand, one at a time, and fails if the tests
don't notice one.

### How fast arithmetic is checked

When you define a function, the kernel looks at its shape. If it could be one of the
operations it knows, the kernel tests fixed equations on **unknown** numbers, using its
ordinary rules. For multiplication there are two:

```
f(0, n)        ==  0
f(Succ(m), n)  ==  n + f(m, n)
```

If they hold, `f` is multiplication for every input, and the kernel may multiply
directly. If not, `f` stays an ordinary function. The name plays no part, and nobody
has to vouch for it.

What you trust here is that these equations are the right ones, and that the
[big-number code](../crates/k1-arena/src/nat.rs) is correct. Division multiplies its
answer back to check it. The equations are in
[`fast.rs`](../crates/k1-arena/src/fast.rs).

**Machine words** work the same way. Each equation says what an operation does to the
first bit, and that it does the same to the rest. For `xor`-like operations:

```
f(g, BCons(k, a, x), BCons(k, b, y))  ==  BCons(k, g(a, b), f(g, x, y))
```

There are eight kinds: to and from a number, reading a bit, combining two words bit by
bit, changing each bit, adding with a carry, and moving up or down by one. Subtraction
is adding with a different carry rule. The kernel reads the rule for one bit off the
definition, has the equations confirm it, and loops over the bits. So what you trust is
those loops and equations, in [`words.rs`](../crates/k1-arena/src/words.rs), and not
separate code for each instruction.

[The tests](../crates/k1-corpus/tests/damage.rs) try definitions that are almost
right, such as one that goes wrong only after a million. They also break the library's
definitions at random and compare every answer with the small kernel.

**The solver behind `by bv_decide` isn't something you trust.** It is a large C++
program outside the kernel. Its answer becomes a certificate, and the kernel evaluates
a checker that is written and proved in Heather
([design](tactics/bv-decide-design.md)). That evaluation relies on the word shortcuts
above. The small kernel accepts the theorems about the checker, but can't finish a
certificate, so these proofs rest on the fast kernel alone.

**The cost of rule 5:** proofs that depend on big arithmetic are too slow for the
small kernel, so they rest on the fast one alone. `heather replay` says which. The
plan is then a second fast kernel, and in the end one written and proved in Heather.

## Compiled programs

A proof about a Heather function is about the function. Whether the machine code does
the same thing depends on how you built it.

`heather build` and `heather run` have one compiler, which is written and proved in Heather. It makes code for functions
on machine words, `Bool` and lists of words, and refuses all others. No C compiler takes part.
What the proof rests on is below, for [object files](#object-files) and for [executables](#programs-that-heather-run-and-heather-build-start).

The previous toolchain had a proved optimizing compiler. It's archived under the tag
`legacy-final-2026-12` and doesn't run on K1. The
[plan to rebuild it](native/compiler-design.md) replaces the hand-written instruction
meanings with [Rattle's model of the processor](native/rattle-x86-port.md).

### Object files

`heather build` runs a compiler that is written and proved in Heather, and the kernel checks each file that it
writes. The theorem (`Elf::Exported` in [`lib/native/object`](../lib/native/object/exported.hthr)) says: whoever
links and loads this file, and calls the address of the name with the arguments in place, gets what the Heather
function returns, or the program stops because something that is tested at the entry doesn't hold. It uses no axioms unless the module imports `extern C fn` declarations. It rests on what the [next section](#proofs-about-machine-code-in-libx86thread) says about the
processor and the system, and on these:

- **The linker and the loader follow the format** (`Elf::Linked`). Our description of it is
  [`Elf::read`](../lib/native/object/format.hthr) (parameterized by [`Elf::Arch`](../lib/native/object/constants.hthr) via `read_for`). They put each loaded section (`.text` RX, `.rodata` R, `.data`/`.bss` RW) in memory at its required alignment in the lower half of the
  addresses, pairwise disjoint, apply every `SHT_RELA` relocation (`R_X86_64_PC32` from `.text` into `.rodata`, `R_X86_64_PLT32` to `SHN_UNDEF` external symbols under `--extern` and `extern C fn`, plus `R_X86_64_64` and AArch64/RISC-V64 kinds in the format spec) leaving non-relocated bytes unchanged (`Patched`), ignore non-loaded metadata sections (`ExtraSection`: `.note.heather`, `.eh_frame`, `.comment`, `.debug_*`), and place each symbol at its section base plus its value.
  Nothing is assumed about a file that `Elf::read` refuses. That these assumptions *can* hold for every file that we
  write is proved (`can_be_linked`, `can_be_linked_extended`). Multi-`.o` builds (`--extern`) prove `Elf::ExportedWithExterns` and compose with proved callee objects via `Elf::compose_exported` ([`compose.hthr`](../lib/native/object/compose.hthr)) using zero axioms; static archives (`--archive`) prove `ArchiveSound` ([`archive/write.hthr`](../lib/native/archive/write.hthr)). That your linker meets them is not. Four of them were tried.
- **The processor has `cmov` and `sse2`** ([`target.hthr`](../lib/native/machine/target.hthr)), which every 64-bit x86-64 processor has (x86-64-v1 baseline). The model names those features explicitly, so the theorem asks for them (`Loaded`). Standalone programs (`heather build` and `heather run`) also require `syscall` in long mode ([`Start.hthr`](../lib/x86/Thread/Start.hthr)).
- **The caller follows the C convention of Linux**, leaves enough room on the stack and passes
  buffers that are as long as it says. The buffers can be read, and written if the function changes them, and don't contain the function's own part of the stack or its code.
  The header reports the bound when known. Recursion or `--extern` can leave it unknown.
  Routine prologues with frames larger than 4096 bytes probe every 4 KiB page via `or byte ptr [rsp], 0`.
  A call to a symbol imported with `--extern` uses Heather's internal convention.
  The [zlib example](surveys/c-zlib-migration.md#a-separate-check-through-the-heather-compiler)
  checks the actual callee against that convention, including the stack it sees.
  In a relocatable object's system contract the System V interface describes
  calls *into* the exports. For calls *out* to other objects, the import
  clause records the separate obligation. A proof that the contract renders
  to particular bytes does not itself discharge that obligation.
- **What the header lists as assumed holds.** Preconditions, and proofs inside of arguments, that code can decide are tested at each call, and so is that a buffer that changes has
  no byte in common with another one. The theorem covers these tests. [Who makes sure of a precondition](native/compiler-design.md#who-makes-sure-of-a-precondition) has an example of each kind.
- **Imported `extern C fn` symbols meet their C contract (`ExportedWithExternsOn` / `ExportedWithExternsOnW`).** When an object imports external C functions, Heather proves correctness relative to their kernel `Decl::Axiom`s and emits verified local `.text` `ForeignWrap` stubs ([`foreign_stub.hthr`](../lib/native/object/foreign_stub.hthr)) that enforce post-call runtime checks (`Bool` `< 2`, enum discriminants `< ways.len()`, and decidable return-refinement `GuardCode`s — trapping via `ud2` / `SIGILL` on violation) and preserve `&mut List<uN>` `(ptr, len)` registers while callers automatically enforce `separate` anti-aliasing guards. What remains assumed of each C function — and not proved by Heather — is System V AMD64 ABI compliance, termination, leaving caller memory untouched outside passed `&mut` buffers, preserving `&mut List<uN>` lengths in place (the synthesized `<name>_len` projection of the `Sigma` axiom), satisfying the Heather axiom, and any undecidable return invariants. Every imported C symbol, post-call check, and assumption is surfaced across CLI stdout (fresh and cached), `.h` comments (`emit_header_with_foreigns`), `.rs` (`emit_rust_with_foreigns`, forcing `pub unsafe fn` + `/// # Safety`), `--contract` (`render_object_contract_ext`), `.note.heather`, and `proof.hthr` (which requires `heather check --allow-axioms`; `priv extern C fn` Heather names are sanitized).
- **The C or Rust compiler follows the C99 / Rust `#[repr(C)]` and System V AMD64 ABI.** Heather itself writes both the C99 `.h` header ([`header.hthr`](../lib/native/object/header.hthr)) and Edition 2024 Rust bindings (`--rust`, [`rust.hthr`](../lib/native/object/rust.hthr)), pins their bytes in `--proof` (`header_right`, `rust_right`), and proves `header_abi_sound` ([`c_abi/sound.hthr`](../lib/native/c_abi/sound.hthr)) and `rust_abi_sound` ([`c_abi/rust.hthr`](../lib/native/c_abi/rust.hthr)) showing every emitted declaration lowers under ISO C99 / Rust `#[repr(C)]` layout and System V AMD64 psABI §3.2.3 rules to `Native::plain_convention` (and safe Rust wrappers are emitted only when no unguarded preconditions or foreign C axioms remain). Rust CLI code only supplies source names/signatures and constructor names in `header_entries`, and integration tests cross-check real `cc`/`c++`/`rustc` compilers (see [ELF object files and executables](native/elf-design.md)).
- **The command says what it did.** Rust code states the theorem and writes the bytes that it names. With
  `--proof` you can read the theorem, check it again, and compare its bytes with the file; `--contract` and `--note` additionally emit and embed a proved System Contract ([`contract.hthr`](../lib/native/contract.hthr)) categorizing every guarantee and assumption into `[checked]`, `[standard]`, and `[presumed]`.

A test links the four functions `sum`, `memchr`, `memcmp` and `lower_bound` into C programs in three ways and compares their answers with
plain C. It is there to check these assumptions.

### Programs that `heather run` and `heather build` start

Both `heather run f args…` (single-function execution) and `heather build` / `heather run main.hthr` compile to a `Standalone` Linux ELF64 executable without a linker. For `heather run f args…`, Heather synthesizes a proved `Standalone` CLI runner ([`lib/native/cli/runner.hthr`](../lib/native/cli/runner.hthr), `Native::Cli::runner_keeps` + `Standalone::MadeSo` in [`promised.hthr`](../lib/native/promised.hthr)) that parses `argv`, tests decidable preconditions, calls `f`, formats its return value to `stdout` (or diagnostics to `stderr`), and exits through `exit_group`. Nothing in Rust parses ELF headers or decodes function results; Rust only invokes the cached executable and propagates its exit status. It uses no axioms and rests on these assumptions:

- **Linux starts a program as the format says** (`Linux::Begins` in [`lib/x86/Thread/Start.hthr`](../lib/x86/Thread/Start.hthr)). Our description of the format is [`Elf::read_program`](../lib/native/executable/format.hthr) (and [`Elf::read_pie_program`](../lib/native/executable/format.hthr) for `--pie` static PIE executables, plus `read_*_with_notes` for page-0 `PT_NOTE` under `--note`). Linux puts each segment in memory at its address (shifted by any page-aligned load bias `bias` for `--pie` `ET_DYN` executables, with dedicated `PF_R` `.rodata` when constants are non-empty)
  and with its rights, fills it up with zeros if it is larger there than in the file, starts at the entry, and `rsp` points to the end of a stack that is apart from the segments. Nothing is assumed about the other registers. That this *can* hold for each such program is proved ([`Started`](../lib/x86/Thread/Programs/Started.hthr), including `begins_pie` for high ASLR biases).
- **There is enough stack.** The theorem names the number of words for non-recursive programs under `StackMode::system`, or requires sufficient OS call stack for recursive functions (under `StackMode::system`; `--stack segment` refuses recursion). With `heather build --stack segment`, a non-recursive binary allocates its stack in a dedicated `PF_R | PF_W` BSS `PT_LOAD` segment with an unmapped guard gap below and switches `rsp` after capturing `argv`, so the theorem asks for `room = 0` bytes of kernel stack below initial `rsp` (`0 <= stack.below` holds for any `RLIMIT_STACK`).
- **Linux handles system calls as documented (`Heeds`, below).**

**A program made from `fn main`** has a theorem about the whole run (`Standalone::Made` / `MadePie` / `MadeWithNotes` / `MadePieWithNotes` in [`lib/native/whole`](../lib/native/whole.hthr)): from the first instruction on it asks Linux for what `main` asks for,
in the same order for each of the output and the errors, and then for its end with the status that `main` returns (for `--pie`, quantified over every valid page-aligned ASLR load bias `bias`). It rests on the points above and not on Rust code. What the theorem doesn't say
is in which order it asks the output and the errors, since `main` has them as two values that know nothing of each other.

**A program with a split disk** gets separate reply streams for opens and closes and for each open file.
[The file pass](../lib/native/owning/program_with_files.hthr) proves that a single [schedule](../lib/native/owning/proofs/file_replay.hthr) gives both the Linux disk transcript and the replies on those streams. Each read, write or close uses an issued channel that has yet to be returned. The pool records the requests of each returned channel separately, even if the next file uses the same descriptor. The disk capability permits both reads and writes. Opening a destination can truncate an existing file. The theorem makes no assumption that different paths name different files.

The [resource checker](../lib/native/resource/native_bridge_sound.hthr) checks how callers transfer handles and return them to their owner. The contract names the registered acquisition, release and container operations it relies on as `[presumed] resource-primitive`. Those assumptions concern the operations' ownership signatures. The generated code for them still goes through the compiler's proof.

**A program with a vector** has `main` as if there were memory without end, and a computer has not. So its theorem (`MadeSo` / `MadePieSo` / `MadeSoWithNotes` / `MadePieSoWithNotes` in [`promised.hthr`](../lib/native/promised.hthr)) says that the program does something that keeps a promise: what `main` says. Or Linux refused to give more memory, and then all that it wrote is a beginning of that,
then `out of memory`, and the status 71 ([the promise in full](native/program-memory.md#a-program-that-says-nothing-about-memory)). One thing more is assumed for it than for the others: that Linux gives memory as documented (`mmap`, below).

### Proofs about machine code in `lib/x86/Thread`

The compiler's theorem is built on these.
They prove what given bytes do on Rattle's full model, in every run that meets the
assumptions. They use no axioms. They rest on:

- **The processor behaves as the model says.** Real ones agreed in
  [13,396 cases](native/rattle-x86-port.md#checking-it-against-real-processors), and 134 more are
  undecided. Those are single instructions. Page tables, store buffers and interrupts, which these
  proofs also rely on, were not compared with a processor.
- **The program starts as the proof says.** For a routine, its bytes, its registers and its memory are in
  place (`Shows`). For every whole or `heather run` program, Linux gives it what the file says (shifted by any valid page-aligned ASLR load bias for `--pie`), a stack disjoint from the image segments in the lower half of canonical addresses (`<= 2^47`, with **no** assumption on where the stack sits, and `room = 0` bytes required below initial `rsp` under `--stack segment`), and its arguments (`argc >= 0`, including empty `argv` via `execve(path, {NULL}, envp)`)
  ([a line for each point and where it is written down](language/outside-world-design.md#14-what-machine-code-has-to-give)).
  It does **not** assume that file descriptors `0`, `1` and `2` are open at `execve`: `Process::open_at_start: InitialFds`
  allows any subset of `{0, 1, 2}` to be open (`Process::numbers` assumes only `open(2)` fresh-descriptor allocation and that
  `fcntl(fd, F_GETFD)` succeeds on `0`, `1`, `2` only when open). Programs lent `disk` emit a proved 90-byte `_start`
  prologue ([`main_reserve.hthr`](../lib/native/machine/main_reserve.hthr)) that probes `0`, `1`, `2` via `fcntl(fd, F_GETFD)`
  and reserves any closed slot with `openat(AT_FDCWD, "/", O_PATH | O_CLOEXEC, 0)` (preserving `-EBADF` on reads/writes to
  closed standard descriptors, exiting with status `126` if reservation fails, and proving `Standing` before `main` runs);
  non-disk programs need no prologue.
  [`Elf::Is` and `Elf::IsPie`](../lib/x86/Thread/Programs/Files.hthr) connect `Elf::read_program` / `read_pie_program` to `Image` and `Linux::Begins`.
- **The system leaves the thread undisturbed** (`Undisturbed`). Nobody else writes its memory
  or page tables while it runs, and the kernel brings it back as it was after each interrupt.
- **The kernel answers system calls as they are documented** (`Heeds`, with one line for each call in
  `Thread/Linux`), for programs that make some (requiring CPU `syscall` support). It changes only what the call says, and may never
  come back.
- **For programs that ask for memory** (`mmap` with `MAP_FIXED_NOREPLACE`, bounded by x86-64 4-level `TASK_SIZE_MAX = 2^47 - 4096`
  in [`Linux.hthr`](../lib/x86/Thread/Linux.hthr)): if Linux answers with the requested address, then
  these bytes are there, they can be read and written, nobody else has them, and none of them overlapped any existing mapping (`Linux::Returned.fresh`, matching `mmap(2)` `MAP_FIXED_NOREPLACE`). Nothing is said about what is in
  them. Disjointness from the stack and image segments follows dynamically from `MAP_FIXED_NOREPLACE` rather than from any stack-address assumption,
  and the OOM specification (`Out_of_room` in [`growing/right.hthr`](../lib/std/memory/memory/growing/right.hthr)) requires either an actual
  frontier `mmap` refusal, address-space exhaustion, or ≥193 doubling-bounded frontier refusals (ruling out degenerate tiny-`mmap` exhaustion).

The last three are hypotheses in the theorem, so you can read them there. `Undisturbed` isn't quite true of
Linux, which may change page tables while a thread runs, and nobody has proved that any
run meets all of them. [In detail](native/compiler-design.md#11-the-machine-underneath).

### Inspecting binaries and auditing foreign machine code (`heather inspect`)

- **Structural & note inspection (`heather inspect <file>`):** validates ELF64 files and GNU/SysV `.a` archives against Heather's Layer-2 specification (error codes `0..=25`) and security posture (`W^X`, `NX-stack`, `PT_GNU_RELRO`, static PIE). Every error code, table count, and security query in `heather inspect` is differentially cross-checked across 82 binaries against the natively compiled, proved `Elf::Raw::*_u64` validator in [`crates/k1-cli/tests/elf_corpus.rs`](../crates/k1-cli/tests/elf_corpus.rs). Embedded `.note.heather` / `PT_NOTE` payloads are self-reported metadata and are always labeled `UNVERIFIED CLAIM` unless verified with `--proof`.
- **Certificate verification (`heather inspect <file> --proof <cert.hthr> [--replay]`):** checks `<cert.hthr>` in Heather's kernel (refusing axioms unless `--allow-axioms` is passed; `--replay` additionally runs standalone `k1-arena` wire replay), inspects the kernel-checked `Segment` theorem signatures directly (never scraping source text), evaluates `Native::answer(Proof::file | Proof::archive | ForeignAudit::object_bytes)` inside the checked arena, and asserts byte-for-byte identity with `<file>` on disk. For `foreign-audit` certificates, it additionally requires every audited function namespace to prove `func_in_object` (`Elf::Raw::func_bytes(ForeignAudit::object_bytes, sym_name) = Some(func_bytes)`), `code_bytes`, and `code_right` inside the kernel, closing any gap between the `.o` on disk and the decoded instruction stream.
- **Automatic foreign x86-64 auditing (`heather inspect <obj.o> --audit [--emit-proof <file.hthr>]`):** decodes relocation-free `STT_FUNC` symbols inside Heather's kernel via [`lib/x86/Thread/ForeignSummary.hthr`](../lib/x86/Thread/ForeignSummary.hthr) (zero x86 decoder in Rust), synthesizes candidate proofs in [`audit.rs`](../crates/k1-cli/src/inspect/audit.rs), and submits every proof to Heather's kernel with zero axioms. Only the kernel verdict counts: a `[VERIFIED]` function is proved under [`lib/x86/Thread/Foreign.hthr`](../lib/x86/Thread/Foreign.hthr) for dual Intel+AMD decoding (`Code::RightWith`), memory safety, System V AMD64 callee-saved register preservation + balanced `rsp` + `DF = 0` (`AbiDone`), exact stack/buffer write-frame containment (`OnlyWrites`), termination (`Eventually`) or unbounded partial safety (`Safe` for `∀ k`), and multicore soundness (`X86Machine` `Arrives`/`SafeFor`). What it rests on is the same Rattle x86-64 processor and `Undisturbed` model above; what it does *not* prove (unless separately bridged via [`foreign_checked.hthr`](../lib/native/object/foreign_checked.hthr)) is functional input-output equivalence to a Heather specification. Functions with unresolved relocations/calls, unmodeled instructions, clobbered callee-saved registers, unbalanced `rsp`, or unbounded writes are cleanly refused.

## What Heather doesn't promise

- That a program is fast, or finishes within a time or memory limit.
- That Linux really has the memory that it gave. By default it says yes to nearly everything, and kills a program
  when there is none left ([Linux](native/memory-design.md#10-linux)). What the program did until then is right.
- That a program is safe from timing or other side-channel attacks.
- That a refusal means the claim is false. The proof may just be wrong. If the kernel
  ran out of a limit, the message says so.

## Known gaps, most important first

1. Neither Rust kernel is proved to follow the rules.
2. The consistency proof stops below `Sort(3)`.
3. Nothing shows you the exact statement the kernel checked. So nothing notices either if an import
   changes what a line of yours means.
4. Compiled programs rely on the x86/Linux model assumptions above (`Shows`, `Linux::Begins`,
   `Undisturbed`, `Heeds`), and functions on `Nat` are refused rather than compiled.
5. The tests run the small kernel on `std`, `k1`, the canonical `Elf::Note` codec, general ELF64 parser/table codecs, ISA-parameterized `LinkableFor`/`StartableFor`/`PieStartableFor` refinement bridges, multi-ISA object/executable/static-PIE/note format & writer specs, GNU/SysV Unix `ar` archive specs/writers, and the C99/Rust/System V AMD64 ABI layout/classification models, but not on full `native`, `x86`, and
   `std/cost/native`, and it leaves some proofs about words unfinished.
6. The two kernels share their universe-level code.
7. Cached checks (`--cache`, `.k1s`/`.k1t`) and compiled build artifacts (`.k1b`) trust what is in
   the cache, except for damage and changes; `.k1b` currently fingerprints the `heather` binary only
   by `(size, mtime)`.

## Check it yourself

1. Read the statement, and the definitions it uses.
2. Run `heather check` without `--cache` (axioms are refused by default).
3. Add `--wire-out`, then run `heather replay` on that file (axioms are refused by default).
4. If you want to go further, read `crates/k1/src`. It's meant to be read.

## How this page was checked

On 2026-12-21, by reading the code and running it:

- Both kernels accepted the whole standard library, with no axioms.
- 14 small files were each refused: axioms in several disguises, missing proofs,
  holes, endless recursion and a false arithmetic claim. Several were refused as
  syntax or name errors, so they show there was no loophole there and not that the
  kernel caught them.
- A cache file with one flipped bit was noticed and rebuilt.

On 2026-12-24, for [what modules take from each other](#5-what-modules-take-from-each-other): with two
imports swapped inside the loader, a module that says something else was refused, and
without the comparison it was accepted. The same for the cache, with a wrong key.
All 1,169 modules of the library pass.

On 2026-12-24 all Lean proofs were built again with Lean 4.19.0, and the checks for axioms
and gaps in that folder's README passed.
