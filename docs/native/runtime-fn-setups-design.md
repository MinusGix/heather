# `runtime fn` setups: what a setup is, what it checks, how it is proved once, how it lowers

Status: **decided 2026-10-31 (§14, as recommended); R5a built 2026-11-01; R5b's V6 2026-11-01; R5d's generator 2026-11-04 (§16.8).**
Round R4 of `docs/native/compiler-milestones-proposal.md` (issue
`runtime-fn-setups-design`, milestone `nh-front`). Written on master
`f9a1a59`. R5a (§13) built `rt`, its meaning, the host requests and the
reflector, and ran V1–V5; §16 records what that changed in §3.2 and §4.1.
Read §16 before the sections it amends.

The proposal (§4) fixed the frame: an ordinary `fn` is kerneltime
mathematics and never runs; a function crosses to the machine only when it is
marked `runtime fn` under a **setup**, a library value that boxes the function,
checks a judgment over its code, is proved sound once, and lowers to the back
half that exists today (`Source`, FunctionIR, `Source::compile`). Minus's note
(2026-10-31): there is a default setup, "abstract programming that can talk to
the system", and users can build others, such as a borrow-checked one that
hands the compiler extra proofs.

Read `docs/compilation-vision.md` first: it collects the settled principles
and the larger picture this note is one part of. There, a setup is one kind
of **language** (terms, meaning, judgment, compiler, one soundness theorem)
whose terms are reflected from ordinary function bodies; DSLs, restricted
dialects and hand-written instances are the other producers of `Compile(f)`,
and setups also publish **facts** (side-proofs such as `Unique` or `Writes`)
for the compiler's passes to find.

This note says what each of those words is, concretely enough that R5
(`runtime-fn-default-setup`) can be handed to a thread, and names what R5 must
verify before it builds (§12).

---

## 0. The proposal in one page

```heather
// Ordinary Heather, kerneltime maths. Spellings are illustrative throughout.
record WcState { lines: BitVec(64), words: BitVec(64), inside: Bool }

runtime fn wc_step(s: WcState, b: BitVec(8)) → WcState {
    let space = b.is_space();
    WcState(lines := s.lines.add(b.is_newline().word()),
            words := s.words.add((!space && !s.inside).word()),
            inside := space.not())
}
// `runtime` is a library generator, not a keyword (§9). After `wc_step` is
// elaborated as an ordinary fn, the generator publishes beside it:
//   wc_step::rt        : rt::Program       the body, reflected as data       (§3, §4)
//   wc_step::judged    : default().judge(wc_step::rt()) = Ok        by refl  (§5)
//   wc_step::reflects  : wc_step::rt().meaning(…) = wc_step         by refl  (§4.3)
//   instance Compile(wc_step)          the code and its agreement theorem (§6, §9.3)
```

1. **A setup is a record value** with a judgment, a lowering and one soundness
   theorem (§2). Every setup reads the same reflected language, `rt`, and
   setups differ in what they accept, what they prove and how they lower.
2. **Reflection is a Heather generator over the host interface** (§3). It
   reads the elaborated body through new host requests (a definition's body,
   λ and `match` arms in a view, shared subterms by identity), never through
   Rust and never through layer-m `match code`. It is untrusted.
3. **The reflection is tied to the function by one equation, checked by
   conversion**: the reflected program's meaning is the function (§4.3). That
   is the only per-function certificate. It is structural (an interpreter
   unfolding against a body it mirrors node for node), not an evaluation of
   FunctionIR, so it needs no case analysis and no loop induction.
4. **The lowering is proved correct once, over the fragment** (§6). This is
   route 2 of `in-language-certificate-emission`, and it replaces
   `compile-x86`'s per-function `_agrees` theorems, whose decided cases split
   over every comparison of a pass. The proof's cases already exist as
   `compile-x86`'s certificate templates and the general FunctionIR loop
   lemmas (§6.3 prices it).
5. **The compiler consumes a setup's evidence inside the setup's own lowering
   and theorem** (§6.2). The back half keeps one contract for every setup. A
   stricter setup is one whose lowering may do more (update in place, skip a
   copy) because its judgment proved it may.
6. **The default setup's first fragment (N1)** is first-order code over words
   of the ISA's widths, `Bool`, flat records and enums laid out as words, byte
   buffers, `match`, R3's loops and calls between runtime fns (§7, §8).
7. **`runtime fn` is a declaration prefix that names a generator**: `g fn f`
   runs the library generator `g` over the elaborated `f`;
   `runtime(owned) fn f` picks a setup (§9). A runtime fn may call only its
   setup's primitives and other runtime fns.
8. **The `Compile` class stays, and a setup is one way to produce its
   instances** (§9.3). `Compile(f)` is an operation-indexed class keyed on the
   function (`Monoid<A>(op)`'s mechanism): code plus its agreement with `f`.
   The `runtime` generator publishes `instance Compile(f)`; a hand-written
   instance (tuned FunctionIR and its proof) is accepted with no setup; a call
   finds its callee's code by instance search. `runtime-compile-opt-in` closes
   as superseded; `compile-typeclass-design` narrows to this.

---

## 1. What this builds on

**`compile-x86` today** (`crates/elab/src/function_ir_source/program.rs`,
`crates/cli/src/native/verified.rs`). An untrusted Rust reflector reads the
elaborated body of a `BitVec(64)` function with at most six parameters and
builds a FunctionIR program: literal constants, `add`/`sub`/`band`/`bor`/`bxor`,
calls to functions of the same fragment as `Call` regions, tail `match` on a
test, recursion on a fuel, and `decreases` recursion on a word's `toNat`, each
a `Loop`. The certificate is `program_eval(program, f, args) = f(args)`:

- by `refl` against the total evaluator when every `match` is on a comparison;
- through an *expansion* (the same decision tree in source operations) and
  `split_all; all_goals { refl }` when a test goes through `&&`, `||`, `!` or a
  Bool helper ("decided"), which is a case split over every comparison;
- by `loop_eval_agrees` / `loop_eval_agrees_measured` plus a per-loop pass
  proof (`_pass_cased`, `_pass_tree`, `_unfolds`, `_runs`) for loops.

Calls are proved against the callees' sources (`program_eval_sources`), so no
proof unfolds a callee. `compiled_returns` then carries the result through
`lower_program` to x86, proved once. This note keeps that shape and moves two
things: the reflector into Heather, and the per-function agreement into one
theorem.

**The host interface** (`docs/metaprogramming/host-elaboration-interface-design.md`). A
generator is a `Tac<List<Decl>>`, run by `generate g(args);` (§19), whose
declarations are checked and published together or not at all. A term reaches
Heather as a lazy, surface-level view with host-issued handles (§4). There is
no request yet for a definition's body, and `View` shows a `match` only as
`HMatch(scrut)` (no arms) and has no λ form (§3 below).

**The sequencing surface** (`docs/language/sequencing-surface-design.md`, decided, PR
#313). Layer 2 lowers in the elaborator, so a runtime fn's elaborated body
contains no mutation: `let mut` is SSA aliases, a statement `if` joins per
variable, a `for` is `O::foldl` (or `O::for_in` with an early exit) of a named
sibling step `f::step` over a state record `f::State`, and `while … decreases`
is a generated `decreases` function `f::run` (§5). Effects are layer 2 as well:
a capability is a `let mut` local and a `mut self` method returns the pair
(§8.2). §8.3 there assigns uniqueness to the setups, and §9 says the lowered
shapes are the setups' input.

**The back half.** `Source` (`lib/native/native_source.hthr`): statements over
words and buffers whose pure leaves are `StructuredRegion`s (FunctionIR:
`Dataflow`, `Sequence`, `Compose`, `Conditional`, `Call`, `Loop`), with a
function table for `Call`. `Source::compile` and its theorem
(`native_compile_correct.hthr`), `write-elf`'s ELF theorem, and
`lower_program`/`compiled_returns` for a pure program exported under the C ABI.
None of it changes here.

**`datarepr`** (`docs/native/datarepr-design.md`, v1 in `crates/elab/src/datarepr.rs`)
owns runtime representations of recursive spec inductives, and its §2.4 owns
the `Nat` narrowing. N1 needs neither: its data is flat (§7.2).

---

## 2. What a setup is

### 2.1 The record

```heather
// lib/native/runtime/runtime.hthr (spellings illustrative)
inductive Verdict { Ok, Refused(why: String, at: rt::Path) }

record Setup {
    name: String,
    // The judgment: decidable, an ordinary function over reflected code.
    judge: rt::Program → Verdict,
    // The lowering: into the back half. `None` only where `judge` said `Ok`
    // and a resource ran out (a width, a port count), never silently.
    lower: rt::Program → Option<rt::Code>,
    // Proved once. Where the judgment accepts and the lowering produces code,
    // the code means what the reflected program means.
    sound: (p: rt::Program) → judge(p) = Ok → (c: rt::Code) → lower(p) = Some(c) → c.Agrees(p),
}
```

- **`judge`** returns reasons, not a `Bool`: every refusal names what it
  refuses and where (`docs/test-value-audit.md` §5), and `at` is a path into
  the reflected program that the generator maps back to a source span (§5.2).
  The soundness hypothesis is `= Ok`, which the kernel checks by evaluation.
- **`rt::Code`** is what the back half takes: a FunctionIR program (a
  `List<Function>` and an entry) for pure code, and a `Source` once N3 adds
  effects. `Agrees` is stated per kind (§6.1).
- **One reflected language for every setup** (decision 3, §14). The judgment
  and the lowering are where setups differ. A setup that wants more structure
  (lifetimes, say) adds annotations the generator reads *from the same body*,
  or a judgment that infers them; it does not get its own AST. This is what
  lets setups compose (§11) and keeps one reflector.

### 2.2 What `runtime fn f` publishes

For `runtime fn f` under setup `s` (the default unless named), after `f` is
elaborated as an ordinary `fn`, the generator publishes one group (all or
none, as `generate` does today):

| declaration | statement | proof |
|---|---|---|
| `f::rt()` | `rt::Program`: `f`, and the runtime fns it calls by reference (§9.2) | definition (data) |
| `f::judged` | `s.judge(f::rt()) = Ok` | `refl` (kernel evaluation) |
| `f::reflects` | `(xs…) → f::rt().meaning(callees…)(xs…) = f(xs…)` | `refl` (conversion, §4.3) |
| `f::code()` | `rt::Code` | `s.lower(f::rt())` unfolded, or evaluated by the generator and pinned by `refl` |
| `instance Compile(f)` | `f::code()` and `agrees : (xs…) → f::code().run(encode(xs…)) = encode(f(xs…))`, callees answered by their own `Compile` instances | `s.sound(…)` rewritten by `f::reflects` |

`Compile(f)` is the one thing every consumer reads: a runtime fn calling `f`,
the builder's helper form while it exists, `compile-x86`, and N3's program
entry. Its agreement theorem mentions `f` itself, so no consumer ever sees
`rt`.

---

## 3. Reflection: from an elaborated body to `rt`

### 3.1 Where it runs

The reflector is a Heather function `rt::reflect(g: GlobalRef) →
Tac<rt::Program>`, run inside the `runtime` generator. It is untrusted: a
wrong reflection fails `f::reflects` (the kernel refuses the conversion), and
the generator then reports "reflection disagrees with `f`", a bug in the
reflector, never a wrong program.

The two alternatives, rejected:

- **Extend the Rust reflector.** Cheapest now, and it keeps the fragment's
  definition in Rust, which the roadmap's "logic in Heather, not Rust" and
  `function-ir-source-denotation-after-b2`'s option 2 both argue against.
  It stays as `compile-x86`'s producer until R5 retires it (§10).
- **Layer-m `match code` over the boxed body** (certgen's route, deleted in
  B2). Variables are opaque at layer v (`code-variable-analysis-api`), so
  every variable needs a marker pass in Rust, and the fragment's walkers cost a
  52-branch recursor each. The host view already solves both: locals are
  host-issued refs, and a view is one layer at a time.

### 3.2 What the host must add

`View` was built for tactics, which read goals and never a definition's code.
A reflector needs (issue `runtime-body-reflection-requests`):

1. **`Body(g: GlobalRef) → Checked<Handle>`**: the elaborated value of a
   definition. Refused for a theorem, an axiom, a constructor or anything
   with no body. An `interface fn` (§6.3 of the proposal) is *not* refused:
   boxing is intensional analysis, not conversion in a proof.
2. **λ in a view**: `HLam(dom: Handle)`, opened by `Open` as a function
   type's binder is today, so a body's parameters become host refs.
3. **`match` with its arms**: `HCases(scrut, motive, arms)` where each arm is
   the constructor, its fields opened as locals, and the arm's body, the way
   `Cases` already presents a split goal. Equation binders (`match h: c`)
   appear as a local whose type is a proposition, which the reflector erases
   (§3.3).
4. **Sharing by identity.** A block's `let` is an alias, not a binder
   (`docs/language/let-and-blocks-design.md` §4.4): the kernel term has no `let`, only
   a shared subterm. A reflector that walks a tree re-reads every shared node
   at every use, which is exponential over an SSA chain. So the host must
   answer the *same handle* for the same shared subterm within a run (or a
   `Same(a, b)` request), and the reflector memoises on handles, building a
   DAG whose shared nodes become `rt` lets. The Rust reflector does this
   today (`examples/x86-native/sharing.hthr`).
5. **One request per node is the cost.** Evaluating the generator between
   requests dominates a tactic's cost (§8 of the host design), and a 2,000-node
   lexer body would be 2,000 round trips. If R5 measures that as the
   bottleneck, a bulk `Reflect(h)` answers a whole tree of heads at once with
   shared nodes numbered. The protocol does not change, only the batching.

### 3.3 What reflection keeps and drops

- **Types.** Every reflected node carries its `rt::Ty` (§4.1), read from the
  host's `Infer` and classified by viewing the type. A type with no `rt` code
  is a refusal naming the type ("`List<Nat>` has no runtime layout under the
  default setup").
- **Proofs and types are erased.** A subterm whose type is a proposition (an
  equation binder, a `decreases` obligation, a `Fin` bound) or a universe is
  not runtime data. The reflector drops it, and the meaning (§4) does not need
  it, because the pin is proved against `f` by conversion and propositions
  are irrelevant to what `f` returns. Where `f`'s result depends on a proof
  computationally (a `match` on an equality), the reflector refuses.

  *As built (2026-11-24, `issues/runtime-erased-parameters.md`):* a
  parameter is erased wherever it stands when its type is a proposition
  (two locals of it convert, so a squash `∥P∥` is one) or `Erased<A>`
  (data the meaning reads and the code does not carry,
  `lib/std/core/erased.hthr`). The reflector binds it to no variable, so a
  use as data is refused by name; a call's erased arguments are dropped at
  any position. Where the code is the reflection written out (a laid
  record's function, a `Bytes(n)`'s), the published theorem takes a local
  for each erased parameter where the function does and the pin is the
  same conversion at those locals, so it holds at every value of them. A
  plain function and a span writer that take one are compiled the same
  way, from the reflection written out (§16.22,
  `issues/runtime-erased-pure-shadow.md`). A field of a record is erased by the
  same test, and a proposition is read by its form as well as by
  irrelevance (an equation, a record of facts): a record of one laid field
  and erased ones is compiled as its laid field (§16.24,
  `issues/runtime-record-erased-fields.md`).
- **Names.** Globals the setup knows are primitives (§7.1) become `Prim`
  nodes. Runtime fns become `Call`s (§9.2). Any other global is a refusal
  ("`Nat::max` is an ordinary fn: mark it `runtime fn`, or the default setup
  has no primitive for it").

---

## 4. The reflected language `rt` and its meaning

### 4.1 The data

```heather
// lib/native/runtime/rt.hthr (illustrative)
inductive Ty {
    Word(width: Nat),             // BitVec(w), w a width the ISA model has
    Bit,                          // Bool
    Rec(fields: List<Ty>),        // a flat record: its kernel lowering (§12 V2)
    Enum(ctors: List<List<Ty>>),  // a flat enum: constructors' fields
    Bytes(capacity: Nat),         // List<BitVec(8)> of length ≤ capacity, held in a buffer
}
inductive Tm {
    Var(i: Nat),                                   // a parameter or a `Let`
    Lit(t: Ty, n: Nat),
    Prim(op: Op, args: List<Tm>),                  // a setup primitive (§7.1)
    Let(t: Ty, e: Tm, body: Tm),                   // a shared subterm (§3.2 item 4)
    If(c: Tm, yes: Tm, no: Tm),
    Case(t: Ty, scrut: Tm, arms: List<Tm>),        // an arm binds its constructor's fields
    Make(t: Ty, args: List<Tm>), Field(t: Ty, i: Nat, of: Tm),
    Call(fn: Nat, args: List<Tm>),                 // a runtime fn, by index into the program
    Fold(over: Tm, init: Tm, step: Nat),           // `foldl` of a named step (R3)
    ForIn(over: Tm, init: Tm, step: Nat),          // `for_in`: early exit (R3)
    Measured(fn: Nat, args: List<Tm>),            // a `decreases` fn's recursion (R3b, compile-x86 today)
}
record Fun { params: List<Ty>, result: Ty, body: Tm }
record Program { funs: List<Fun>, entry: Nat }
```

*As built (§16): operands are variables (A-normal form), records are
`Named(i)` codes read from a table, `match h:` is its own node `IfEq`, and
there is no `Measured` node. The file is `lib/native/runtime/rt.hthr`.*

The constructors mirror the elaborated forms node for node, including the
recursion shapes R3 emits. Nothing in `rt` is a FunctionIR concept (ports,
valuations, bounds): those belong to the lowering. That is what makes the
reflection checkable by conversion and the lowering provable once.

### 4.2 The meaning

`Ty::sem : Ty → Type` is a large elimination (`Word(w) ↦ BitVec(w)`,
`Bit ↦ Bool`, `Rec(fs) ↦` the product the record type lowers to,
`Bytes(c) ↦ List<BitVec(8)>`). `Program::meaning` gives each function the
Heather function of its signature, with calls answered by a table of meanings
(as `program_eval_sources` answers calls by the callees' sources). The
interpreter is **type-directed**: it is defined by recursion on the node with
the expected `Ty` in hand, and every place where two types must agree (a
variable's type, a call's result) is decided on *closed* type codes. Over a
concrete program every such decision computes to `refl` and every cast
vanishes, so only the arguments are neutral. That is the property §4.3 needs
and the first thing §12 verifies.

The alternative, an untyped value domain with a `decode` at the end, fails
exactly at branches: `decode(match c { True => W(x), False => W(y) })` is not
`match c { True => x, False => y }` without a commuting conversion. An
intrinsically typed family `Tm(Γ, τ)` would avoid casts, but its indices are
computed (`Var(i) : Tm(Γ, Γ[i])`), which route-1 indexed families refuse
(`docs/inductives/inductive-indexed-lowering.md` §8).

### 4.3 The pin: `f::reflects` by conversion

`f::rt().meaning(callees)(xs…) = f(xs…)` at neutral `xs`. The left side
unfolds the interpreter once per `rt` node and lands, node for node, on the
term the elaborator built for `f`: `Prim(add)` on `BitVec::add`, `If` on the
`Bool` eliminator, `Fold(over, init, k)` on `over.foldl(f::step, init)` where
`k`'s meaning is `f::step` (answered from the table, so `f::step` is not
unfolded), `Measured` on `f::rec` at its bound (as `loop_eval_agrees_measured`
states it today). It is the round-trip pin that
`issues/elabcode-abstraction-layer.md` described ("reify(reflect(c)) = c at
any concrete instance is refl, free, today"), stated against the function
instead of against code.

Two things this pin does not do that `_agrees` does today. It never evaluates
FunctionIR, so it carries no valuations. And it never case-splits, because
`a && b` reflects as `Prim(and, [a, b])` whose meaning is `Bool::and`, the very
function the elaborator applied. The tree of `Conditional`s that `&&` lowers
to is the lowering's business, proved once.

The cost is linear in `f`'s DAG: the kernel's conversion shares as the terms
do. It is not free (the interpreter's unfolding is a constant factor per
node), and R5 records its shape against `_agrees` on the same examples.

---

## 5. The judgment

### 5.1 The default setup's judgment

"Is in the fragment", decided over `rt::Program`, in Heather:

- every `Ty` is one the setup lays out (§7.2), at a width the target has;
- every `Prim` is in the setup's primitive table at its types;
- every `Call` names a function of the program, with matching arity and types
  (the reflector built them, but the judgment does not trust it);
- loops are the shapes §7.4 lowers;
- the program's call graph is acyclic except through `Measured` (a recursive
  call that is not a loop is N2's, `native-compiled-procedures`);
- in N3, capability linearity (§8.3 of the sequencing design): each version
  of a capability is used exactly once and never stored in a record, a
  closure or a buffer.

Most of these the reflector already refused with a better message. The
judgment repeats them because `sound` may assume only what `judge` checked.

### 5.2 Where refusals point

The generator runs the judgment twice: once in the elaborator, to report a
refusal at the source span of the offending node (it keeps a side table from
`rt` paths to the handles it reflected, and handles keep their provenance,
host design §4.3), and once in the kernel, as `f::judged`'s `refl`. A refusal
reads "`wc_step` cannot be a runtime fn under the default setup: `Nat::max` is
an ordinary fn …" at the call, with the setup named.

---

## 6. Soundness once, and the evidence

### 6.1 What `Agrees` states

For pure code (N1): `c.Agrees(p)` is, for every entry argument tuple, that
the FunctionIR program `c` evaluates on the arguments' encoding to the
encoding of `p.meaning(…)` on them, with callees answered by their own
`Compile` instances. `encode_τ : τ.sem → List<BitVec(w)>` is the layout of §7.2.
Composed with `f::reflects`, it is the statement `Compile(f)`'s `agrees` field holds:
`f::code().run(encode(xs)) = encode(f(xs))`. Downstream, `compiled_returns`
carries that to x86 for an export, and a `Compute` leaf's region meaning
carries it into a `Source`.

For effectful code (N3) it becomes a tree statement:
`Implements(c.denote(args), p.tree(args))`, where `p.tree` reads capability
operations as events. That statement belongs to R6
(`effects-uniqueness-surface`), which owns the denotation agreement
(`ITree::run_state_bind`); this note fixes only that the setup's `sound` is
where it is proved, once.

### 6.2 How the compiler consumes a setup's evidence

Inside the setup. A setup's judgment establishes facts about the reflected
program; its lowering is written to *use* them (an in-place buffer update
where the judgment proved the old version dead, no copy of a record the
judgment proved unshared); and its `sound` is proved under the hypothesis
`judge(p) = Ok`, so the facts are discharged once, in the setup's proof, and
never per program. The back half sees ordinary FunctionIR and `Source` with
one contract (`Source::compile`'s theorem) for every setup.

The alternative, passing facts into the back half (a `Source` annotated "this
buffer is unaliased"), is deferred to the round that needs it: register
allocation across N2 calls is the likely first customer, and then the back
half checks the annotation or the setup proves it, case by case. Nothing in
N1 needs it.

### 6.3 What the once-proof costs (route 2, priced)

`default().sound` is an induction over `Tm` under a lowering invariant: an
environment from `rt` variables to FunctionIR ports, fresh ids above every
written port, and the valuation agreeing with the encoded meaning on every
port in the environment. Its pieces, and where each already exists:

| case | lowers to | the lemma it needs | exists today as |
|---|---|---|---|
| `Lit`, `Prim` on words and bits | `Dataflow` nodes | each `Node`'s evaluation is its `BitVec` operation | FunctionIR's node equations (`function_ir_eval.hthr`) |
| `Let`, sequencing | `Sequence`/`Compose` | evaluation composes; a region writes only fresh ports | `region_extends`-style frame lemmas (back half), and `compile-x86`'s per-function templates |
| `If`, `Case` on a bit or enum tag | `Conditional` | `Conditional` evaluates the chosen branch | used by every decided `_agrees` |
| `&&`, `\|\|`, `!`, Bool helpers | trees of `Conditional` | the tree decides the connective | today a per-function `split_all`, here one lemma per connective |
| `Make`, `Field` | ports per field (§7.2) | layout lemmas: `encode` of a record is its fields' encodings | new, small |
| `Call` | `Call` region | callee's `Compile` agreement | `program_eval_sources` |
| `Fold`, `ForIn` over `Bytes` or a range | `Loop` with `BufferLoad` | `loop_eval_agrees` instantiated at the step's meaning | `function_ir_compile::loop_eval_agrees` |
| `Measured` | `Loop` of at most the measure | `loop_eval_agrees_measured` | the same file |

So the once-proof is new in its invariant and its record layout lemmas, and
old in every per-construct case: those are `compile-x86`'s templates with the
closed instance replaced by a quantifier. The shape is one case per construct
plus one frame lemma family, and adding a construct adds one case. Per
program, the kernel does no proof at all, only `f::judged` (evaluation, linear
in the program), `f::reflects` (conversion, linear) and, at `write-elf`, the
compile it already evaluates.

What that buys over today: the decided route's `split_all` is a case split
over the comparisons of a pass, exponential in their number, and each loop
regenerates its pass proof. Both disappear. This is the scaling risk
proposal §9 named.

**The lifecycle, if a construct is not proved yet.** A setup may accept a
construct its `sound` does not cover yet by publishing, for that function,
today's certifying certificate (`_agrees` against the lowered code) instead of
citing `sound`. That keeps the trust boundary where it is (every output is
kernel-checked) and only moves cost: experimental constructs live certifying,
stabilized ones join the induction (`in-language-certificate-emission`'s
"lifecycle, not a fork"). Decision 1 (§14) is whether N1 starts verified or
certifying.

---

## 7. The default setup's lowering (N1)

### 7.1 Primitives

A table from globals to `rt::Op`, each with its FunctionIR node and its case of
`sound`: `BitVec::add`/`sub`/`band`/`bor`/`bxor`, shifts, `eq_bit`,
`unsigned_lt_bit`, `signed_lt_bit` (FunctionIR's nodes today), `Bool::and`,
`or`, `not`, `Bool::word`, `zero_extend`/`truncate` between widths, and the
byte reads and writes of a `Bytes` value at a word index (`rt`'s `Get` and
`Set`, meaning `List::byte_at` and `List::with_byte`, landed with the
`Unique` fact; a write is in place where `lib/lang/facts/write_facts.hthr`'s
plan carries `Unique`, `docs/native/facts-on-demand-design.md` §7). Multiplication,
division and remainder have no FunctionIR node yet; the decimal formatter
needs them or a loop, so `function-ir-alu-core` gains them as N1's first
back-half addition. The table is a library value, so a later setup (or P3's
lemma registries) adds a primitive by registering an op with its lemma, not by
editing the reflector.

### 7.2 Layout: flat data as words

| `rt::Ty` | encoding | |
|---|---|---|
| `Word(w)` | one port of width `w` | widths the ISA model has |
| `Bit` | one port of width 1 | |
| `Rec(fs)` | the fields' encodings, concatenated | scalar replacement: a record is never in memory in N1 |
| `Enum(cs)` | a tag port, then the widest constructor's fields | payload-free enums are the tag alone |
| `Bytes(c)` | a `Source` buffer of capacity `c` and a length word | the buffer's bytes are the list (`Env::buffer`) |

Records and enums are *values*, so a `WcState` is three ports and not a set of
word ids the program names. This is the setup's own layout, not `datarepr`:
flat data needs no abstraction function, its encoding is a bijection on its
image, and the layout lemmas are refl-shaped. `datarepr` enters with N4, for
recursive data.

`Nat` is not in N1's table (decision 6, §14). It is accepted only where a
bound is structural: a literal, a `Bytes` length or index (bounded by the
capacity), and a loop's count. Checked `Nat` arithmetic with overflow as a
trap exit needs an exit, which arrives with N3's `Source` statements; it is
filed as `runtime-nat-checked-arithmetic`.

### 7.3 Calls

A `Call` lowers to FunctionIR's `Call` region against the program's function
table, as `compile-x86` lowers calls today, so a callee's code is emitted once
per program, not once per call site. FunctionIR's `Call` takes and returns
64-bit words, one result: a record argument or result needs several, so
`function-ir-multi-word-calls` widens it (or, until then, the lowering inlines
a callee whose signature is not all single words, which `sound` covers by a
substitution lemma). Frames on the process stack and a register convention are
N2's (`native-compiled-procedures`), and they change the back half, not this.

### 7.4 Loops

R3's shapes, which are the ones the native compiler already verifies
(sequencing design §9):

- `over.foldl(f::step, init)` over `Bytes` or a range `List::range_from(a, n)`:
  a `Loop` of at most the length's passes, the state the step's encoded state,
  the element a `BufferLoad` (or the counter). `f::step` is itself a runtime fn
  of the program, reflected and proved like any other.
- `over.for_in(f::step, init)`: the same, with `ForStep`'s tag as the exit bit.
- `f::run` from `while … decreases` and any `decreases` fn on a word's
  `toNat`: `Measured`, a `Loop` bounded by the measure, as `compile-x86` does
  (`loop_eval_agrees_measured`).
- Fuel recursion (`while … fuel`): a `Loop` bounded by the fuel.

A recursion of any other shape is refused under N1 with "a recursive call
that is not a loop needs procedures (N2)".

---

## 8. The default setup beyond N1

Recorded so N1's shapes do not paint N2–N4 into a corner, not designed here.

- **N2 (procedures).** A recursive call that is not a loop becomes a call of a
  compiled procedure with a frame. `rt` already has `Call`; what changes is
  that the judgment admits cycles in the call graph and `sound` gains the
  procedure-contract case, proved once (`native-procedure-contracts`).
- **N3 (effects).** A capability is a `let mut` local and its methods `mut
  self` (sequencing design §8.2), so `rt` gains capability types and an
  `Invoke(op, cap, args)` node whose meaning is the world-threading function.
  `rt::Code` becomes a `Source`: runs of pure statements become `Compute`
  leaves through N1's lowering, `Invoke`s become `Invoke` statements, and
  loops containing `Invoke`s become `Repeat`. The judgment adds capability
  linearity. Entry: `runtime fn main(io: Io, args: Args) → Exit` publishes a
  `Source`, and `write-elf` compiles it as it compiles a builder tool today.
- **N4 (heap).** `Ty` gains a datarepr-backed constructor (`Repr(spec, repr)`),
  laid out as an arena cell index, its meaning the spec type through `abs`.
  Arena exhaustion is a defined exit, like the `Nat` trap.

---

## 9. The marker

### 9.1 `runtime fn f` is a generator prefix

`runtime` is not a keyword. The parser reads an item of the form
`IDENT fn …` or `IDENT(args) fn …` as a **generator-prefixed declaration**:
the `fn` is elaborated and published as written, then the generator that
`IDENT` resolves to (an ordinary library function returning
`Tac<List<Decl>>`) runs with the new function's `GlobalRef` and `args`, and its
group is published beside it, or the whole item is refused with the
generator's error. `runtime fn f` is the default setup; `runtime(owned) fn f`
passes a `Setup` value. An identifier before `fn` is not otherwise a valid
item, and the existing modifier keywords (`meta fn`) are matched first, so an
unknown prefix is "`runtme` is not a generator in scope".

Built 2026-11-01 (`docs/metaprogramming/value-definitions-design.md` §3), with one change:
the generator receives the declaration's **name**, a `String`, in front of the
written arguments (`runtime("f", setup)`), and calls `lookup` for its
`GlobalRef`, since a `GlobalRef` is issued by a run and none exists before
it starts.

This is the first syntax-carrying form of `scoped-declaration-generators`:
the generator receives an already elaborated declaration, the case that issue
distinguishes from lowering syntax first. Alternatives: `generate
runtime(f);` after the fn (works with no parser change today, but separates
the marker from the function it marks), and an attribute form (`@[runtime]`),
which Heather has no other use for yet. Issue `declaration-prefix-generators`.

### 9.2 Callees

A runtime fn calls only its setup's primitives and other runtime fns
(decision 5, §14). Ordinary helpers are refused with the reason, and the fix
is to mark them. That is Minus's model taken literally ("not every function
is compiled"): a helper crossing to the machine is a decision someone wrote
down, and nothing is compiled because something else happened to call it.
The alternative, reflecting an ordinary helper through and inlining it,
silently compiles mathematics and makes a library edit change what runs.

A `Call` in `f::rt()` names its callee, and the generator finds the
callee's code by instance search for `Compile(g)`, so a callee is compiled
once, in its own declaration (or by hand, §9.3), and `f`'s certificate cites
its agreement. Changing how `g` is compiled (another setup, a hand instance)
changes no caller. The agreement statement is the same for every instance,
whoever produced it, which is what lets a caller's `sound` cite a callee
compiled under another setup; a setup that needs more from its callees
(ownership's non-aliasing) asks for a stronger class, a question for R12.

### 9.3 The `Compile` class: what stays, what changes

The first draft of this note made `Compiled(f)` a plain record and closed
`compile-typeclass-design`. Minus asked about the class (2026-10-31), and
keeping it is better: a record has the class's content (code plus its
agreement with `f`) but loses two things only a class gives.

```heather
// an operation-indexed class, keyed on a function value (docs/language/classes/operation-indexed-classes-design.md)
class Compile<F>(f: F) { code: rt::Code, agrees: code.Agrees(f) }

runtime fn step(…) → … { … }
// the generator publishes:  instance Compile(step) := default().compiled(step::rt(), step::judged, step::reflects)

instance Compile(fast_hash) := Compile(code := tuned_ir(), agrees := tuned_ir_agrees)   // by hand, no setup
```

- **Hand-written instances.** `runtime-compile-opt-in` decided that a valid
  hand-written instance is accepted without the marker. A setup is then one
  way to produce instances, not the only one: hand-tuned FunctionIR for a hot
  function, with its proof, is used by every caller.
- **Resolution.** A call finds its callee's code by instance search (§9.2),
  instead of a callee list fixed at reflection.

| the old issue's item | here |
|---|---|
| a function runs only with a checked instance or an explicit marker (`runtime-compile-opt-in`, 2026-09-07) | kept: the marker is §9.1, which publishes the instance |
| instances keyed on syntax, so refactoring invalidates them | kept: the generator re-runs whenever `f`'s module re-elaborates, `f::reflects` is checked against the current `f`, and a hand instance whose proof no longer checks is refused |
| coherence | one instance per function; the setup is the instance's content, not its key. Two setups for one `f` need a named or scoped instance, which operation-indexed classes already allow |
| resolution-from-main over the call graph | instance search at each `Call` |
| target indexing (`Compile[Cpu]`) | struck already (2026-08-07): the target is the back half's |
| `CallCtx`-parametric specialization, generic code (`where Compile(A::add)`) | stays open on `compile-typeclass-design`; not needed for N1 |
| `derive_runtime_fn` | the `runtime` prefix |

So `runtime-compile-opt-in` closes as superseded, its open acceptance items
(unmarked rejection, hand-instance success, `examples/x86-native/mix.hthr`
opting in) moving to `runtime-fn-default-setup`, and
`compile-typeclass-design` narrows to the class above plus its open items.

---

## 10. The builder and `compile-x86` on the way

- **Landed (2026-10-31).** `native-build-reflected-helpers` and
  `native-build-loop-regions` closed: the builder has `Calc` regions, and
  `heather reflect <file> <fn>` writes a word function's FunctionIR program
  with `<fn>_native_agrees` as a checked module, which a tool calls through a
  FunctionIR `Call` (compiling once `native-compiled-procedures` lands). In
  R5, `heather reflect` is what the Heather generator replaces: the tool-side
  form (`program(…)`, `call(k, args, r)`) stays, and the program it names
  comes from a `Compile(f)` instance instead of the Rust reflector. The
  `Calc` forms become unnecessary for code a runtime fn can express.
- **R5 (N1).** The Heather generator replaces the Rust reflector.
  `compile-x86 file f` requires a `Compile(f)` instance (from `runtime fn f` or by hand), and runs
  the existing `lower_program`/`compiled_returns` chain with that instance's
  agreement where `_agrees` was. The `examples/x86-native` files gain the
  prefix. `crates/elab/src/function_ir_source/` is deleted once every example
  passes through the generator.
- **R6 (N3).** Tools become `runtime fn main(…)`, and the builder versions are
  deleted (R6's "done when"). The lowering emits `Source` directly, never
  through the builder: the builder's HOAS continuation style is a writing
  surface, and a lowering that is proved once wants a first-order target.

---

## 11. Does the record fit a second setup?

Checked against the two candidates so that the record is not shaped by the
default setup alone.

**Ownership (R12).** After R3, a runtime fn's body has no mutation: `xs[i] :=
v` on a `let mut` buffer is `let xs2 = xs1.set(i, v)`. So Rust-style
ownership over `rt` is a *uniqueness* judgment over SSA versions: `xs1` is not
used after the `set` that consumes it, no version is both stored and used,
borrows are uses that do not consume. The lowering then writes the buffer in
place where the default lowering copies, and `sound` uses uniqueness to show
the old version unobservable. All of it fits the record: same `rt`, a stricter
`judge`, a different `lower`, its own `sound`. Its judgment can be written as
`default().judge(p) = Ok ∧ owned(p) = Ok`, and its `sound` can reuse the
default's cases for everything it lowers the same way, which is the
composition `scoped-declaration-generators` asks for ("a generator may return
evidence consumed by another") in its simplest form.

The judgment's first form is built: `Program::owned` in
`lib/lang/facts/unique.hthr` is the uniqueness check over `rt` writes, with
parameters owned and calls as moves, and `Unique::of_owned` reads each
write's fact off its verdict (`docs/native/facts-on-demand-design.md` §7). What
remains for R12 is the surface (borrows a user writes) and the lowering's
`sound`.

**Constant time.** Judgment: no `If`, `Case`, loop bound or buffer index
depends on a parameter marked secret (a marked parameter is a generator
argument, `runtime(constant_time(secret := [k])) fn`). Lowering: the default
one. `sound`: the default agreement plus the leakage contract of
`docs/surveys/constant-time-survey.md`, stated over the lowered program's trace. Same
record; `Agrees` grows a second conjunct. Nothing in N1 blocks it.

---

## 12. Verification first (R5 opens with these; stop and report if one refutes the plan)

- **V1. The pin by conversion, straight-line and branching.**
  `examples/x86-native/branches.hthr`, `calls.hthr` and `sharing.hthr`, reflected
  by hand into `rt` and pinned by `refl`; including a `&&` test, to confirm
  the type-directed interpreter's casts compute away at closed type codes and
  that `Prim(and)` lands on `Bool::and` with no split.
- **V2. Records.** A `WcState`-shaped record through `Make`/`Field`: does
  `Rec(fs).sem` convert to the record type's kernel lowering, so the pin is
  `refl`, or does it need an `encode`/`decode` round trip (record η)?
- **V3. Loops.** A `foldl` of a named step and a `decreases` word recursion:
  the pin by `refl` with the step answered from the meaning table, and
  `Measured` against `f::rec` at its bound.
- **V4. Erasure.** A `match h:` convoy and a `Fin`-bounded index: the erased
  `rt` still pins.
- **V5. Host reflection.** `Body`, λ and arm views, and handle identity on a
  shared subterm, prototyped far enough to reflect V1–V4's examples from the
  real elaborated terms.
- **V6. One `sound` case end to end.** The `Prim(add)` and `If` cases of
  `default().sound`, to fix the lowering invariant before the rest is
  written.

If V1–V3 show the pin cannot be conversion for some construct, that construct
starts certifying (§6.3's lifecycle) and the note is corrected.

*Results (R5a, 2026-11-01; `lib/_tests/native/runtime/rt_tests.hthr`):* V1,
V2, V4 and V5 hold, every pin by `refl`; V3 holds for `foldl` and, for
`decreases`, up to the generated unfolding equation (§16.3). V6 moves to R5b,
where the lowering it fixes the invariant of is designed.

*Results (R5b, 2026-11-01; `lib/_tests/native/runtime/rt_lower_tests.hthr`):*
V6 holds. The `Add` and `If` cases (with variables and `Let`, which every
program has) are proved once by induction over `Tm` (`Tm::lower_sound`,
§16.5). V3's measured pin now reaches the function, because `count_down_unfold`
exists (§16.3).

---

## 13. Rounds and issues

R5 (`runtime-fn-default-setup`) is too large for one thread. Its slices, each
an issue:

| slice | issue | scope | done when |
|---|---|---|---|
| R5a | `runtime-body-reflection-requests` | §3.2's host requests | V5; the reflector reads `examples/x86-native`'s bodies |
| R5a | `runtime-fn-reflected-language` | `rt`, `Ty::sem`, `Program::meaning`, V1–V4 | the pins of V1–V4 by `refl` |
| R5b | `runtime-default-setup-soundness` | `Setup`, the default judgment and lowering, `sound` | `default().sound` proved for §7's N1 constructs |
| R5c | `declaration-prefix-generators` | §9.1's syntax | `runtime fn f` publishes `instance Compile(f)`; unknown prefixes refused by name |
| R5d | `runtime-fn-default-setup` (narrowed) | the generator, `compile-x86` on it, the Rust reflector deleted, a tool using runtime fn helpers | its existing "done when" |
| back half | `function-ir-alu-core` (log), `function-ir-multi-word-calls` | `Mul`/`UDiv`/`URem` nodes; multi-word call arguments and results | each issue's own |
| N3 | `runtime-nat-checked-arithmetic` | §7.2's `Nat` trap | when decision 6 is taken |

R5a's two issues run in parallel; R5b needs R5a's `rt`; R5c is independent of
both. R1's R3 (`pure-imperative-statements`) is not a prerequisite for R5a–c:
until it lands the examples are written with `match` and recursion, and its
named steps are what R5d's tool round then consumes.

---

## 14. Decisions for Minus

1. **Certificate route.** The lowering proved once, plus one reflection pin
   per function by conversion (§4.3, §6.3). Alternative: keep today's
   per-function `_agrees` against the lowered FunctionIR (certifying), and
   prove the lowering later. *Recommended: verified from the start for N1's
   constructs, since their proof cases exist as `compile-x86`'s templates;
   the certifying route stays available per construct (the lifecycle).*
2. **Where reflection runs.** A Heather generator over new host requests
   (§3). Alternatives: extend the Rust reflector; layer-m `match code`.
   *Recommended: the host requests.*
3. **One reflected language for every setup** (§2.1), setups differing in
   judgment, lowering and theorem. Alternative: each setup brings its own AST
   and reflector. *Recommended: one `rt`.*
4. **The marker's spelling** (§9.1): `runtime fn f` as a generator prefix that
   resolves `runtime` in scope, `runtime(s) fn f` for a setup. Alternatives:
   `generate runtime(f);` after the fn, or `@[runtime] fn f`.
   *Recommended: the prefix.*
5. **Callees** (§9.2): only primitives and other runtime fns, ordinary helpers
   refused with "mark it `runtime fn`". Alternative: reflect ordinary helpers
   through and inline them. *Recommended: explicit.*
6. **`Nat` at run time** (§7.2): N1 accepts `Nat` only where it is
   structurally bounded (literals, lengths, indices, counts), and checked
   arithmetic with overflow as a trap exit comes with N3's exits.
   Alternatives: no `Nat` at all (words only); or checked arithmetic now, with
   a "trapped" bit in every pure result. *Recommended: bounded now, trap with
   N3.*

Made without asking (say if wrong): flat records and enums are the setup's own
scalar layout, not `datarepr` (§7.2); a setup's evidence is consumed in its
own lowering and theorem, the back half keeping one contract (§6.2); the
lowering emits `Source` directly, never through the builder (§10);
`runtime-compile-opt-in` closes as superseded (§9.3).

---

## 15. Risks

- **The type-directed interpreter may not reduce cleanly** (V1–V2). If casts
  at closed type codes do not compute to nothing under the kernel's `J`, the
  pin needs a generated proof per cast. Fallback: a per-signature interpreter
  generated beside each runtime fn (no casts, one more generated declaration),
  which keeps the pin by `refl`.
- **Reflection cost on large bodies.** One host round trip per node (§3.2
  item 5). The lexer (R7) is the first large body; R5 records the shape, and
  bulk reflection is the fallback.
- **The once-proof's invariant.** Fresh ports, environment and valuation
  agreement is the bulk of `sound`, as the frame lemmas were the bulk of
  `Source::compile`'s theorem. V6 fixes it on two cases before the rest is
  written.
- **R3's shapes may move.** The `rt` loop nodes mirror the sequencing
  design's §5 lowering. If R3 changes a shape, `rt` follows; the pin catches
  any mismatch as a refused conversion, not as a wrong program.

---

## 16. What R5a found (2026-11-01)

R5a built `lib/native/runtime/rt.hthr` (the language and its meaning),
`lib/native/runtime/rt_reflect.hthr` (the reflector) and the host requests
(`crates/elab/src/host.rs`, `lib/std/tactic/tactic.hthr`). Four things
differ from §3.2 and §4.1, each forced by something the kernel or the
elaborator does.

### 16.1 The meaning is typed by synthesis, and the casts vanish

`Tm::ty(w, Γ)` computes a node's code; `Tm::sem(w)(Γ, env)` lives at that
code's semantics. Variables need no cast (their code is the context's);
casts sit only where two codes must agree (an operand at a primitive's
parameter, the second branch at the first's, an argument at a callee's
parameter) and go along `Ty::equation`, data that evaluates to `refl` at two
closed codes. So §15's first risk did not materialise: no per-signature
interpreter is needed. The pin is `refl` for straight-line code, calls,
connectives, records, `foldl` and convoys, and a wrong reflection is refused
(`leaf_misreflects`).

### 16.2 A-normal form, and records by name

- **Operands are variables.** `Prim`, `Call`, `Make`, `Field`, `Fold` and
  `If`'s scrutinee name de Bruijn indices; every intermediate value is a
  `Let`. `Tm` then has no `List<Tm>` field, which the kernel route does not
  lower yet (`nested-inductives-container-fields`), and a value read twice is
  one `Let`, which is what the lowering wants anyway (a port).
- **Records are `Named(i)`.** A record type lowers to a Σ spine behind a
  nominal `sEq` tag that no surface term spells
  (`docs/inductives/inductive-tier0-lowering.md` §3.3), so a structural `Rec(fs)` code
  cannot mean the record type. The meaning instead takes a table of
  `RecInfo { T, fields, mk, get }`, as it takes a table of callee meanings,
  and `Make`/`Field` go through `mk`/`get`; at a concrete table both reduce
  to the constructor and the projections, so V2's pin is `refl` with no
  `encode`/`decode`. A record's fields are flat (words, bits, bytes): the
  table cannot refer to itself.

### 16.3 Convoys and measured recursion

- `match h: c` elaborates to the match at a convoyed motive applied to
  `refl` (`matching::plan_convoy`), which does not convert with a plain
  match. `rt` has `IfEq`, whose meaning is that convoy (`Tm::convoy`); the
  arms' equation is erased. A plain `If` is refused against a convoy
  (`safe_pred_plain_if`).
- **There is no `Measured` node.** A `decreases` function's recursive call
  is `f#rec`'s ih applied to the new arguments *and a proof* of the measure's
  decrease, which the kernel does not treat as irrelevant and the reflection
  does not carry. So a self-call reflects as `Call` of the function itself,
  answered from the table by `f`, and the body pins by `refl` against the
  body as written (`count_down_body_reflects`). The step from `body[f]` to
  `f` is the generated `f_unfold`
  (`docs/language/recursion/decreases-unfolding-design.md`): the measured pin is
  `refl` composed with that theorem, still generated, never hand-written.
  For a body whose test is a `match h:`, which is every native loop,
  `f_unfold` was refused at first. R5b fixed it
  (`issues/decreases-unfold-convoy-scrutinee.md`), and
  `count_down_reflects` is that composition.
  The lowering of a measured function consumes `f_unfold` and the
  obligations (`f#obl_N`) as its evidence, in R5b.

### 16.4 The host requests, and sharing

- `Body(g)`, `HLam(dom)` with `Open` on a `λ`, and `HCtor(ty, i, name,
  fields)` (constructor values, by the display's own recogniser) are as
  §3.2 proposed.
- The `match` is a request, `Arms(h)`, rather than an `HCases` head: `View`
  keeps `HMatch` for the tactics that read it. An arm is a handle to a `λ`
  over the constructor's payload, which `Open` reaches; a `match h:` lists
  its `refl` argument and its arms take the equation as a second `λ`. Only
  two-constructor matches are presented so far.
- One handle per shared subterm per scope (`Run::issue_shared`). But the
  elaborated bodies do not share let-bound values: each use is its own copy
  (`issues/elaborated-let-sharing-lost.md`). The reflector therefore numbers
  values (a node over already-bound operands is bound once), as the Rust
  reflector does, and its output is DAG-shaped either way; what remains
  exponential in an SSA chain is the number of requests it makes, until
  that issue is fixed.
- `Bytes(cap)`'s capacity is not in the type: the reflector writes
  `Bytes(0)` and the capacity becomes a setup choice (a generator argument).

### 16.5 V6: the lowering's invariant (R5b, 2026-11-01)

`lib/native/runtime/rt_lower.hthr` lowers a term, in a context of one port
per variable and from a fresh id `next`, to a structured region, the port that
holds its value, and the next fresh id. `Tm::lower_sound` states what every
case owes. Its premises: the environment holds (each port holds its
variable's encoding, a word at its width and a bit as `ofBool`) and every port
is below `next`. Its conclusion: after `StructuredRegion::eval`, `next` has
grown, every id below the old `next` is kept, and the result port holds the
encoded `Tm::sem`. The theorem is stated over the total evaluator, so
FunctionIR's `program_eval_computes` carries it to the relational semantics
the back half consumes. What V6 settled:

- **The lowering decides what the meaning casts.** Wherever the meaning reads
  a value at another code, the lowering asks `Ty::check` for the equation and
  refuses without it, and the proof carries the encoding along that equation
  (`Ty::cast_holds`). So `sound` has no `judge(p) = Ok` hypothesis. An accepted
  lowering is typed, and `judge` (§5) only reports reasons. The record in §2.1
  keeps its shape, with the hypothesis unused.
- **`Keeps` makes it compose.** A `Let` body reads its context after the bound
  term's region ran, and the two arms of a branch start from the same
  valuation. The first arm's fresh ids sit below the second's, and both move
  their result to one port above both.
- **The chain is one `Option::and_then` per check**, each continuation a named
  function where it is not recursive. The proof walks the same chain with
  `Option::and_then_elim`, which hands each step its equation (`port_at(…) =
  Some(p)`, `Ty::at(g, a) = Word(w)`). The match compiler never has to see
  inside `Tm::lower`.
- **Per program nothing is proved.** `pick_agrees` and `twice_agrees`
  instantiate the theorem at an evaluated lowering, and the meaning lands on
  the Heather function by conversion. A wrong claim and an `Add` lowered to a
  `Sub` node are both refused.

The cases to come are the remaining primitives, `Lit`, `IfEq`, records, calls
and `Fold` (§6.3's table). After them comes the `Fun` wrapper, which binds
parameters with `Valuation::bind` and reads the result with `Function::eval`.
That wrapper is §6.1's `Agrees`.

### 16.6 Round 2: primitives, convoys, calls and functions (R5b, 2026-11-02)

The second round added the cases that need no new data layout:

- **Literals and the primitive table.** A literal is a `Const` node (a bit as
  the one-bit 0 or 1). The binary primitives FunctionIR has a node for share
  one leaf lemma each per shape: a word operation at its width, a comparison
  as its bit (`bit_value_bit`), and `&&`/`||` as the bitwise node on one-bit
  words with a four-case law (`Tm::band_ofBool`). `!` is two nodes, a
  constant one and an exclusive or. `zero_extend` has no node (a `Move`
  reads the source at the wider width, which says nothing of its value), so
  it waits on `function-ir-alu-core`; the byte primitives wait on buffers.
- **`IfEq` is `If`.** It lowers to the same chain, and its meaning is the
  plain match by `Tm::convoy_match` (a case split on the bit, both arms
  `refl`). The `If` case moved into `Tm::if_sound`, which takes the two arms'
  theorems as arguments, so both nodes share one proof.
- **Calls are a hypothesis of the theorem, not of the region.** FunctionIR
  answers a `Call` from the program (`Answers`), so `Tm::LowerHolds` now
  takes `Tm::CallsAgree(w, call)`: every function whose signature is all
  64-bit words (`Sig::Words`) is answered by `call` with its meaning, read
  through `Ty::Answers` (on every word list, the curried meaning applied to
  the words cast to the parameters, cast to a word). The lowering accepts a
  call only at such a signature and with word arguments, one per parameter,
  so the case is the hypothesis at that index plus `Ty::cast_trans`. Wider
  signatures wait on `function-ir-multi-word-calls`.
- **The function wrapper is the same relation.** `Fun::lower` binds the
  parameters at ids `0, 1, …` (the context's ports are them reversed, the
  last parameter being variable 0) and lowers the body above them;
  `Fun::lower_sound` proves `Ty::Answers` of the function's curried meaning
  against `Function::eval`. So the conclusion for function `i` is the
  hypothesis a caller of `i` needs: a program discharges `CallsAgree` by
  induction over its functions, each answered by the ones before it as
  `program_eval` orders them. The proof goes through `Ty::curry_answers`
  (currying against an uncurried word function) and `Fun::bind_bound` (what
  `Valuation::bind` leaves at distinct ids).

Per program still nothing is proved: `lib/_tests/native/runtime/rt_lower_tests.hthr`
instantiates `Fun::lower_sound` at the reflector's `leaf`, `caller` and
`safe_pred` and lands on the Heather functions by conversion. A `!` lowered
against a zero constant fails the `Neg` case's proof.

What is left of N1, and what each waits on:

- **The program wrapper.** Discharging `CallsAgree` for `program_eval` needs
  the call's bound: function `i` is answered only by functions below `i`, so
  the hypothesis becomes `CallsAgree` below a bound and the lowering refuses a
  call at or above it. A self-call is not a call under N1 but a loop
  (`Measured`), and recursion through calls is N2's.
- **Records.** Done in round 3 (§16.7).
- **`Fold` and the byte primitives.** `StructuredRegion::eval` reads every
  buffer as empty (a `BufferLoad` is zero there); buffers live in
  `function_ir_state`'s run. So `Fold` needs the theorem stated over that
  semantics, with `Bytes` encoded as a buffer and a length word.

### 16.7 Round 3: records as their fields (R5b, 2026-11-02)

A record is scalar-replaced (§7.2): a variable of `Named(i)` still has one
port in the context, the port of its first field, and its fields sit at the
consecutive ports from there (`Ty::FieldsHold`). What changed to make that
sound:

- **Spans, not ports.** `Below` is typed by the context's codes: a record's
  span is below `next` when each field's port is (`Ty::Below`,
  `Ty::FieldsBelow`), and a lowering promises its result's span below its
  next fresh id, not just its first port. What a valuation keeps of a value
  is likewise its span (`Ty::Same`), so `Keeps` carries every variable,
  records included, past a region.
- **`Field` is free.** It lowers to no code: field `k`'s value is already at
  `Ty::field_port(k, p)`. `Make` moves each field variable to the fresh
  ports, and a branch with a record result moves it a field at a time
  (`Ty::moves`, proved once by `Ty::moves_sound`).
- **The record law is on the table.** `Make`'s case needs the projection of
  what it built to be its fields, so `RecInfo` gains `round: get(mk(t)) = t`.
  For a record's own constructor and fields it is `refl`: the kernel's η for
  pairs and `True` (crates/kernel/DESIGN.md) closes it, so a table entry
  costs nothing per record.
- **Fields are flat.** A record of a record is refused (`Ty::check_ones`), as
  is a field past the end (`Ty::has_field`): the meaning reads a default
  there that no port holds.

`wc_step` (rt_tests' V2, a `WcState` updated through fields, two branches,
`!`, `&&` and `Make`) lowers and agrees with the Heather function through the
theorem, and a record-valued branch does too. The probe reads the theorem off
at an abstract lowering (`wc_step_lowered` takes `r: Option<Lowered>`):
projected at the computed lowering itself, the elaborator spells the whole
lowered region inside the conclusion's type and the check does not finish
(docs/proof-patterns.md §1).


### 16.8 R5d round 1: the generator (2026-11-04)

`runtime fn f` works end to end for N1's word fragment:
`lib/native/runtime/runtime.hthr` holds the default setup, the `Compile`
class and the generator, and `lib/_tests/native/runtime/runtime_tests.hthr`
marks `calls.hthr`'s, `branches.hthr`'s and `sharing.hthr`'s functions and a
convoy, with no proof written for any of them. What the round fixed:

- **The group.** `f::rt` (the reflection), `f::world` (no records; the
  table's entry 0 is `f`, its callees after, their meanings the Heather
  functions), `f::judged` (`Fun::judge(f::rt, f::world) = Ok`, by
  evaluation), `f::reflects` (the pin, by conversion), `f::code`
  (`Setup::code`, the default lowering), `f::agrees` (`f::code` answers `f`
  wherever the table's functions are answered with their meanings, which is
  `Fun::lower_sound` read at the reflection) and `f::compile`, the
  `Compile(f)` instance. Members cannot cite each other
  (`generate-group-internal-references`), so each spells the reflection
  again; it is data.
- **The class** (§9.3's sketch, made precise):
  `class Compile<F>(f: F) { reflected, world, typed, code, agrees }`. The
  agreement is §6.1's, about `f` itself: `typed` is the equation between `F`
  and the reflection's curried type, `refl` at every instance, and `agrees`
  states `Ty::Answers` of `f` read along it. `agrees` still assumes the
  table's calls are answered (`Tm::CallsAgree`): the code answers its calls
  by table index, and the program wrapper that discharges this from the
  callees' own instances is next. `Setup::compile` builds an instance from a
  reflection, carrying `Setup::code_answers` to `f` along the pin, which the
  generator passes as `refl` and the kernel checks by conversion. The
  equation is stated as `Itself(F) = Itself(…)`: a class field naming its
  carrier as a bare term is refused at generic uses of the class
  (`class-carrier-as-term`).
- **The record of §2.1** is `Setup { name, judge, lower, sound }` over
  `Fun` and `World`; `sound` is `Fun::lower_sound`, with no judgment
  hypothesis (§16.5). `Fun::judge` reports reasons for what the lowering
  refuses (a parameter or result that is not a 64-bit word, a call of a
  function that is not, recursion, `Fold`, the byte and line primitives,
  `zero_extend`), reading the function as entry 0 of its table.
- **Callees are found by the walk.** The reflector's state carries the
  program's functions; in the generator's mode a call of a global `g` with a
  published `g::rt` appends `g` to the table. So a callee is compiled in its
  own declaration and cited by table index. A hand-written `Compile(g)`
  instance is not found this way yet: callee resolution by instance search
  (§9.2) needs `Synth` of a class at a function, which the generator cannot
  spell (a type former is not a term in an `Expr`).
- **Host changes.** `DeclForm` gains `AsInstance(class, args, index)`: a
  value also registered as `class<args…>(index…) { f := value.f, … }`,
  elaborated as that instance written in source; a function-type argument is
  spelled as an arrow so the instance is keyed as an arrow (`#Fn`). The
  host's numeral reader reads a run of successors whole, so a 64-bit literal
  a reflection quotes back is read in one step.
- **Spelling types and proofs from a generator.** An `Expr` cannot apply a
  type former, and a type read below a function type's first binder lives
  under it, so the generator reads `Ty`, `List<Ty>`, … off the types of
  witness values (`runtime_w_*`). `refl` is passed as `tactic::rfl` at an
  explicit term with its type left to a hole: the unifier does not unfold a
  reflection's meaning, while the kernel's conversion does.

Left for R5d: the program wrapper (one FunctionIR program from the callees'
instances, discharging `CallsAgree`), `compile-x86` reading `Compile(f)`,
retiring the Rust reflector (which also covers loops, which the lowering
does not yet), `heather reflect` from instances, and callees by instance
search. A module using `runtime` imports what the generator looks up
(`tactic`, `char`, `string`, `rt`, `rt_lower`, `function_ir`,
`function_ir_eval`, `runtime`).

### 16.9 R5d round 2: linking, and `compile-x86` on runtime fns (2026-11-04)

`f::agrees` no longer assumes anything: it is
`program_eval(f::program, root, [xs…]) = f(xs…)`, where `f::program` is
one FunctionIR program built from the `Compile` instances of `f` and of
every runtime fn it reaches. What the round fixed:

- **Linking is renaming.** An instance's code answers its calls by index
  into its own table (entry 0 itself, its callees after). A program numbers
  functions its own way, callees first, so each function goes in with its
  calls renamed (`Function::relabel`, `function_ir_eval.hthr`), and
  `Function::relabel_eval` proves once that a renamed code evaluates as the
  code with each call answered at its new name. Nothing else about the code
  changes; no proof unfolds it.
- **Calls are answered by meanings, not by code.** The program's calls are
  answered by a list of word functions, each function's meaning uncurried
  (`Ty::uncurry`, `Compile::uncurried`). Every world is answered by its own
  uncurried meanings (`World::calls_agree_own`, from
  `Ty::answers_uncurry`), so an instance's agreement can be read at its own
  table's meanings, with no circularity: an entry for the function itself
  is answered by its meaning too. `Compile::part` is the per-function step,
  stated over the class, so it holds for any instance, hand-written or
  generated: where the program's word functions read through the renaming
  are the table's meanings (`linked`, one equation between lists of word
  functions, checked by conversion), the code's calls fit its table and it
  takes its function's parameters (both by evaluation), the renamed code
  returns its meaning. The parts are `program_sourced`'s conjuncts, and
  `program_fit_sources` (`function_ir_eval`) turns them into the program's
  agreement. That "function `i` is answered only by functions below `i`,
  at their arity" is `program_calls_fit`, checked by evaluation; the
  lowering needs no bound. Answering calls alike (`eval_answers`) needs
  only that the calls fit, not `evaluable`'s disjointness, which is
  quadratic in a function's size: checking it for every callee made a
  caller of a dozen-arm callee run out of fuel
  (issues/runtime-fn-caller-agreement-fuel.md). `program_evaluable`
  remains what the x86 certificate needs (`eval_computes` needs the
  disjointness); it checks it through `program_scan`, one pass over each
  function, a function per declaration, and `program_scan_evaluable`
  (issues/function-ir-evaluable-quadratic.md).
- **The program.** The generator walks the tables depth first (each
  callee's table read by reflecting it again, as its own generator did) and
  places each function once, callees first, the function itself last. A
  callee's instance is its published `g::compile`, found by name (the
  name read off a view of the global); the function's own is spelled
  inline, since a group's members cannot cite each other.
- **A call's result is moved.** The x86 lowering answers a call in RAX and
  the next call does not keep RAX (it spills the other caller-saved
  registers), so two calls in a row lost the first result. `Tm::lower_call`
  now emits the `Call` and then a `Move` of its result to the next fresh
  port, as the Rust reflector's programs do; `Tm::lower_call_sound` covers
  the move.
- **A conditional names its outputs.** `branch` now takes the ports both
  arms move their result into (`moved_ports`), as a `Conditional`'s
  `outputs`. With none, the x86 planner placed each arm's result on its
  own and a nested `if` left them in different registers, which the join
  refuses; with the outputs named it picks one register for both arms.
- **`compile-x86`.** A function marked `runtime fn` compiles through its
  published program: the certificate defines its program as `f::program`
  and its `_agrees` as `f::agrees`, and the rest (placement, lowering,
  bytes, `compiled_returns`) is unchanged. An unmarked function is refused
  ("`f` is not a runtime fn: mark it `runtime fn f`…"), except where the
  Rust reflector's program has a loop or a test through a `Bool` helper,
  which the default setup does not compile yet: those stay on the Rust
  reflector until the loop round. The loop-free examples are marked
  (`branches.hthr` but its three `unequal` callers); `mix.hthr` and
  `program.hthr` became `word_mix.hthr` and `levels.hthr`, because a
  runtime fn named like its module cannot publish members
  (`runtime-fn-named-like-its-module`).

(Since 2026-11-10 the parts are joined over a published arity list and
nothing in a link is checked by evaluating a function's code: §16.14.)

Left: `Fold` and measured recursion in the lowering, then the Rust
reflector's deletion; `Bool`-returning helpers (a call of a non-word
signature); `heather reflect` from instances; callees by instance search
rather than by `g::compile`'s name; and the imports a module using
`runtime` must write (`runtime-generator-imports`).

### 16.10 R5d round 3: loops, proved once (2026-11-05)

`lib/native/runtime/rt_loop.hthr` lowers §7.4's two recursions to one
FunctionIR `Loop` each and proves each lowering once. Nothing about a loop
is proved per program; what a program supplies is two or three equations
the generator states and proves by conversion or from the function's own
companions. `lib/_tests/native/runtime/rt_loop_tests.hthr` instantiates
both theorems at `loop_triangle.hthr`'s `sum_down` and `loop_measure.hthr`'s
`count_down`, and a step whose `+` is read as `-` is refused. What the
round settled:

- **`rt` gains a `Nat`, held in a word.** `Ty::Count` means `Nat` and holds
  as `values(64, port).toNat() = n`, so a count is always below `2^64` and a
  callee that reads its fuel as `b.toNat()` reads what the caller held.
  `Op::ToNat` makes one from a word at no cost (the word's port is the
  count's). `Tm::Case(c, zero, succ)` is a `match` on a count, its
  predecessor variable 0 in `succ`; the plain lowering refuses it, and a
  fuel recursion's body is one at the top. `Lit` at `Count` is refused (the
  encoding would need the literal below `2^64`).
- **A pass is the body in tail mode** (`Tm::lower_tail`). Every leaf either
  goes round (the flag word 0, a self-call's arguments moved to the loop's
  `next` ports) or leaves (the value moved to the first of them, the flag
  1); a branch names the flag and `next` as its outputs, so the x86 planner
  joins them in one register each. `Tm::tail_sound` states what a pass
  leaves for the loop for *any* continuation: `Tm::tail_sem`, the body with
  each self-call (entry 0, past its first `skip` arguments) answered by the
  continuation and every other result read as a word. Leaves are lowered by
  `Tm::lower` and proved by `Tm::lower_sound`, so a pass's primitives,
  calls, records and branches are the plain lowering's.
- **Fuel** (`Fun::lower_fuel`, `Fun::fuel_sound`): the loop's bound is the
  fuel's word, its state the words, and each pass first takes the
  predecessor as a word (`count - 1`), so the `Succ` arm's context (the
  predecessor, the words, the fuel at the count) holds as the plain
  lowering's invariant needs; the fuel arguments of the self-call are the
  loop's own count. The proof is `loop_eval_agrees` with each pass told its
  count is below the bound (`Fun::loop_agrees_below`): a count held as a
  word must be below `2^64`. What the function supplies is `Fun::FuelZero`
  and `Fun::FuelStep`, the two equations of its structural recursion,
  `λ x… => refl` each (§16.3's conversion, with #428's lowering at the
  top: `h(Succ(r), x…)` unfolds to the arm with `h(r, …)` at its calls).
- **Measured** (`Fun::lower_measured`, `Fun::measured_sound`): the loop is
  given `2^64 - 1` passes, a constant, and its state is the words; no
  measure is computed at run time. The passes cannot run out first, which
  the proof gets from `Fun::Guarded`: the body as written, its recursion
  answered by anything that agrees with the function where the measure is
  smaller, is the function. That is `loop_eval_agrees_measured` with the
  continuation in for "anything", and the exhausted branch (the body once
  more, its recursion answered by a junk word) is `Guarded` with nothing to
  agree on, since the measure is below one there. `Fun::Bounded` (the
  measure below `2^64`) is `BitVec::toNat_lt_pow`.
- **`Guarded` is the function's `ext` and `irrel`.** The body's tail meaning
  converts with `f::body` at an ih that drops its proof (`count_down_step`,
  `refl`), so `Guarded` is `f::ext` (the step's congruence in its ih, which
  the elaborator already generates for `f_unfold`) with the agreement it
  asks for from `f::irrel` and the hypothesis: three applications, no split,
  no tactic. The two companions now have designed spellings, `f::ext` and
  `f::irrel`, beside `f::rec` and `f::body`.

Left for the next round, in order: the `Setup` and `Compile` plumbing
(`Fun::lower` dispatching to the loops, with `Fun::LowerHolds` taking the
function's equations as a hypothesis the generator discharges); a
signature's `Count` parameters in calls (`Ty::Answers` reading a word as
`toNat` there, so a caller passes `w.toNat()`); the reflector reading a
fuel recursion's top `match` (the host's `Arms` on a `Nat` eliminator) and
a measured function's body as written (`f_unfold`'s right-hand side, with
`decreases w.toNat()` read for its measure); then `compile-x86` on the loop
examples and `crates/elab/src/function_ir_source/` deleted. `Bool` helpers
are separate: a call whose result is a `Bit` needs a word on the call's
edge (a branch on the bit to `0`/`1`, read back by a comparison).

### 16.11 R5d round 4: loops through `Setup` and `Compile` (2026-11-06)

`runtime fn` now takes the two loop shapes §16.10 proved, and `compile-x86`
compiles the loop examples through their instances; the Rust reflector no
longer compiles loops (it refuses one, naming the marker) and keeps only
tests through `Bool` helpers and `heather reflect`. What the round settled:

- **The lowering dispatches on a shape** (`RtShape`, `Fun::shape` in
  `rt_loop.hthr`). A function whose first parameter is a `Count` and whose
  body is a `Case` on it is `Fuel`; one whose body calls itself (entry 0)
  is `Measured`; anything else is `Plain`. `Fun::lower_any` lowers by the
  shape, and `Fun::Holds` is what each shape's code promises given what the
  function supplies: nothing for `Plain` (`Fun::LowerHolds`), `FuelZero`
  and `FuelStep` for a fuel, a measure with `Bounded` and `Guarded` for a
  measured loop. `Fun::lower_any_sound` is the three soundness theorems
  under one statement, and `Setup.sound` is now `f.Holds(w, lower(f, w))`,
  so a setup's soundness is over the shapes.
- **An instance per shape** (`Setup::compile`, `Setup::compile_fuel`,
  `Setup::compile_measured` in `runtime.hthr`). A plain function's instance
  rests on the pin, as before. A loop's cannot: its meaning is one step,
  which is the function only at a constructor fuel or below a bound, so its
  instance takes the shape's equations instead and builds the `rt` term from
  its pieces, which keeps the statements reducing. The generator proves the
  equations: `FuelZero` and `FuelStep` are `λ x… => refl` (with `λ r` for the
  step), and `Guarded` is three applications of the function's own
  `f::ext`, `f::irrel` and the hypothesis (`runtime_measured_instance`, for
  any arity; `rt_loop_tests`'s `count_down_guarded` was the template). A
  measured function must `decreases` a word's `toNat`: `Bounded` is
  `BitVec::toNat_lt_pow` at that word, read off `f::rec`'s bound proof.
- **A count crosses a call held in a word.** A signature's `Count`
  parameter is a word on the call's edge, read by `toNat`
  (`Ty::cast(Word(64) → Count)` is now `toNat`, `Ty::held_reads`), so
  `triangle` passes `n.toNat()` to `sum_down` and the callee's fuel is the
  word's count. A runtime fn's `f::agrees` reads its count parameters the
  same way (`sum_down::agrees(r, n, acc)` is about `sum_down(r.toNat(), …)`).
- **The reflector reads both bodies.** A fuel recursion's body is the
  kernel's `ElimNat` applied to the varied words, which `View` shows as no
  head; the host's `Arms` now opens it (the `Zero` arm the base, the `Succ`
  arm under `k` and `ih`), and `rt_reflect` reads `ih` applied to the varied
  words as `Call(0, …)` with the fuel's predecessor first. A measured
  function is reflected from `f::body` (found by `lookup`), its ih applied
  to the words and a proof read as `Call(0, words)`. `sum_down` reflects to
  §16.10's hand-written step exactly (`runtime_loop_tests`'s `sum_down_rt_is`).
- **A leaving pass writes every `next` word.** §16.10's pass moved a
  leaving value to the first `next` port only; the evaluator does not care,
  but the x86 emission meets a branch's two register files and keeps only
  what both arms hold, so the other words were lost and the loop's exit
  refused. A leaf now copies the value to the rest too (`Tm::leave_region`),
  which nothing reads. Both arms also write the flag *last*
  (`Tm::again_region` moves the arguments first): the planner gives each arm
  the join's registers (`pick_targets`) only where they are free, and with
  the flag first an arm going round could find its register still holding
  a source, put the flag elsewhere and the next word in the flag's place,
  which the meet dropped (`loop_climb`).
- **A caller's pin meets its callee before unfolding it.** The pin is
  `meaning(rt, world)(x⃗) = f(x⃗)` by conversion, and `world` holds the
  callees themselves. The kernel's δ-lazy loop unfolded the newer head
  first, so it unfolded `f`'s callee on the right before the left reached
  it through `world`, and a callee given a closed count (`loop_multiply`'s
  65, `loop_anywhere`'s 100) then unrolled on both sides into a tree with
  two recursive arms per pass. Conversion now remembers the spines it
  stepped past and meets the other side there
  (`issues/conversion-meet-past-newer-head.md`, `crates/kernel/DESIGN.md`).
- **Generated instances are held as solved holes.** A loop's instance
  abstracts locals the generator opened, and a host `Lam` reifies only at
  the scope its local was opened in, so the instance cannot be repeated
  inside `f::agrees`'s statement under its parameters. The generator solves
  a hole with it (`defeq`) and uses the hole's handle, which stands
  anywhere.
- **What the generator cites is named in `runtime`** (`Setup::Guarded`,
  `Setup::lt_succ`, `Setup::below_pow`, `Setup::eq_sym`, `Setup::eq_trans`),
  so a module marking a loop needs only `runtime-generator-imports`' list.
  `Setup::lt_succ` is a transparent `fn` returning `Nat::lt_succ_self`,
  because a `decreases` function's body passes exactly that proof to its
  recursor and the instance meets it by conversion.

Left: `Bool`-returning helpers (`branches.hthr`'s `unequal` callers still
use the Rust reflector), `heather reflect` from instances, `Fold` in the
lowering, and a `decreases` measure that is not a word's `toNat` (a count
parameter matched below the top is refused by the reflector today). The generator's cost grows with the functions a
program links ([[runtime-generator-link-cost]]): `loop_anywhere` was cut to
five functions to stay well inside the native gate's rail.

### 16.12 R5b round 4: widths and shifts (2026-11-07)

The word half of §7.1's primitive table is now in `Tm::lower_sound`:
`zero_extend`, `truncate` and the three shifts by a literal count. The byte
half (`Get`, `Set`, `Fold`) is left for the buffer round below. What the
round settled:

- **One node resizes both ways.** FunctionIR gains `Resize(from, to,
  output, source)`, whose value at every width is
  `BitVec::ofNat(values(from, source).toNat())`. At the output's width that
  is the zero extension when `to` is wider and the low bits when it is
  narrower (`BitVec::ofNat_toNat_zero_extend` and `_truncate`, by
  `ofNat_toNat`'s recursion on the width), so one equation covers both, and
  no case of the theorem compares two widths. A `Move` at the wider width
  could not do it: it reads the source *at* that width, which is unrelated
  to the source's value at its own (the negative control in
  `rt_lower_tests`, `wrong_zext_node_sound`, is exactly that lowering, and
  the kernel refuses its proof).
- **`rt` gains `Trunc(n, extra)` and `Shl`/`Lshr`/`Ashr(w, k)`.** A shift's
  count is part of the op, as FunctionIR's shift count is an immediate. The
  three shifts lower to FunctionIR's existing shift nodes and are proved by
  one lemma (`Tm::word1_node_sound`); `Zext` and `Trunc` lower to a `Resize`
  and are proved by `Tm::resize_node_sound`, whose only premise per op is
  that op's `ofNat ∘ toNat` law.
- **The reflector reads them, `<<` included**, and a width written as a sum
  (`zero_extend`'s `BitVec(extra + n)` as the type of a later operand) is
  read as its numeral by peeling successors off its head normal forms
  (`rt_number`). Before, `x.truncate(8, 56).zero_extend(56).add(x)` failed
  with "expected a numeral" on the `add`'s operand type.
- **No back end emits `Resize` or a shift yet.** S4 refuses both (it keeps
  only 64- and 1-bit values in registers, and shifts wait on
  `function-ir-x86-shift-legalization`), and the memory-resident leaf
  compiler treats `Resize` as never wide, so a program using them gets a
  refusal from `compile-x86`, not wrong code. The theorem is about the
  lowering, so this does not hold the case back.

Left for N1: the byte primitives and `Fold`. `StructuredRegion::eval` reads
every buffer as empty, so their cases need the theorem restated over
`function_ir_state`'s `run`: a `Bytes` variable held as a buffer of the
file, the plain cases carried over by `run_pure` (a region without byte
nodes runs as it evaluates), and an in-place `Set` justified by the old
buffer's variable being dead after it (`Unique`). A fold's step takes a
`Word(8)` element across a call, which wants a 64-bit word on the edge: a
`Resize(8, 64)` there now that the node exists.

### 16.13 Types held by their `datarepr`: `i64` (2026-11-08)

`i64` is `SInt(64)`, a one-field record over `BitVec(64)`
(docs/library/fixed-width-integers-design.md §3). Minus chose to lower it through a
`datarepr` rather than have the reflector see through one-field records
(issues/sint-native-lowering.md): the repr is the place a type says how it
is held, and the generator asks for it instead of guessing from the shape.
What landed:

- **A repr per width, from the registry.** `sint.hthr` states `datarepr
  I64 for SInt(64) { R := BitVec(64), abs := BitVec::as_signed, mk SInt :=
  λ b => b }` (and `I8`…`I32`). The datarepr elaborator now accepts a spec
  that is an inductive applied to closed value arguments
  (`valparam_spec_view`), monomorphised there and keyed by the spelled
  arguments; one repr over the telescope is
  issues/datarepr-value-parameter-telescope.md. Two host requests serve
  the generator: `Repr(ty)` answers the repr's global for a type (refused
  when it has none), and `Unfold(h)` is a global application's one-step δ
  with its arguments substituted and β-reduced at the head.
- **A repr'd type is a `Named` record whose table entry is the repr.** The
  generator reads the function's signature, asks `Repr` of each type, and
  numbers the repr'd ones; the reflector's `Known::ty` gives such a type
  `Named(recs.len() + i)`. The published world's table is `RecInfo::cons`es
  of `RecInfo::word_repr(abs, emb, round)`: type `S`, one `Word(64)` field,
  `mk` the repr's `abs`, `get` its `emb`, and `round` the repr's round trip,
  `refl` per word. The meaning therefore stays at the spec type, so the pin
  `f::rt.meaning(f::world)(xs) = f(xs)` is still a conversion node for
  node, and a reflection that misreads the repr fails it. The generator's
  own judgment and lowering read the table's shape only
  (`RecInfo::shape([Word(64)])`).
- **Operations are read through their definitions.** A global the
  reflector does not know whose result or an argument has a repr'd type
  (and which is not a field of one) is unfolded once and walked again:
  `SInt::add(a, b)` is `SInt(a.bits.add(b.bits))`, reflected as `Field`,
  `Add(64)`, `Make`. `lt_bit` arrives at `BitVec::signed_lt_bit` (`Slt`,
  `JL`) and `shift_right` at `arithmetic_shift_right` (`Ashr`, `SAR`).
  Only the type's own operations are read so (Minus, 2026-11-08): a
  global in the spec type's namespace (`SInt::add`), or the function the
  repr's `abs` is (`BitVec::as_signed`). Any other function over `i64` is
  refused as an ordinary fn to mark `runtime fn`, so what is compiled stays
  what the program marked.
- **The boundary passes the record in one word.** A function's parameters
  and result were `Word(64)` (`Ty::Words`); they are now `Ty::OneWord`: a
  64-bit word, or a record whose fields are `[Word(64)]`. `Ty::convert`
  reads a word at such a record as `mk` of it and the record back as its
  field, so `Ty::cast(Word(64) → Named(i))` is the repr's `abs` and the
  reverse its `emb`, by conversion at a closed table. `Fun::lower_sound`
  carries the change (`Ty::one_word_holds`, `one_word_reads`); the loop
  theorems keep `Ty::Words` and bridge (`Ty::words_one_words`). So
  `f::agrees` reads `program_eval(f::program, 0, [x, y]) =
  I64::emb(f(I64::abs()(x), I64::abs()(y)))`, which for `i64_add` converts
  to `x.add(y)`: the same words a `u64` add takes and returns.

Refused, each with its reason and issue: a loop over repr'd words
(issues/runtime-repr-loops.md), a repr whose carrier is not one 64-bit
word (issues/runtime-repr-narrow-words.md). Sign extension and signed
division have no `rt` op (issues/runtime-signed-extend-divide.md). Probes:
`lib/_tests/native/runtime/runtime_sint_tests.hthr`.

**Since Stage 2 of docs/native/storage-representation-design.md (2026-12):**
the repr is a registered word representation, not a `datarepr`. The
generators (`runtime`, `runtime::runtime`) take
`words := registered(WordReprEntry)` from where the program is written, and
the reflector's `Known::word_of` finds a type's entry the way `owned fn`
does (`lib/std/machine/word_repr_find.hthr`: the carrier and the
`WordRepr<T>(w)` at the type itself). A `ReprEntry`'s `abs` and `emb` are
`WordRepr::value(T, w, r)` and `WordRepr::word(T, w, r)`, and the type's
own operations are its carrier's namespace plus the global `from_bits`
applies (`BitVec::as_signed`). `RecInfo::word_repr` still states the round
trips by `refl`, so `rt_repr_entry` checks both directions definitionally
and refuses a representation that round-trips only by its proof (a record
packed by shifts, which `owned fn` holds). Nothing here asks `Repr` any more;
`datarepr I8…I64` stays in `sint.hthr` until Stage 3 deletes the machinery.
Probes: `lib/_tests/native/runtime/runtime_word_repr_tests.hthr` (a newtype
with no `datarepr`, `SInt(64)`, the packed refusal).

**Round 2 (same day): calls, and types the signature does not name.**

- **The table is found as the walk meets it.** The first round read the
  reprs off the signature, so an `i64` local in a `u64` function was
  refused. Now the walk asks `Repr` of every type it cannot otherwise
  place, and on a repr not yet in its table stops with a marked refusal
  naming it; `rt_with_reprs` appends the repr and walks again from the
  start (`attempt` rewinds the walk's handles, so the refusal carries
  names, not handles). A repr's place is therefore fixed before any
  `Named(i)` names it, and the table is the order the walk first met the
  types. Each walk is short, and a program meets few reprs.
- **Calls pass a record held in one word.** `Sig::Words` (what
  `Tm::CallsAgree` answers for) and `Tm::lower_call` take the table: a
  parameter is `Held` when it is a 64-bit word, a count, or a record whose
  fields are `[Word(64)]`, and the result is `OneWord`. Reading an
  argument's word back at the record needs the other round trip, so
  `RecInfo` gains `back: mk(get(v)) = v` (`refl` by η for a record's own
  constructor and fields, and for a repr whose `abs` is the constructor;
  `word_repr` takes it, the generator passing `λ s => refl`). The call's
  result lands in its port by `Ty::one_word_holds` and `one_word_back`.
- **Each function keeps its own table.** A caller numbers the reprs its
  walk met, its callee its own; linking compares each table entry's
  uncurried meaning with the callee instance's by conversion
  (`Compile::part`'s `linked`), and both reduce to `emb ∘ g ∘ abs` on
  words whatever the numbering. No shared table was needed.

**Round 3 (same day): shifts reach x86; division waits on the flags model.**

- **A shift by `k` is `k` one-bit shifts.** FunctionIR shift counts are
  constants. x86's `SHL/SHR/SAR r64, imm8` leaves OF undefined at any count
  but one, and the model's determinism theory (`SameDefinedState`, which
  erases only AF) cannot hold an undefined OF. `SHL/SHR/SAR r64, 1`
  (`REX.W D1 /4, /5, /7`, `Instruction::ShiftOne`) defines every flag but
  AF, so it is modelled the way `TEST` is: `Execute` admits either AF,
  `execute_register` takes `False` as its representative, and nothing
  about determinism is restated. `x.shift_left(Succ(k))` is
  `x.shift_left(k).shift_left_one()` by definition, so the chain's meaning
  is `shift_chain_executes`, by induction with no bit-level reasoning.
  The cost is code size: a shift by 40 is 40 instructions.
- **Legalization is apart from selection.** `ShiftOp::legalize` says what
  a shift by `count` is in terms any target could select from:
  `ShiftsBy(count)` up to 63, then `ShiftsToZero` for SHL and SHR and
  `ShiftsBy(63)` for SAR, proved by `legalize_sound` from the `BitVec`
  saturation facts (`shift_left_past`, `arithmetic_shift_right_past`; the
  64-bit proofs go by halves, as a whole 64-step shift of a neutral word
  runs out of conversion fuel). `File::select_shift` then picks the
  chain, or `MOV r, 0`. No count of 64 or more reaches an instruction.
- **Sign extension needs no x86 for `i64`.** `SInt::extend` widens a
  narrower signed word, and S4 keeps only 64- and 1-bit values in
  registers, so `MOVSX` waits on narrow words
  (`runtime-repr-narrow-words`).
- **Division needs the flags model.** `IDIV` leaves every flag
  undefined, which neither the AF erasure nor a one-bit trick covers;
  `x86-undefined-flags` holds the choice (the mask, round 4).
- **What stays out.** The generator's agreement check compares the
  reflected meaning with the source by conversion, which unfolds a shift by
  a large count (64 or more, or a signed one past about a hundred) when the
  shifted word meets another shift under one operation; those functions are
  refused with an out-of-fuel note (`runtime-shift-conversion-unfolding`).
  Shifts by realistic counts, rotations among them, compile.

**Round 4 (same day): loops over `i64`, and sign extension.**

- **A loop's state and result may be held by a repr.** The fuel and
  measured shapes required `Ty::Words`; they now take `Ty::OneWords` for
  the state and a `Word(_)` or `Named(_)` result (`Fun::shape`), and the
  judge reads `Ty::all_one_word`. The loop theorems in `rt_loop` keep
  their word-level statement and take the result type `res` with its
  `res.OneWord(tys)` witness.
- **The result is read as a word outside the branches.** The first
  attempt read the tail's value at each leaf, which put `emb` under every
  match arm, and that does not convert with the body. Now
  `Tm::tail_sem` returns `res.sem(tys)` and the recursive call's value
  re-enters by `Tm::into` (`cast Word(64) → res`); `TailHolds` reads the
  whole tail once through `Tm::out` (`cast res → Word(64)`), and
  `Tm::out_into`/`out_match`/`leave_cont` move it across the branches. At a
  repr the round trip `abs(emb(y)) ≡ y` is record η, so nothing per type
  is proved.
- **The generator's instances read arguments at their types.**
  `runtime_fuel_instance` and `runtime_measured_instance` apply `f` to
  `runtime_args` (each word read by its repr's `abs` where the type has
  one) and wrap the recursive call in `runtime_into`; the measured
  instance's hypothesis comes back through `runtime_cong_into` and its
  conclusion through `runtime_cong_out`. `examples/x86-native/loop_signed`
  is a measured loop over an `i64` (signed compare, `SAR`, add and
  subtract) that compiles to certified x86 and agrees with C
  (`native_program.rs`, `MEASURED`).
- **Sign extension is an `rt` op and a FunctionIR node.**
  `BitVec::sign_extend(extra, x)` reflects to `Sext(n, extra)` (operand
  `Word(Succ(n))`), lowered to `SignResize(from, to)`, whose value is
  `BitVec::sresize`: sign extension (or truncation) at any pair of widths,
  defined by recursion on the output width (`BitVec::widen_bits`) so that
  the node needs no width arithmetic. `BitVec::sresize_sign_extend` ties
  it to `sign_extend` at `extra + Succ(n)`. Every pass treats
  `SignResize` as it treats `Resize`. S4 refuses both (it keeps only
  64- and 1-bit values in registers), so sign extension compiles to
  FunctionIR and evaluates there, and reaches x86 with narrow words
  (`function-ir-narrow-arithmetic`, `runtime-repr-narrow-words`).
- **What waits.** Signed division still waits on the flags model
  (`x86-undefined-flags`; the mask is round 5). One repr over `SInt`'s width
  (`datarepr-value-parameter-telescope`) pays only when a narrow `SInt`
  can be held, which is the narrow-words issue, so it moves with that.
  `SInt::extend` itself takes an `SInt(32)`, a value the fragment does
  not hold yet; widening an `i32`'s bits is written on the word.

**Round 5 (same day): an undefined-flags mask; one shift instruction.**

- **Flags carry which of them are defined.** `Flags` gained a
  `DefinedFlags` field (`defined`), so an instruction that passes the flags
  through (MOV, SETcc) passes the mask through too, and one that writes
  them states its mask: all six after ADD/SUB/CMP, all but AF after the
  logical ones, TEST and the one-bit shifts, and `DefinedFlags::shifted()`
  (neither AF nor OF) after a shift by an imm8. The canonical result
  (`execute_normal`) holds `False` in each undefined flag; `Execute`
  admits any value there (`∃ other: Flags, … fill_undefined(normal,
  other)`), which subsumes the old AF-only disjunction.
- **Reading an undefined flag has no `Execute`.** `Execute` begins with
  `instruction.reads_defined(before.flags.defined) = True` (SETB reads CF,
  SETL SF and OF, SETE ZF); the near and short JCCs' `EmittedExecutes`
  begin with `condition_defined`. The manual gives a program no value to
  read there, so the model has no run, and determinism needs no case for
  it.
- **`SameDefinedState` erases what is undefined.** It is the pullback of
  `=` along `erase_undefined` (each undefined flag cleared, the mask kept).
  The respect lemma's premise changed from "the step ignores AF" to "the
  step commutes with erasing" (`erase(f(s)) = f(erase(s))`): pass-through
  and flag-writing steps commute by `refl`; readers commute given their
  read flags are defined (`same_defined_respects_reading`). The five linux
  determinism files check unchanged: they reach the x86 layer only through
  lemmas whose statements did not move.
- **The compiler's code reads only flags it set.** `block_reads(code,
  DefinedFlags::none())` is a closed verdict per block (an abstract run of
  the mask, admitting no faulting instruction), monotone in the start mask
  (`block_reads_from_none`), and `Prog::laid_out` gained
  `blocks_read_own()`, so one evaluation per program covers every block's
  runs (`Prog::block_reads_at`); certificates add a `{p}_reads` theorem by
  `trivial`. A JCC's step takes its condition's definedness as part of its
  precondition; `Target::goes_block_jcc` gives it by `refl` after the CMP
  or TEST block before it.
- **A shift by `k` is one instruction.** `Instruction::ShiftImm(op, d,
  imm8)` is `REX.W C1 /4, /5, /7 ib`, its count masked to six bits
  (`shift_count`); a masked count of zero keeps every flag (and the mask).
  The model leaves OF undefined even at a count of one (the mask stays one
  constant); `ShiftOne` remains the count of one. Lowering emits nothing
  for zero, `ShiftOne` for one and `ShiftImm` up to 63
  (`shift_code_executes`, by `shift_count_of` — `toNat_ofNat` and
  `mod_of_lt` — with no bit-level reasoning); legalization still keeps 64
  and past from an instruction.
- **`Exception` is no longer empty.** It has `DivideError`, and `Execute`
  faults with it where `Instruction::faults(gprs)` says so; no instruction
  faults yet. IDIV is the next round (`x86-idiv-signed-division`): its
  fault depends on register values, which the per-block mask check cannot
  see, so it needs a value-level admission route beside `block_reads`.

### 16.14 Linking by published facts (2026-11-10)

§16.9's linking had the right statement and the wrong cost. A program's
agreement was one declaration holding, for every function, two side
conditions settled by evaluating that function's lowered code (its calls
fit the program's arities; it takes its function's parameters), and the
program's arities were read off the functions' parameter lists, which is
the lowered code again. So the largest program was bounded by the sum of
its functions, and the scanner's automaton, two dozen functions, was past
it tenfold (`issues/runtime-generator-program-size.md`). The cost now
follows the largest function, by three changes of who proves what:

- **An instance says its calls fit.** `Compile` has a field
  `fits: code.calls_fit(world.callee_arity()).IsTrue()`: the code's calls
  fit its own table's arities, read from the signatures. The setup checks
  it with the lowering (`Setup::checked`), in the function's own
  declaration, once. Entry 0 of a table, the function itself, has no arity
  there: a setup's code does not call itself (recursion is a `Fold`), and
  the field says so.
- **Renaming preserves it.** `Function::relabel_calls_fit`: where each
  callee's arity in the table is its arity at its new name, the renamed
  code's calls fit the new arities. The hypothesis is about the table and
  the link list, both short lists of numbers (`Sig::links_fit`), so
  checking it evaluates no code.
- **The program's arities are a list.** `f::arities` is published beside
  `f::program`, each entry `Compile::arity` of its function (the reflected
  parameter count, a projection, not a lowering).
  `program_linked_sources` is `program_fit_sources` over that list: each
  function's part is stated at `linked_arity`, and the program evaluates
  to its sources at every function and every argument list of the listed
  length.

The generator changed with it: a callee's table is read from its published
`g::world` (a lookup and a view of its `Sig` list), where it was reflected
again per caller, which had put the request count past the budget for a
program of this size.

`compile-x86` had the same shape of cost and took the same cure
(`crates/cli/src/native/verified.rs`): the placement and the emission are
read a function at a time, the layout and the bytes through the label
table `write-elf` uses, and the evaluability scan is against the arity
list (`program_scan_at`), so a dispatcher's statement no longer forces
every function it calls.

What a single function may be is unchanged by this section and is the
next limit: its emission is one kernel statement
(`issues/native-function-emission-one-statement.md`).

### 16.15 Narrow words at a plain function's boundary (2026-11-19)

A plain function (no loop) takes and returns `u8`, `u16` and `u32`
(`Ty::Edge` in `rt_lower.hthr`; ledger row `port_classify`). Each still
crosses the boundary in a 64-bit word, as FunctionIR's calling convention
passes them:

- **A parameter is the low bits of its word**, read into a fresh port by one
  `Resize(64, w)` before the body (`Fun::entry`). Binding the word already
  gives its port the low bits at width `w` (`word_value`), so the meaning
  did not need the node; the x86 lowering does: it holds a narrow value
  zero-extended in its register, and a parameter's register holds the whole
  word passed. The node is the `shl`/`shr` pair at the code's entry.
- **The result is zero-extended** into a fresh port by one `Resize(w, 64)`
  after the body (`Ty::widen`).
- `Ty::cast` between `Word(64)` and `Word(w)` is now the truncation and the
  zero extension (it was the zero word), so `Ty::Answers` states exactly
  this at every word passed, and `Fun::lower_sound` proves it once
  (`Fun::entry_holds`, `Ty::edge_reads`). With no narrow word the entry has
  no nodes and the code is what it was.
- The generator states `f::agrees` through `runtime_low(w, x)` and
  `runtime_wide(w, v)`, which are what `Ty::cast` computes at the two codes,
  and `compile-x86` reads the widths (`Fun::edge_widths`) to state the same
  answer in its certificate.

Loops keep `Ty::OneWord` (their state and spent answer are 64-bit words),
and a call of a function with a narrow parameter is refused (the caller
would widen its argument first). Both are left in
`issues/runtime-repr-narrow-words.md`, with the signed reprs, which want a
`SignResize` at the edge.

### 16.16 A record of two words as a result, and an enum as its tag (design, 2026-11-19)

Minus's choices for ledger rows `port_split` and `port_weight`.

**Two words back in RAX:RDX.** A flat record of two 64-bit fields
(`PortParsed { value, ok }`) is returned as System V returns a two-word
aggregate: the first field in RAX, the second in RDX. Nothing goes through
memory.

- FunctionIR: `Function` gains `also: List<Nat> := []`, the result ports
  past the first (at most one for now, RDX). `Function::Runs` and
  `Function::Computes` are unchanged and speak of the first word. A
  function's second word is stated by `Function::RunsBoth` (the same
  valuation, both ports), and the evaluator by `Function::eval_also`.
- The x86 lowering: the function's closing moves its outputs
  `[result] ++ also` into `[Rax, Rdx]` as one parallel move
  (`move_outputs`/`outputs_check` already take lists). The epilogue reloads
  only callee-saved registers and moves RSP, so RDX survives it as RAX
  does. The contract at the function's label gains a twin
  (`CalledBoth`/`AnsweredBoth`): entered where `RunsBoth(r1, r2)` holds, it
  returns with RAX = r1 and RDX = r2. It is proved by the same
  `function_body`/`function_closes`, generalised from "RAX holds the
  answer" to "the registers hold the outputs".
- Calls: a call inside a program still reads RAX alone, so a call of a
  function with `also` stays refused until `Call` names several results
  (`issues/function-ir-multi-word-calls.md`). Only the program's entry
  function returns two words, which is the shape a Rust caller sees.
- The generator lowers a `Named(i)` result whose fields are two `Word(64)`s
  to its two ports, publishes `f::agrees` for the first field and
  `f::agrees_also` for the second, and `compile-x86` states both in the
  certificate's answer.

**Built (2026-11-19).** As designed, with these names. The closing moves
the outputs by `File::move_results` (in order, or in reverse where a later
word sits in an earlier word's register), and the program-level theorem is
`compiled_returns_both` (function_ir_compile), read by a certificate as
`Prog::ComputesBoth` through `compiled_computes_both` (function_ir_correct);
the optimizer is not run over such a program, since its rewrites keep only
the first word. In rt, a result passes the boundary when it is `Ty::Out`
(`Ty::Edge`, or a record of two `Word(64)` fields): `Fun::code_of` names the
second field's port in `also`, `Fun::lower_sound` reads the first word
(`Ty::out_reads`) and `Fun::lower_sound_also` the rest (`Ty::also_reads`,
`Ty::AnswersAlso`), both proved once. The reflector meets records as it
meets reprs (`rt_with_reprs` reruns the walk with the record added, its
`RecInfo` built from its constructor and its fields' projections, both round
trips `refl`). Linking: `program_linked_also` and `Compile::root_also`, with
the instance's agreement on the second word `Setup::agrees_also` (`plain_agrees_also` before loop-combinator-design §6.6). The
generator publishes `f::agrees` for the first field, `f::agrees_also` for
the second, and `f::fields`, the fields' names, which `compile-x86` spells
the answer with. Probes: `lib/_tests/native/runtime/runtime_two_words_tests`
and `…_refused_tests`; `examples/x86-native/two_words.hthr`, run from C
(`native_program.rs`).

**An enum as its tag.** A payload-free enum (`PortKind`) is held in one word
as its constructor's index (§7.2). A `match` on it is a new rt node `Pick`
whose meaning is the enum's own eliminator over the arms, so the pin stays
`refl`. It lowers to a chain of compares against the tags, with the last
arm as the default. The contract covers only real values: `f::agrees`
quantifies over the enum and passes its tag, so nothing is said of a word
that is no tag (no clamping, no junk value). An enum result stays refused
until a caller needs one.

**Built (2026-11-20).** As designed. In rt, `Ty::Enum(i)` names entry `i`
of the type table, whose `RecInfo.alts` is the enum as an `EnumInfo`: its
type, its last tag, `of` (a tag to its constructor) and `pick`, the enum's
own `match` over arms indexed by tag, with the laws `picks`, `of_tag` and
`tag_of`. An enum is a parameter (`Ty::Param`) and nothing else: it is no
`Edge`, `Out`, `OneWord` or record field, so an enum result, an enum
passed to a call and an enum field stay refused. `Tm::Pick(i, c, arms)`
means `alts.pick` at the arms read with each constructor bound as
variable 0; its arms test variable 0 against each constructor but the last
in turn (`Op::TagIs(i, k)`, a `Const` and an `Equal` of the tag word,
under a `Let` and an `If`), the last arm the default. Both are proved
sound once in `rt_lower` (`Tm::pick_sound`, `Tm::tag_sound`). The word
held for an enum is exactly a tag (`Ty::Holds` at `Enum` is
`EnumInfo::Names`: the word is the value's tag, and at most the last), so
no proof reads a word that is no tag; on one the code falls through to the
last arm, which no contract states.

The reflector meets an enum as it meets a record (`rt_enum_marker`,
`RecEntry.alts`), before its definition would unfold to the sums the
kernel holds it as, and reads a `match` on one as a `Pick`
(`rt_pick`). `Arms` answers a `match` on a type of any number of
constructors with no fields (the elaborator's case tree read back,
`case_tree_arms`). The generator builds each enum's `EnumInfo` with
`EnumInfo::of_ctors`: `pick` is a plain `match` on the value whose arm
`k` is `a(k)`, which the new host request `Branches` builds through the
elaborator's own `match` (the `Cases` request's split carries an
equation, so its term is not the source's), so that the source's `match`
is `pick` at its arms by conversion and the pin stays `refl`. The laws are
by cases, each branch `refl`, and the tags are checked by evaluation.
`f::agrees` quantifies over the enum itself and passes
`RecInfo::enum_word` (its tag word): the instance's agreement is at what
the word reads back as, and `RecInfo::enum_agrees` rewrites it to the
value, from `EnumInfo::of_ctors_tag_le` (every tag is a constructor's) and
the last tag below 2^64 by evaluation. `compile-x86` quantifies the
certificate's `_returns` over `RecInfo::enum_at` and passes the tag word;
it states no `_implements`, which is over every word. An enum beside a
record result of two words, or in a function lent spans, is refused as
not stated yet. Probes: `lib/_tests/native/runtime/runtime_enum_tests`
(two enums, a `match` inside another's arm, words beside the enum) and
`…_refused_tests`; `examples/x86-native/enum_tag.hthr`, called from C as a
C `enum` (`native_program.rs`). Ledger row `port_weight` is flipped.

**An enum result (built 2026-11-20).** A function may return an enum, as
its tag word, and build one: the reflector reads a constructor of an enum
as `Lit(Enum(i), k)`, `k` its index (an enum the walk has not met is added
by the marker, as a parameter's is), which means `alts.of(k)` and lowers to
one `Const` of `k`, checked to be at most the last tag. `Ty::Out` covers an
enum whose last tag is below 2^64. The word returned is the word held,
with nothing added: as first built it was clamped at the last tag, because
a program was linked as a function on every word; linking at admitted
words (below) removed the clamp. `f::agrees` states the tag word of the function's value
(`RecInfo::enum_word`), and so does the certificate's `_returns`; with no
enum parameter, `_implements` is stated too, over every word. Probes: the
enum-result section of `runtime_enum_tests` (a constructor chosen by
`if`, an enum to an enum, a parameter returned, and a word that is no tag
returned as it came, outside every contract); `tok_settle` in `examples/x86-native/enum_tag.hthr`,
called from C, which is `native_program.rs`' enum test now.

**An enum passed to a call (built 2026-11-20).** A call passes an enum
as its tag word: `Ty::Held` covers an enum, and the callee, whose
agreement is at every word (`Ty::Answers`), reads the word as the
constructor it names (`EnumInfo::read`), which is the value the caller
holds (`Ty::held_reads`: the word is its tag, and `of_tag`); the word
held is admitted (`Ty::holds_admits`), which the callee's agreement takes. A
constructor built in the body is passed the same way. Calling a function
that returns an enum stays refused: the caller would hold the callee's
tag word, which needs every value's tag to be at most the last
(`EnumInfo` has no such law yet, and the generator's shape table, whose
enums are bare indices, could not meet one). Probes: the call section of
`runtime_enum_tests` (an enum passed twice, a constructor built and
passed, two enums and a word passed to a callee matching on both).

**`match h:` on an enum (built 2026-11-20).** A `match h:` elaborates to
the convoy (the match at a convoyed motive applied to `refl`, each arm a
function of the equation), which does not convert with a plain `match`,
so `EnumInfo` carries the enum's convoy beside `pick`: `convoy`, built by
the `Cases` host request (the elaborator's own convoy) with arm `k` the
`a(k)` of the arms, and its law `convoys` (it chooses the tag's arm), by
cases with each branch `refl`. `Tm::Pick` carries `eq`, which `match h:`
sets: its meaning is `EnumInfo::choose` (`pick` or `convoy`), and its
lowering and its proof are the plain match's (`EnumInfo::chooses`). The
arms are read under their equation, which no arm's runtime data reads, as
`IfEq`'s are. Probes: the `match h:` section of `runtime_enum_tests` (its
pin by `refl`, and one beside a plain `match` returning an enum).

**Linking at admitted words (built 2026-11-20).** A function's agreement is
stated only at the words its contract admits, and the program is linked
the same way, so no enum word is ever clamped. `Ty::Admits(tys, x)` is the
admitted word of a code: at `Enum(i)` the word is at most the last tag, at
any other code `True`; `Ty::admits` is its `Bool` (a list of `Type`
predicates would sit a universe up) with `admits_sound`/`_complete`, and
`AdmitsAll`/`admits_all` are a parameter list's. `Ty::Answers` and
`AnswersAlso` ask it of each enum parameter (`Ty::Given`: an enum's word
binds the premise, any other code's binds nothing, so an agreement over
words alone reads as before; `Ty::given`/`given_at` introduce and use it
at a parameter not known), and
`Fun::lower_sound` reads the entry with it (`Ty::entry_holds`): an enum's
word that is admitted names the value it reads as (`EnumInfo::Names`,
which is now `Ty::Holds` at `Enum`). Inside the body every word held is
admitted (`Ty::holds_admits`), so a call passes its callee's premise.

`program_linked_files(functions, arities, admits, sources)` states each
function for any `call` agreeing with the sources at admitted words
(`Answers::Agree`), on admitted words; `program_linked_files_sources` gives
that agreement for the program's own evaluation. The generator carries one
`Bool` predicate per function (`f::admits`, `Compile::admits`, read by
`link_admits`), and `Compile::part`/`root_also` build an instance's
`CallsAgree` from the partial agreement by `link_own`: index 0 (the
function itself) from its own table, every other index from the call. The
certificate's entry theorem passes `link_admits(f::admits)`; the enum
words it quantifies over are admitted by evaluation
(`Ty::enum_word_admits`). A function with no enum parameter admits every
word (`Ty::all_open`), which is how `Compile::spanned` keeps its statement.
`Ty::clamp`, `clamp_reads`, `Fun::entered_below` and
`program_linked_also` are gone, and a word that is no tag returns as it
came (`shade_same_past`), outside every contract.

**Enums whose constructors carry fields (built 2026-11-20).** An enum
whose constructors carry words, bits or counts (`Pocket { Empty,
Holds(n: u64) }`) is held as its tag word and then its payload's slots:
every constructor's fields in turn, constructor `k`'s from slot
`EnumInfo.lo(k)`, `arity(k)` of them (`EnumInfo.slots`; the layout is the
concatenation, so a slot belongs to one constructor and another
constructor leaves it at its default). `EnumInfo.of(n, t)` builds
constructor `n` from a tuple of every slot, reading its own;
`pick`/`convoy` hand an arm its tag and the tuple; the laws `tag_of` and
`fields_of` (`Ty::keep`, the constructor's own slots kept and the rest
defaults) are by `refl` at any tuple, and an enum without a payload
passes them as before. `Ty::Holds` at `Enum` is the tag word at the port
(`EnumInfo::Names`) and the slots from the next port on, read by the
record fields' machinery (`Ty::FieldsHold`).

In rt, `Tm::Inject(i, k, args)` is a constructor applied to its fields:
it lowers to a `Const` of the tag and a move of each field into its slot,
the other slots their codes' defaults. `Tm::Slot(i, j, of)` is an arm's
read of slot `j` of the enum held at `of`, which is no code: the slot's
port. The reflector reads a constructor with fields as an `Inject`, and
an arm's field (the elaborator's projection of the constructor's
payload, which `View` now shows as `HField(payload, "<k>")`) as a
`Slot`. The generator builds `pick` and `convoy` through the `Branches`
and `Cases` requests, whose split now reports each arm's fields as its
pattern binds them (`Branch.fields`, the arm's aliases into the
payload), so arm `k` is `a(k, t)` at the arm's fields in their slots and
the source's `match` is `pick` at its arms by conversion.

A function returns an enum whose payload is one 64-bit slot as its tag
word in RAX and the slot in RDX (`Ty::Out`, `Ty::also_ports` the slot's
port, `Ty::rest_words` = `RecInfo::enum_rest`), which is how System V
returns a C structure `{ tag, value }`; `f::agrees_also` and the
certificate's `ComputesBoth` state the second word. Probes:
`lib/_tests/native/runtime/runtime_enum_payload_tests` (constructors of
none, one and two fields, a `match h:`, a bit field, the result in two
words) and `…_refused_tests`; `examples/x86-native/enum_payload.hthr`,
read from C as a structure (`native_program.rs`).

**Parameters of several words (built 2026-11-20).** A parameter takes
its code's words in turn: an enum's tag word and then its payload's
slots (`Ty::span`, `RecInfo::enum_words`), every other code one word.
That is the order System V passes a C structure of integer words by
value, so `f(a, p, b)` with `p: Pocket` is `f(a, p.tag, p.value, b)` from
C, and a structure `{ tag, value }` passed by value lands in the same two
registers. An enum is a parameter where every slot is a 64-bit word
(`Ty::Passes` at `Enum`: its tag below the last and `Ty::Words(slots)`),
so every word the caller passes for a slot is a value of the field.

The word-level contract is stated at the codes' words, not at one word a
parameter. `Ty::Takes(p, tys)(K)` replaces `Ty::Given`: a word code hands
`K` its word and the value cast from it, an enum hands `K` its words at
every value `v` (`RecInfo::enum_words(v)`) and `v` itself, so the
contract quantifies an enum by its value and never names a word that is
no tag. `Ty::Answers` chains `Takes`, appending each parameter's words.
The other direction reads the values back from the words:
`Ty::read_words` (a word cast, or an enum's `of` at its tag and slots),
`Ty::AdmitsAt` (an enum's first `span` words are its own `enum_words` at
what they read), and `Ty::takes_at`, which gives `K` at the first `span`
words and what they read wherever they admit; `Ty::Taken` is the pair of
the two, so a proof generic in a code (`answers_of_admitted`,
`answers_at`, `curry_answers`) has one case lemma (`takes_intro`,
`takes_at`) instead of a case split.

A function's word ids are consecutive, a parameter's first id its port
(`Ty::ids`, `Fun::word_ids`), so `Ty::Holds` at `Enum` (tag, then slots)
holds at the entry with no move: `Fun::entry` steps by `Ty::span`, and
the entry proof (`entry_step_holds`, `Ty::FromWords`) reads each
parameter from its own words (`Ty::extend_words`, `apply_words`,
`uncurry_words`; loops and spans keep their one word a parameter, as
`Fun::param_ids` and `Ty::extend`). The generator states `f::agrees` and
`f::agrees_also` at `RecInfo::enum_words(v) ++ rest` for an enum
parameter (`runtime_word_tails`), linking (`Compile::arity`) counts words
(`Ty::spans`), and `compile-x86` reads that count from the shape probe,
quantifies the certificate's theorems by parameter and passes the words
(`words_enums`). An enum parameter and a two-word result now go
together. Probes: `pocket_n`, `shape_scaled` (five words) and
`pocket_add` (an enum in and out) in `runtime_enum_payload_tests`;
`diff_or` in `examples/x86-native/enum_payload.hthr`, called from C with
the structure by value (`native_program.rs`).

Still refused (calls of several words and results past one slot were
built next, §16.17): a slot that is a bit or a count in a parameter (its word
would not be every value of the field), a call of a function taking or
returning several words (a call passes one word an argument and reads
RAX alone, `issues/function-ir-multi-word-calls.md`), a payload past one
slot as a result, and an enum as a record's field. An enum as a record's
field is held as its tag in the record's slot: `Ty::Flat` at `Enum` is
the tag, a `Nat`, the record's `mk`/`get` convert by the enum's
`of`/`tag`, and its round trip is stated at tags below the last (what
`FlatHolds` at the field says), so the table needs no strata; a field
that is an enum with a payload waits for the record to hold the payload's
slots inline.

A C enum is an `int`, whose register's upper 32 bits System V leaves
unspecified, where the contract passes the tag as a whole 64-bit word.
Compilers write the 32-bit register, which zero-extends, so callers work
in practice; the ABI's own contract is a C `datarepr` of the enum (a
discriminant table read through a 32-bit `Resize`), of which this default
tag word is the derived case.

### 16.17 Several words across calls, records as parameters, and `Bool` (built 2026-11-21)

Minus (2026-11-20): make several words work across calls, `Bool` beside
words, and enums, without a second mechanism for each.

**A call's answer is a list of words.** `Call(callee, args, result, also)`
names the ports its words past the first land in, as `Function.also` does
for a function's own result. `Answers` gives a list of words and
`Function::eval` is the first of `Function::eval_words`; the evaluator,
the run over buffers, the stages and the replay carry every word
(`Ending.rest`, the `rest` argument of `Effects`). The lowering answers a
function's words past the first in the answer registers after RAX (RDX,
RCX, RSI, …), which is System V's two-word return extended inside a
program; a call site's contract is `AnsweredBoth`, the old
`AnsweredOver` and the rest words in their registers
(`Site::answered_framed`). The entry's separate two-word contract folded
into this one. `compile-x86` still exports at most two words, RAX:RDX,
since that is what a C caller reads back (`runtime_shape` refuses more).

A call is defined only where it names as many words as its callee
returns (`StructuredRegion::defined_over`), so a program's totality now
reads its callees' counts. Read off the callees themselves, a function
that calls every other one (the lexer's dispatch) evaluated each of them
inside one theorem and ran past the kernel's budget. The certificate
instead checks calls against a table of counts, as the scan checks them
against the arities: `program_total_at(functions, outs)` asks each
function for its own entry and reads its callees' from the table
(`linked_outs`), one theorem per function, and `program_total_at_total`
gives `program_total`. `compile-x86` reads the table off the published
program with the shape probe (`{prefix}_outs`).

**rt: one code of words, both ways.** A parameter already took its
code's words in turn (§16.16, `Ty::span`); a call now passes them the same
way (`Ty::Sent`: a word, or an enum whose slots are words, at
`p.ids(tys, q)`), and reads back a result at its port and the ports after
(`Ty::Back`: a 64-bit word, a record of 64-bit words, an enum with word
slots, or a `Bool`). `Sig::Sends` is the pair, and `Tm::CallsAgree` is
premised on it, so a callee's agreement (`Ty::Answers`, at its
parameters' words) is the caller's by `Ty::AnswersWords`/`result_words`.
A result of any number of words is `Ty::Out` (`WordsOne` fields, `Words`
slots): a record of three words and an enum of three slots are returned
to a caller, and only the entry is held to two. The span/effect world
(`FTm`) keeps one-word calls (`Tm::word_args`, `Tm::called_word`); its
callees read spans, which no multi-word code carries yet.

**A record of words is a parameter, a word a field.** A record whose
fields are 64-bit words is passed in its fields' words, in order
(`Ty::span` is its field count, `Ty::ids` its fields' ports), as System V
passes a C structure of integer words by value: two `{ low, high }`
structures land in RDI, RSI and then RDX, RCX. A contract quantifies a
record's words one field at a time (`Ty::TakesFields`) and reads the
record they build (`Ty::read_words` is `mk` of the fields read off the
words), so every word list is admitted and the proofs need nothing about
the fields' codes; that is the difference from an enum, which is
quantified by its value because not every word is a tag. A record of one
word, which is how a type held by its `datarepr` crosses
(`Ty::OneWord`), reads exactly as before (`Ty::fields_one_to`/`_from`).
The entry binds a record with no move (`Ty::record_from_words`), and a
call passes a record of words held at its ports (`Ty::Sent`,
`Ty::takes_holds`). The generator states `f::agrees` at the record itself
(`RecInfo::record_words`, a record parameter's binder its own type) and
the statement converts to the evaluated one by the record's η, so no
rewrite is needed. `compile-x86` reads which parameters are records of
several words from the shape probe and quantifies the certificate by
record (`RecInfo::record_at`); like an enum's, such a certificate states
no `_implements`. A record parameter in a function lent spans was refused
as not stated yet (§16.18 states it). Probes: the record-parameter section of
`runtime_two_words_tests` (taken, taken and returned, and called twice
from one function); `add_wides` in `examples/x86-native/two_words.hthr`,
called from C with two structures by value (`native_program.rs`).

**`Bool` is a narrow word of width one.** At the entry a `Bool` parameter
is the lowest bit of its word, as a `u8` is the low byte of its word
(§16.15): `Resize(64, 1)` in, `Resize(1, 64)` out, so `True` returns 1 and
`False` 0, and a word above 1 passed as a `Bool` reads its lowest bit
(the contract states that: `runtime_bit_low`). `Ty::Narrowed` packs what
the entry needs of a narrowed parameter (the word bound, its bound, and
`Ty::Holds` after the resize) so a `u8` and a `Bool` share one proof
(`Ty::word_narrowed`, `Ty::bit_narrowed`). A call reads a `Bool` result
back the same way: the callee's word is held at every width
(`Valuation::bind` sets each from the 64-bit word), and its width-one
reading is the value (`Ty::bit_back`). `Sig::at` past the end is now a
signature returning lines, which no call reads back, since a `Bool`
default would be one. The x86 lowering learned the two nodes this
needs: a `Resize` from a word to one bit settles the register to its lowest
bit and retags it as the bit (`File::resize_to_bit`), and a one-bit `Move`
copies the register (`File::bit_copy`), each proved where the lowering's
other cases are. `compile-x86` states a `Bool` through `runtime_bit_low`
and `runtime_bit_wide`, so a C caller passes and receives a C `bool`
(`examples/x86-native/bools.hthr`, `native_program.rs`).

**Still refused, and how each would go** (`issues/runtime-fn-narrow-call-args.md`;
§16.18 builds the first, and the bit slots of the second).

- *A narrow word or a `Bool` passed to a call.* The callee reads the low
  bits of a 64-bit word, so the caller widens first: `Tm::call_args`
  would emit a `Resize(w, 64)` before the call for each narrow argument
  and pass the fresh port, threading `next` past them, with the proof
  the entry's in reverse (`Ty::widen_by`). It is the same node the entry
  closes with, placed before the call.
- *A slot that is a bit or a count in an enum crossing the boundary.* A
  bit slot needs the width-one reading at its port (the `Bool` result's
  proof, per slot); a count slot is a `Nat`, whose word round-trips only
  below 2^64, so its contract needs a premise that the value fits, which
  no caller states yet.
- *An enum as a record's field.* A record's field is one port
  (`Ty::Flat` is free of the type table), so an enum field holds its tag
  alone; one with a payload waits for the record to hold the payload's
  slots inline, at which point a record and an enum are both "a code of
  several words" and share `Ty::span`.

Probes: the call sections of `lib/_tests/native/runtime/runtime_two_words_tests`
(a record of two and of three words read back and summed, a record passed
and returned) and
`runtime_enum_payload_tests` (an enum with a payload built, passed, read
back and matched, at two sites); the `Bool` section of
`runtime_narrow_tests` (a `Bool` result, a `Bool` parameter choosing
between words, both together, and a `Bool` read back from a call and
branched on).

### 16.18 Narrow slots, narrow arguments to a call, and records lent spans (built 2026-11-21)

Minus (2026-11-21): fix the pieces §16.17 left refused.

**A slot is a word, a narrow word or a bit, and crosses in one word.** A
record's field and an enum's payload slot are each one port of the code
(`Ty::Flat` is free of the type table), so a `u8` field or a `Bool` slot
needs nothing a parameter of the same type did not already have: its word
holds the value in its low bits, zero-extended (`Ty::flat_word`), and the
value is read back from those bits (`Ty::word_at`; for `Bit`,
`BitVec::ofNat(x.toNat(), n:=1).head_bit()`, the `Bool` parameter's
reading). `Ty::Slot` names what a slot may be (`Word(w)` with `w = 64`
or `w < 64`, or `Bit`), `Ty::Slots` a list of them, and
`Ty::slot_narrow`/`slots_narrow` whether any needs the low-bits reading.
`Ty::slots_round` is the one fact every direction uses: reading the words
a value of slots writes gives the value back. Records and enums both take
`Slots` where §16.17 took `Words`, so every proof that was stated for word
fields is now stated once for slots (`Ty::words_slots` turns an old
premise into the new one).

**The same four directions, a node per narrow slot.** Each place a word
crossed (§16.17) a narrow slot adds the one node the parameter of its type
already used, and a wide slot keeps its port:

- *Sent to a call* (`Tm::send_slots`): a narrow slot is widened by
  `Resize(w, 64)` into a fresh port before the call, a wide one passes its
  own port. A narrow word or a `Bool` passed as a whole argument is the
  one-slot case of this (`Ty::Sliced` covers a narrow word, a bit, and a
  record or enum with a narrow slot; `Sendable` is `Sent ∨ Sliced`), so
  `calls_digit` compiles.
- *Read back from a call* (`Ty::Back`): the callee's word is bound at
  every width (`Valuation::bind`), so a narrow slot reads its value off the
  port with no node (`Ty::BoundAt`, `Ty::bind_bound`).
- *Returned* (`Ty::widen_fields`): `Resize(w, 64)` for a narrow slot and
  `Move(64)` for a wide one, into fresh consecutive ports, so a result's
  words are the slots' words in order (`Ty::widen_slots_sound`).
- *Taken at the entry* (`Ty::entry_slots`): `Resize(64, w)` for a narrow
  slot, `Move(64)` for a wide one. `Ty::Narrowed` packs what the entry needs
  of each narrowed parameter, now one case per kind (`word_narrowed`,
  `bit_narrowed`, `record_narrowed`, `enum_narrowed`).

A count slot is still refused: a `Nat` round-trips through a word only
below 2^64, so it needs a premise no caller states. A count *result* is
refused for the same reason (`call_of_count_refused`).

**The generator states a record parameter at its value.** A record of word
fields converted to its read-back form by η (§16.17); a narrow field's
round trip is `Ty::slots_round`, not conversion, so `f::agrees` at a record
parameter goes through `runtime_record_agrees`, the record twin of
`runtime_enum_agrees`. A record result's fields are stated as the words
they are returned in (`runtime_result_fields`: `runtime_wide(w, r.f)` for
a narrow field, `runtime_bit_wide(r.f)` for a bit).

**Records and enums in functions lent spans.** The lent branch of the
generator now quantifies enum and record parameters by value as the unlent
one does (`runtime_at_enums` under the span's reference), so
`f::agrees_over(f, place, length, t)` holds for a record `t` of slots or an
enum with a payload; the refusal "takes an enum or a record of several
words and is lent spans" is gone (`token_peek`, `flag_peek` in
`runtime_slots_tests`).

**At a C boundary.** `compile-x86` passes a record a word a field. C lays a
structure's fields in eightbytes, and System V passes an eightbyte in one
register, so the two agree exactly when no two adjacent fields are both
narrow (a narrow field followed by a 64-bit one starts a new eightbyte; two
narrow fields side by side share one). `Ty::slots_share` is that test, and
`compile-x86` refuses a record parameter or result for which it holds,
rather than certify a layout no C caller uses. A record result of two
fields with a narrow one is stated as its zero-extended words (the shape
probe reads the result's field widths, `{prefix}_field_widths`), which is a
valid C return of `{ uint8_t; uint64_t }`. A record parameter is quantified
by value (`RecInfo::record_at`), so a narrow field's word is stated at its
zero extension; a C caller that leaves garbage above a `uint8_t` field is
outside what the certificate says, where a narrow *scalar* parameter is
stated at every word (`runtime_low`).

**Still refused, and how each would go.**

- *An enum as a record's field.* Built in §16.19.
- *A result of more than two words exported to C.* System V returns such a
  structure through memory: the caller passes a pointer in RDI and expects
  it back in RAX. The machine code already returns every word in the answer
  registers (`Prog::ComputesBoth`); the export needs an entry that shifts
  the arguments one register up, calls the function, stores the answer
  registers through the pointer and returns it, with a contract that says
  memory changes exactly at the pointed-to words (and that they lie apart
  from the stack's room). That is a new machine-level contract, proved once
  for every word count, not a per-function proof.
- *A count slot*, above.

Probes: `lib/_tests/native/runtime/runtime_slots_tests` (a record with a
`u8`, a `Bool` and a word built, passed, returned and read back across
calls; an enum whose payloads hold a `u8`, a `Bool` and a word; a `Bool`
payload; both kinds of parameter in a function lent a span), the call
section of `runtime_narrow_tests` (`calls_digit` and the other narrow and
`Bool` arguments), and `count_result_world` in `rt_lower_tests`.

### 16.19 An enum as a record's field: the table split (built 2026-11-21)

Minus (2026-11-21, "Everything in one PR"): a record holds an enum, done
when one is returned from one runtime fn and matched in another.

**The table is two tables over one numbering.** `rt`'s `Table` is
`{ ens: Nat → EnumInfo, recs: Nat → RecInfo(ens) }`: an entry is an enum
or a record, and the other table holds nothing there (`EnumInfo::none`,
`RecInfo::empty`). The enums come first in the sense that matters, by
dependency: `RecInfo` is indexed by the enums, and a record's field tuple
is `Ty::Flats(fields, en := Ty::types(ens))`, where `Ty::Flat`'s `Enum(j)`
is `en(j)`, the enum's own type. Everything that reads a table without
enums uses the default `en := Ty::no_enums`, so an enum's payload slots
and every word-only record read exactly as before. `RecInfo::of_enum` and
`RecInfo.alts` are gone; `X.tys(i)` is `X.tys.recs(i)`, an enum's info
`X.tys.ens(i)`.

**Which enums a record may hold.** Only an enum without a payload whose
tags fit a word (`Ty::EnumFieldOk`), so that the field is its tag word and
nothing else. `RecInfo.fits` carries this, as
`Ty::check_enum_fields(fields, ens).is_some().IsTrue()`, which is
`trivial` by evaluation at a table's closed fields (the generator writes
`trivial`, and refuses an enum with a payload by name first,
`runtime_check_enum_fields`). A generator's shape table, whose fields are
not closed when `runtime.hthr` is checked, gets its `fits` from
`Ty::fitting_by`: the fields themselves when they fit, otherwise a field
every judgment refuses.

**The lowering holds a record as its leaves.** A record's field is one
port; an enum field's port holds its tag word. Rather than thread the
enums through every judgment, the lowering reads a record through
`Table::fields(i) = Ty::leaves(recs(i).fields)` (an enum field's leaf is
`Word(64)`), `Table::get` (a value's leaves: `Ty::leafs`, an enum to
`BitVec::ofNat(tag)`) and `Table::mk` (a record built from leaves:
`Ty::unleafs`, a word read back by `EnumInfo::read`). `Ty::Holds` at
`Named(i)` is `FieldsHold(tys.fields(i), …, tys.get(i, v))`, so every
proof about word and narrow fields is unchanged. The two round trips:

- `Table::back` (`mk(get(v)) = v`) holds of every table record, from
  `fits` (`Ty::unleafs_leafs`: an enum field's tag word reads back as it,
  `EnumInfo::read_tag`). Results and call read-back use it.
- `Table::round` (`get(mk(t)) = t`) holds only of a record without enum
  fields (`Ty::NoEnums`): a word that names no constructor does not come
  back. What needs it is the entry, which reads a parameter's words from
  a caller, so `Ty::Param` asks `NoEnums` of a record parameter, and the
  generator refuses one by name ("takes `Tagged`, a record with an enum
  field"). A record held in one word asks the same
  (`tys.recs(i).fields = [Word(64)]`, so `Table::word_round`).

`Make` is lowered over the record's real fields (`Ty::FieldOne`: a
one-port code or an enum, moved by its tag word), and its moves hold the
leaves of the field values (`Ty::leaf_holds`, `Tm::MadeFields`); the
record's holding is then `Table::leaves_round`, `get(recs.mk(u)) =
leafs(u)`, which is `RecInfo.round` under `leafs` and needs no premise.
`Field` reads its port back at the field's code (`Ty::holds_of_leaf`: a
tag word at an enum field is `EnumInfo::Names` of the value, from
`EnumInfo::tag_word`), so a `match` on the field is the ordinary `Pick`.

**The generator.** A record's field types are read in the walk's mode
(`rt_no_field_records`): an enum a field holds that the walk has not met
stops it and is added to the table, as a body's enum is, so `runtime_reads`
reads the records' shapes inside `rt_with_reprs`. The certificate's table
is `Table::of(ens, recs)`, its enums held in a hole of their own that each
record's `RecInfo(ens)` names. A record result's enum field is stated as
its tag word (`RecInfo::enum_word`, through `RtNarrow.tag`), and at a C
boundary `{prefix}_field_widths` reads it back as `ENUM_FIELD + j`, so the
certificate states RAX as the tag word of the field; C's `{ Light;
uint64_t }` reads its `int` from RAX's low half.

Probes: `lib/_tests/native/runtime/runtime_enum_field_tests` (`signal`
returns `Signal { light: Light, at: u64 }`, `signal_wait` matches the
field of the record a call returned), the `Tagged` refusal in
`runtime_enum_refused_tests`, and `examples/x86-native/enum_fields.hthr`
called from C.

### 16.20 A record of three words or more, returned through memory (built 2026-11-22)

Minus (2026-11-22, decision card): a record result of more than two words
crosses the C boundary as a real structure return, `R r = f(a, b)`, not
through an out-buffer the caller names. System V returns such a structure
through memory: the caller passes where it goes in RDI (the arguments
move up one register), and the callee returns the same address in RAX.

**The export is a function of the program.** `sret_export(callee, arity,
more)` (`lib/native/function_ir/function_ir_export.hthr`) is a FunctionIR
function appended after the `runtime fn`'s program as its root. Its
parameter 0 is the structure's address, the others the callee's words; it
calls the callee, stores each word it returns into the structure with one
8-byte store (`WideStore(8)`), and returns the address.
Nothing about it is generated per function: its run is one theorem over
every callee, arity and count of words (`sret_export_runs`): the program's
run returns the address and leaves the callee's words in buffer 0, eight
bytes each, little-endian (`put_words`).

**A span lent by its address alone.** The structure is the export's
buffer 0, but C passes no length. `Function.fixed = Some(Fixed(port,
length))` says so: the function is lent a span whose length is the
constant its body's first node sets (`Const(64, port, length)`), and its
homes take the address from its parameter alone (`ArgsSized`). Since no
function calls such a root and its contract is not a callee's,
`emit_lent` refuses a fixed function and the root is emitted by
`emit_any` (`lower_program_sized`, `lower_program_sized_correct`). The
stores need no bounds test: with the index and the length both known
constants, `constants_below` makes the access known in bounds
(`File::bounded`, `File::span_bounded`).

**The callee runs over the export's file.** Its agreement was stated over
no buffers (`f::agrees`), so the generator now states it at every file
too, for a function of plain words returning a record of three or more
words: `f::agrees_at(xs…, b)` and `f::agrees_also_at(xs…, b)`
(`Compile::root_also_at`, `program_eval_also_over`). The certificate
instantiates both at the structure's bytes.

**The certificate.** `{prefix}_returns` states
`Prog::ComputesSret(machine, f, room, counts, arguments, words)`: at every
load and every structure lying where the stack does not reach (`Loan`
over `sret_lending`), of its size (`8 * words.len()` bytes), called with
the address and the arguments (`Stack::Passed`), the code returns the
address in RAX, keeps the callee-saved registers and RSP, stores only into
its room and the structure, and leaves the record's fields in it
(`Stack::AnsweredBoth` with `put_words`). It cites
`compiled_computes_sret`, which composes `compiled_returns_sret` (the
lowering's theorem with the export's run) with the generator's at-file
agreements (`program_answers_root`). The lowering is stated as
`lower_program_sized(...)`, from the earlier functions' emission and the
root's own (`lower_program_sized_emitted`). The callee program stores
nothing (`{prefix}_callees_quiet`), the whole program stores only into the
structure (`program_stores_within(…, [True])`), and is total.

**What C sees.** The signature line reads
`# signature: stats(word, word) -> [word; 3] in memory`. A field is a word
in the structure, so two narrow fields side by side, which C packs into
one eightbyte, stay refused as at two words (§16.18). The address takes
one of the eight words a call passes, so the function takes at most seven.

**Whole-word stores** (Minus, 2026-11-22: "store whole 8 byte words
too"). A wide store's leaf carries its size, `StoreSize { Four, Eight }`
(`function_ir_lower_reads`): four bytes are held as `Narrow(32)` and
stored by `MOV dword [base], r32`, eight are held as a `Word` and stored
by `MOV qword [base], r64` (`asm_word_store`, `Site::moves_word_store` in
`x86_64_stack_runs`). One lowering proof covers both sizes
(`wide_store_emits` over `StoreSize::moves`, `StoreSize::stored`, with
`buffer_bytes_store_word_eight` beside the four-byte law), so every
`WideStore(8)` lowers, not only the export's. The export stores each word
once; `stats` went from 203 certified bytes to 110.

What is not taken yet: a function taking enums or records (its at-file
agreement is generated for plain words), and another entry beside such a
root. Probes: `triple_agrees_at` in
`lib/_tests/native/runtime/runtime_two_words_tests`, and
`examples/x86-native/three_words.hthr` called from C.

### 16.21 Several words from a function over a span, a `Bytes(n)` or a laid record (built 2026-11-24)

Minus (2026-11-24): span functions answer several words, as plain
functions already do. A function over a span (`FTm`), a `Bytes(n)` or a
laid record answered one 64-bit word beside the span it leaves, so the
arena's `alloc` spelled `Full` as the word `2^64 - 1`.

**The plain conventions, unchanged.** A result of several words is
returned as §16.16-17 return one: the first word at the function's
result port, the words past it in `Function.also` (RDX, RCX, … inside a
program, RAX:RDX to a caller), `Ending.rest` in the run. A record of
64-bit words is its fields' words in order; an enum whose constructors
carry 64-bit words is its tag word and then its payload's slots. Nothing
is invented for spans: the meaning `FTm::sem` was already typed at any
result code, `Mutated<List<u8>, r.sem(tys)>`.

**What a span function returns.** `Ty::WordsOut` (rt_file_lower): a 64-bit
word, a record whose fields are 64-bit words, or an enum whose slots are.
Each word is a port the value is held at (`Ty::Holds` at `Named` and
`Enum` is the fields from the port on), so the boundary adds no node: the
code is the body's with `also := Ty::also_ports(result)` (`FFun::code_at`),
and `Ty::words_out_reads` reads the first word and the rest off the ports.
A narrow field or a bit slot, which the plain boundary widens
(`Ty::widen`), stays refused here.

**The statement: every word, at the boundary only.** `FTm::ended` and
`FTm::Answers` state the first word with nothing beside it. They are what
a callee inside a program and a loop's pass are held to, and the loop
layer (`rt_*_loop.hthr`) is proved against them at any result code, so
they are kept. The function's own boundary is stated by
`FTm::ended_all`/`FTm::AnswersAll`, which add `rest :=
Ty::rest_words(r, value)`; at a code with no words past its first the two
are one (`FTm::answers_all_of`, `answers_of_all`, premised on
`Ty::rest_words = Nil`). `FFun::lower_sound` and the class's `runs`
(`CompileSpan`) state `AnswersAll`; a loop's instance
(`compile_measured`, `compile_counted`) converts its one-word statement
with `Ty::word_rest`, and a link reads a callee's `AnswersAll` back as the
one-word `Answers` a call needs where the callee's result is one a call
reads (`Ty::returned_rest`). `CompileSpan::source`, `FTm::uncurried` and
`FTm::answers_all_at` are the all-words forms of what a link compares, so
a one-word function's run is spelled as before by conversion.

**What is published.** `f::runs_over` states a record's or an enum's run
as `FTm::ended_all(tys, r, rest, f(span, length, …))`, every word; a
one-word function's statement is unchanged (`FTm::end_of`).
`T::m::runs_held` and `f::runs_bytes` keep their shape with `R` the
result type (`Agrees<A, R>`, `Over<R>`, both already general).
The generator's reflection of a span function or of a function of a laid
record adds each record and enum it meets to the type table, as the
plain route does (`runtime_span_reflect_in`, `runtime_held_reflect_in`;
it was a loop's state alone), the function written out over its span
ends in `Ty::sem(r, tys)`, which is the type by conversion, and a
constructor with its fields (`Tm::Inject`) is written out as the enum's
own constructor.

**The arena** (`lib/native/runtime/arena.hthr`). `alloc` and `new_vec`
answer `Alloc { Got(base: u64), Full }`: its tag word and the base,
`Full` with its slot 0. A named enum rather than `Option<u64>`: it says
what the absence is, and the type table holds an enum by its own global
(a generic type applied has no entry). The laws are restated at the
outcome (`alloc_fresh` and `alloc_apart` at `got: alloc(a, size).value =
Got(base)`, `alloc_got` where it fits, `alloc_full` at `Full`), and the
sentinel `ARENA_FULL` is gone.

**Not taken yet**, each refused by name:

- *A compiled caller of such a function.* A call inside a span function
  reads one word (`FTm::call_sound` asks `Ty::Returned`), so the caller of
  `alloc` is a Heather function for now (`alloc_then_store` in
  `arena_laws_tests`). The plain route's `Tm::called` reads every word
  back (`Ty::Back`); the span route's `Tm::called_word` would do the same
  over `Writers`, with the record route's callee world
  (`HWorld::Runs`, one word) widened to the callee's result type.
- *A loop answering several words* (a loop's pass is the one-word
  statement): with the loop combinator's round 4.
- *A `match` on an enum inside a laid record's function* (`Tm::Pick` is
  not written out over the span yet), and an enum or record parameter.
- *`compile-x86` of a writer of several words* is refused rather than
  certified at its first word (`runtime_shape`); its certificate would be
  `Prog::ComputesBoth` over the written span.

Probes: `lib/_tests/native/runtime/runtime_span_words_tests` (a span
function returning a record and an enum, a laid record's `Got`/`Missing`
and a record beside the record as it was, a `Bytes(n)` returning a
record, each run and each published statement read at an open span), the
arena rows of `runtime_ports_tests` (the outcome and the code's two words)
and `arena_laws_tests` (a caller matching the outcome, and an arm that
reads a payload `Full` does not carry, refused).

### 16.22 Erased parameters of a plain function and a span writer: compiled written out (built 2026-11-25)

A plain function of words and a span writer that take an erased
parameter (a proof, an `Erased<A>`, §3.3) were refused: each is compiled
from the function itself, typed by its own signature (`Setup::compile`'s
`typed`), and a caller's table lists the callee as a function of its
words, so neither had room for a parameter the code does not take. They
are now compiled the way a laid record's function is: from the
reflection written out.

- **A plain function** (`runtime_erasing`): its reflection is written out
  as a closed function of the code's words, `f::words :=
  Setup::of_erased(f, λ xs… => …)`, each node as the meaning reduces to
  (`RtWriting::value`: an operator's `Op::sem`, a literal's `Tm::lit`, a
  value bound through `Setup::once`, a branch through `Setup::either`, a
  convoyed branch through `Tm::convoy`, a record's constructor and
  projections, an enum's constructor, a call of the table's entry by its
  global). `instance Compile(f::words)` is the ordinary plain instance at
  that term, and the world's entry 0 is the term. `f::reflects` states the
  meaning against `f` at a local for each erased parameter where `f` takes
  it, by `refl`; `f::agrees` (and `agrees_also`, `agrees_at`) state the
  program against `f` the same way, each checked by the one conversion of
  the written-out body against `f`'s (linear in `f`).
- **A caller** lists `g::words` where `g` published one (`rt_callee`), so
  the call `g(x, p)` with a found proof reflects as `Call(j, [x])`, and the
  caller's own pin compares `g(x, p)` with `g::words(x)` (the callee
  unfolded once per call site). The linker reads `g::words` back to `g`'s
  tables and instance (`runtime_erased_source`, `runtime_entry_id`), as it
  reads `T::m::bytes` back to `T::m`.
- **A span writer** takes the written-out path of a `Bytes(n)`'s function
  (`runtime_span_publish` with `meant` and `raw`, `f::bytes :=
  HWorld::of_record(f, …)`, so it needs `import runtime_data;`), and its
  `f::reflects` and `f::runs_over` are stated against `f` at the erased
  locals.
- **A function that takes none publishes exactly what it did**: its mask
  of erased binders is empty, the theorems' telescopes are
  `runtime_params_at`'s, and every statement is at `f`.

**Why the shadow failed and this does not.** The shadow tried first,
`f::erased := f::rt.meaning(world)`, put a meaning where the function
goes. The instance's pin at a neutral file then compared two meanings at
`World(…, [])` and `World(…, b)`, argument by argument, failed at the
file and unfolded both past the conversion budget; linking compared the
shadow with itself at two worlds the same way and exhausted the
address-space rail. A written-out term has no world in it: its pin is
the meaning unfolded once against a λ that names the same globals, the
conversion an ordinary function's pin already is, and the link meets
`Global(g::words)` as it meets any callee. No lemma that a function lent
nothing means the same at every file is needed, since no two meanings
are compared.

**Not built**, each refused by name: a loop or recursion taking an
erased parameter (`issues/loops-on-one-combinator.md` round 4); a plain
function lent a span or taking an enum or a record beside its erased
parameter, or whose body has a `match` on an enum, a fold or a byte of a
span (none is written out by `RtWriting` yet). Each is in
`issues/runtime-erased-written-out-shapes.md`; a function of a laid record
calling one of the record that takes an erased parameter is §16.23. `compile-x86` states an
export's agreement at its words, so an export that itself takes an
erased parameter is not certified yet (its callers are).

Probes: `lib/_tests/native/runtime/runtime_erased_tests.hthr` (a proof
after the words, an `Erased<List<Nat>>` first, two proofs around a let
and a branch, each at literal words and open ones; callers finding the
proof from a literal and from their own test, and one passing its own
proof on; a record function calling a plain one; a span writer's bytes
and its run at an open proof; controls: an erased value computed with, a
missing proof, a loop).

### 16.23 A function of a laid record calling one of the record that takes an erased parameter (built 2026-11-25)

A caller's held meaning names a record callee by its mark,
`Writer::runs(record, k, λ a ws => T::n(a, ws…))`, and what the mark owes
is `HWorld::Runs` at every record and every word. With an erased
parameter there is no proof to hand `T::n` at an arbitrary word, so the
shape of §16.22's caller was refused one level up. It is taken now the
same way: the callee is written out, here over its record.

- **The callee** (`runtime_held_words`, `HeldWriting::written`), a
  function of a laid record that takes an erased parameter, no record
  parameters and no read span and is not a loop, also publishes
  `T::n::words(t, xs…)`: its *held* meaning written out as a closed
  function of the record and the code's words. Each value is bound once
  (`HWorld::once`); a marked reader's read is the mark's field or element
  of the record at its operands' words (`Reader::read_at`), a marked
  writer's store the record with it set (`Writer::set_at`,
  `Writer::store_at`), a call of another function of the record that
  function at the record (`HWorld::after`), a branch `HWorld::either` or
  `Tm::convoy`, anything else as §16.22's `RtWriting::value` writes it.
  The span's place and length word are written as the word 0, which no
  held value reads; a body that read them would fail its pin. Beside it,
  `T::n::runs_words(own, t, length, xs…, holds)` is the same
  `FFun::held_agrees` as `runs_held` with the pin read against
  `T::n::words`. `runs_held` is published as before.
- **A caller** reflects the call with its erased arguments dropped
  (`rt_held_callee`, `HeldCall::words`); its mark is `λ a ws =>
  T::n::words(a, ws…)` (`runtime_held_spec`) and what it owes is
  `T::n::runs_words` (`runtime_held_ran`), which takes no proof. Its code
  calls `T::n::bytes` as before. Its pin meets `T::n::words(t, w…)` where
  the body has `T::n(t, w…, p)` and unfolds both once per call site; the
  fallback that makes each callee a parameter leaves such a callee a
  global, since its two names meet only by unfolding.
- **Why not the meaning itself as `T::n::words`.** Its pin against the
  held meaning at the theorem's span and length word would compare a
  meaning with a meaning at another span, environment by environment: the
  wall of §16.22's shadow. The written-out term has no world, environment
  or span in it.
- **A function that takes no erased parameter publishes exactly what it
  did**: the marks lists are the same items, and the writing runs only
  where the function takes an erased parameter. Where writing out or its
  pin fails, nothing is added and a caller is refused naming the callee.

Probes: `lib/_tests/native/runtime/runtime_erased_tests.hthr` (`Slots::get_first`
at literal operands, `Slots::bump` through a reader and a writer under its
own test, `Slots::get_on` passing its proof on and its own caller,
`Slots::get_at_first` passing an `Erased` datum on, the callees' `words`
pinned to them at a neutral proof; control: a missing proof) and the
ledger's `Arena::port_bump` and `Arena::port_first`
(`lib/_tests/native/runtime/runtime_ports_tests.hthr`), callers of the
arena's window `read` and `store`.

### 16.24 A record with erased fields: compiled as its laid field (built 2026-11-25)

The arena with typed handles (`lib/native/runtime/arena_handles.hthr`) is a
plain record around a laid one: `Heap { arena: Arena, claims:
Erased<Store<Claim>>, ok: HeapInv(arena, claims.value) }`, and its window
`Window { base, count: u64, key: Erased<Key> }`. Its functions now compile
(`issues/runtime-record-erased-fields.md`).

- **Which fields are erased.** The one recognition parameters already
  have (`rt_erased_param`), read at each field's type: `Erased<A>`, or a
  proposition. A proposition is a type the kernel finds irrelevant (`∥P∥`),
  or one by its form (`rt_is_logical_ty`, `rt_reflect.hthr`): an equation,
  a function type into one (`¬P`), an inductive whose constructors carry
  only propositions with none of several carrying nothing (a record of
  facts, `And`, `Or`, logic's `True` and `False`; never `Bool`), the order
  on `Nat`, or a definition that unfolds to one. So `ok: HeapInv(…)` and a
  proof parameter `valid: h.Valid(w)` (an equation) need no wrapper; the
  claims and a key are data and are wrapped. Widening the test is safe
  because it is untrusted: every statement holds at a local of each erased
  thing, so a function that computes from one fails its pin. It also
  turned a parameter of an equation, refused before, into an erased one;
  a call drops such an argument the same way (`rt_data_kept`).
- **The reflection** (`rt_held_reflect.hthr`). A record that is not laid,
  of one constructor, whose fields are one laid record and erased fields
  (at least one) is read as its laid field (`rt_held_wrapped`): its local
  `h` stays a local, `h.arena` stands for the record the span holds
  (`FieldLaid`, read through `Known::laid_local` wherever the walk asks
  whether a term is the record: a field read, a call's record, a record
  settled), and a read of an erased field as data is refused by name
  (`FieldErased`). The fields' types are read as a `match` on `h` binds them
  (`branches`), since a later field's type mentions an earlier one and such
  a record has no projection definitions; the laid field's term is that
  `match` closed (`rt_held_project`), which converts with `h.arena`. A body
  ending `Mutated(Heap(a′, c′, i′), v)` settles `a′` and never walks the
  erased fields' new values. A record parameter of 64-bit words and erased
  fields (`rt_held_unpackable`) is its word fields at consecutive levels
  (`FieldWord`), its erased ones `FieldErased`.
- **What is published.** `T::m::runs_held(own, h, length, xs…, holds)`
  takes the record whole, its record parameters whole and each erased
  parameter where the function does, and the span holds `h.arena`
  (`Holds(Arena::stored(), own, length, h.arena)`). The statement is
  `HWorld::through(T::m(h, …), λ r => r.arena)` (the laid field after,
  beside the value) for a function answering `Mutated<Heap, R>`, and
  `unchanged(h.arena, T::m(h, …))` for one that only reads; the code's
  words after the length word are the word parameters and the record
  parameters' word fields (`RtOwnArgs.es`).
- **Why the pin stays one conversion linear in the function.** The kernel
  unfolds `T::m` once; the projections of its result reduce by ι to the
  laid record's after and the value; from there it is the comparison the
  laid record's own function would make (here `Arena::read`'s or
  `Arena::store`'s mark, written out over the arena, §16.23). The erased
  fields' terms are dropped by the projection and never compared; nothing
  on the right has a span, a world or an environment, so no two meanings
  are compared (the wall of §16.22's shadow). The arena's three compile in
  about a second each.
- **A function of a record with no erased field publishes exactly what it
  did**: the new reading runs only for a record that is not laid, the
  marks, the code and every statement are built from the same terms
  (`RtOwnArgs.es` is the word locals there), and `FTm::Sem`, `HWorld`'s
  meaning and every reflected language are untouched (`HWorld::through` is
  a projection beside them).

**Not built**, each refused by name or left as an ordinary `fn`: an answer
carrying an erased field (`Heap::alloc`'s `Grant`, whose window holds its
key; `Heap::grow`'s `VecHandle`), a caller of a function of such a record
(a compiled `Heap` method calling `Heap::read`), such a record around a
laid record that takes parameters, and a loop over one. Filed in
`issues/runtime-erased-field-answers.md` and
`issues/runtime-erased-field-callers.md`.

Probes: `lib/_tests/native/runtime/runtime_erased_fields_tests.hthr` (a
field read, a read and a store through the laid record's functions at a
record parameter's word, a store that changes an erased field, each at
literal words and at open records and proofs, one in a checking position;
controls: an erased field computed with, read off a record parameter or
branched on, and a record with a field neither laid nor erased) and
`lib/_tests/native/runtime/arena_handles_tests.hthr` (`Heap::read`,
`store`, `reset` at literal words and open heaps; the stale window still
refused).
