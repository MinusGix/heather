# `spec fn`: specification-only functions

A view, a projection to an idealized model, a `Nat`-valued ghost helper or a
reference implementation exists for types, theorems and proof arguments. It
should never be compiled into a program by accident: either the program
computes something slower than intended (a `Nat` view of a word), or it ships
code the author meant only to prove the fast version against. `spec` says so
on the declaration, and the compilers refuse it.

**Status: built (2026-12-07).** Tests: `crates/syntax/src/parser.rs`
(`spec_*`, `a_class_spec_method_*`, `an_instance_block_may_open_*`),
`lib/_tests/lang/spec_fn_tests.hthr` (checking), 
`lib/_tests/lang/spec_fn_client_tests.hthr` (across an image, in `runtime
fn`s), `lib/_tests/lang/ownership/owned_spec_tests.hthr` (in `owned fn`s).

## 1. Surface

```heather
spec fn word_nat(x: u64) → Nat { x.toNat() }
spec def word_limit: Nat = 1000;
spec interface fn List::sum_view(self xs: List<u64>) → Nat { … }
```

- `spec` is a declaration flag (`Decl::is_spec`), contextual like `interface`:
  only the word directly before `fn`, `def` or `interface fn` is the
  modifier, so a function or binder named `spec` still parses.
- It is refused on `theorem`, `axiom` and `evidence theorem` (a proof is
  erased from every program already), on `meta fn` (it runs in the
  elaborator, never in a program), on `partial fn` (a computation by
  construction), twice, and under the `runtime` prefix (`runtime spec fn`
  asks for code from a function that says it is never compiled).

## 2. Classes and instances

```heather
class Measure<A> {
    spec fn size(a: A) → Nat,   // the field `size: (a: A) → Nat`
    spec weight: A → Nat,
    tag: A → u64,
}

instance Measure<Cell> {
    fn size(a: Cell) → Nat { … }        // a `spec fn`: it fills a spec field
    spec fn weight(a: Cell) → Nat { … }
    fn tag(a: Cell) → u64 { … }         // executable
}
```

- A class field may be written `spec name: T`, or `spec fn name(params) → T`
  for the field `name: (params) → T` (a `self` mark there is accepted and
  marks nothing: a class method is called through its class either way).
  The plain `fn` spelling is refused in a class body; a class field is
  otherwise `name: T`.
- The class records its spec fields (`ClassInfo::spec_fields`, its own and
  those an untagged parent flattens in), kept in its module image.
- An instance's block member that fills a spec field is a `spec fn` whether
  or not it says so; an instance block may open with `spec fn`.
- A literal instance field (`size := f`) is assembled from an existing
  global, which carries its own flag.

## 3. The rule

`spec` changes nothing the kernel sees: no second sort, no new typing rule,
no change to unfolding. A `spec fn` elaborates, computes under `refl`,
unfolds and is proved about exactly as the same `fn` would be, and any
declaration may mention it — an ordinary `fn` included. It is phase
metadata, kept by the semantic image (`put_decl`'s flag and
`ClassInfo::spec_fields`; the magic moved to `HTHMOD …\x2d`, `HTHIFC …\x26`)
so a client module sees it.

**The refusal is at compilation, where the compiler meets a callee.** No
compiler finds a function's callees by walking its kernel term. Each reads
the body it compiles through the host, and asks about a callee only where
the program computes with it:

| Compiler | Where a callee is met | What is asked |
|---|---|---|
| `runtime fn` (`rt_reflect.hthr`) | `rt_callee`, `rt_constant`, `rt_transfer` | `Lookup(f::rt)`, `Lookup(f::words)`, `Body(f)`, `Unfold(…)` |
| `owned fn` (`owned.hthr`) | `callee_sig_of`, `callee_of`, `conn_of` | `Modes(f)`, `Lookup(f::ir)`, `Unfold(…)` |
| `compile-x86`'s word reflector (`function_ir_source/program.rs`) | `Program::function`, a Bool helper's `body_of` | the definition's body |

Types are never reflected as calls, and both generators drop proof
arguments — `∥…∥` squashes, equations and other propositions — before they
read a callee (`rt_data_args`; `keep_args` over `is_proof_ty`). So a name met
there is one the program would run.

The host gates exactly those requests in a **compiling run** — a generator
run headed by `runtime` or `owned` (`COMPILING_PREFIXES` in
`crates/elab/src/host.rs`):

- `Body(f)`, `Modes(f)` and `Unfold(h)` at a `spec fn` head (`spec_gate`);
- `Lookup(f::rt | f::words | f::ir)` for a `spec fn` `f`
  (`compiled_artifact_gate`): the question "was this callee compiled?",
  whose "no" the generator would otherwise report as "an ordinary fn: mark
  it `runtime fn`", the wrong advice for a spec.

The gate ends the run (a protocol fault, not a refused answer the
generator could route around), and the declaration is refused with one
message (`names::spec_refusal`):

```
`runtime fn half_by_ref`: … `spec_fn_tests::half_ref` is a `spec fn`: it exists for
types, theorems and proof arguments, and compiled code may not compute with it. …
```

The word reflector (`Program::function` / `body_of`) refuses the same way.

**Zero cost in erased positions.** A spec named in a compiled function's
statement, a `∥…∥` argument, a `When` predicate, a theorem about it, or a
`by` block never reaches a gate: it compiles with no diagnostic and no code.

**Not a warning on ordinary `fn`s.** An ordinary `fn` calling a spec is not
itself compiled; it is a definition, and is policed when (and only if) a
compiler reaches it. Neither generator compiles an ordinary callee's body:
`runtime` requires a callee to be a `runtime fn` and `owned` keeps a
non-`owned` callee as its signature only, so the check at the callee
boundary is the whole reach.

## 4. Limits

- A call through a class dictionary the program holds as a value (a
  constraint parameter, not a resolved instance) is not seen by name; the
  compilers refuse such calls today on other grounds.
- The prefixes are matched by name: a generator re-exported under another
  name is not a compiling run until it is listed.
- A `spec fn` lowered by `decreases` or the mutual-recursion pass carries
  the flag on its own name; helpers the lowering mints for it do not, and
  are not reached by a compiled caller except through it.
