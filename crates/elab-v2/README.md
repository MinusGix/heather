# Heather elaboration v2

`elaborate(source)` parses one file and returns a checked `Module`.
`Module::extend(&ast)` handles further files with independent symbol tables.
It rejects parse errors before starting and commits declarations in order within each namespace.
On a type error the earlier prefix is still usable. Use `lookup` and
`env` for the absolute K1 IDs and their checked signatures.
`Module::extend_with(&ast, |decl| decls.push(decl))` also exports the
accepted K1 declarations in source order for wire replay. Opaque bodies
are available to the callback and stay opaque in the environment.

```rust
use heather_elab_v2::elaborate;
let m = elaborate("
    inductive Option(A: Sort) { None, Some(x: A) }
    fn get(implicit A: Sort, x: Option(A), d: A) -> A {
        match x { None => d, Some(v) => v }
    }
    theorem example: get(Some(7), 0) == 7 = Refl();
").unwrap();
assert!(m.lookup("example").is_some());
```

See [the data module](tests/data.hthr) for induction and polymorphic map,
and [the integration tests](tests/slices.rs) for the remaining thin slices.

## Surface conventions

- Bare `Type` means `Sort` at level zero. Legacy `j(proof, motive, base)`
  uses the same checking rule as `J(motive, base, proof)`. Local and global
  declarations take priority over both spellings.
- Functions are transparent. Theorems are opaque. Axioms are assumptions.
  Nested `namespace Foo { ... }` blocks publish names as `Foo::name`.
  Lookup tries locals, the current namespace, enclosing namespaces and
  finally the root. Constructor names must be unique in their namespace. Imports and
  visibility enforcement are outside this slice.
- `fn id<A>(x: A) -> A { x }` gives `A` an implicit type `Sort(?u)`.
  Open header levels become universe parameters. `<A: Sort>` fixes the
  level to zero. Supply a leading argument with `id<Nat>(0)` or infer it
  with `id(0)`. `{a, b: Nat}` introduces two implicit parameters.
- A single explicit header parameter can have a default, as in
  `fn pick(x: Nat, y: Nat := x) -> Nat { y }`. The default sees earlier
  parameters and globals in the declaration scope. Calls fill omitted slots
  after matching named and positional arguments. Use `pick(2)` to supply
  the default, or `pick(2, y := 4)` to override it. A bare function name
  retains its explicit parameters. Constructors still infer uniform parameters.
- Nat literals accept decimal, hexadecimal (`0x`), octal (`0o`) and binary
  (`0b`) digits with optional separators between digits. Each literal must
  fit the K1 unsigned 64-bit literal representation.
- An expected function type supplies the domains of `|x, y| body`, including
  inside dependent match arms. The surface forms `++`, `[T; n]`, `⟨…⟩`,
  `≈` and `¬` call the in-scope names `Concat`, `Vec`, `AnonCtor`, `Same`
  and `Not` respectively.
- `Sort` means `Sort(0)`. Level expressions support parameters, constants,
  constant offsets, binary `max` and holes. Use `@id.[u](A, x)` to supply
  all arguments. Named arguments fill header slots before positional ones.
  Each hole is fresh, including a named hole.
- Use `Pi(|x: A| B)`, `Sigma(|x: A| B)`, `(x, y)` in checking position,
  and `.0` or `.1`. The pair keeps its full expected type. Without an expected
  type, two inferable components give a nondependent Sigma. Use `x == y`
  for `Id`, `Refl()` with an expected equality, or `Refl(x)` to infer one.
  `J(m, base, path)` checks a motive over a fresh endpoint **and** path.
  The other primitive forms follow the K1 node names and argument order.
- Family applications spell uniform parameters explicitly. Constructors
  infer them. Write indices after the colon, as in
  `inductive Vec(A: Sort): Nat -> Sort`. An indexed constructor needs an
  explicit result. Mutual headers share the parameter telescope. Only
  uniform occurrences at the end of a field telescope become recursive
  fields. K1 enforces positivity and independence of recursive children.
- `struct Result(A: Sort) { value: A, below: value == value }` declares
  one constructor `MkResult`. Write `MkResult(n, Refl())` to build a value.
  Constructors accept named arguments in any order, checked in telescope
  order, e.g. `MkResult(below := Refl(), value := n)`. A call to the struct
  name with a named field distinct from its header parameters also selects
  that constructor. Use `MkResult` for positional calls or ambiguous names.
- Projections such as `pf.below` reduce by ordinary induction. In `x.f(a)`,
  record fields and codata observations take priority, even if applying
  the field fails. Otherwise the reduced nominal type of `x` (or `Nat`)
  supplies the exact namespace for `f`. For example, a receiver of type
  `N::Box<A>` selects only `N::Box::f`, with `x` filling the first explicit
  parameter after any supplied type arguments. Bare `x.f` stays a projection.
  There is no free-function search or retry after a type error.
- Local lets retain their equations during conversion. A directly returned
  let can check its value against the block's expected type.
- A match can infer a common result type from its arms. Supply an expected
  type for dependent motive inference. Patterns can split nested fields,
  as in `match n { Succ(Succ(k)) => k, _ => 0 }` or `Cons(h, Nil)`.
  A final `_` covers remaining reachable cases. Bind fold results after
  the fields with `HBin(op, _, _) with (l, r)` or the original flat
  `HBin(op, _, _, l, r)`. Both use recursive field order across the
  entire mutual block. This exposes mutual folds
  without recursive global definitions. Variable indices and the target are
  abstracted from the expected type. Other members get constant motives.
  For one Nat index on a nonmutual family, an inferred motive can
  discriminate zero from successor. Arms provably on the other side
  may be omitted, as in `match xs { Cons(_, x, _) => x }` at length Succ(n).
  Use `match x generalizing (y, z)` to abstract dependent locals in
  telescope order and reapply them once. Include intermediate dependencies.
  Named IHs then take the generalized arguments explicitly.
  Implicit recursive calls require an unannotated match as the whole
  function body. Pass a direct child. Arguments after the recursive header
  apply to its result, so `f(k, x)` can abbreviate `f(k)(x)` for a one-argument
  fold returning a function. Nat folds and first-order, unindexed
  nonmutual folds generalize explicit parameters whose types do not mention
  the parent and which occur in no later parameter type. For this automatic generalization,
  named induction hypotheses use the current arguments. Other parameters must stay fixed
  and still type-check after substitution. When a call uses an
  induction hypothesis, no arm may capture the original matched parameter,
  including base cases and arms for other mutual members. Use explicit
  induction hypotheses for nested folds and custom motives.
- Supply a motive after `:` to control abstraction, for example
  `match v : |k: Nat, w: Vec(Nat,k)| Vec(Nat,k) { ... }`. Bind the
  indices in order, then the scrutinee. For a mutual block give one motive
  per member in declaration order, as in
  `match e : (|x: Expr| Expr, |s: Stmt| Stmt) { ... }`.
  The applied motive must agree with the expected result type.
- `corec Stream n { head => |s: Nat| s, tail => |s: Nat| Succ(s) }` checks
  each step against K1's generated signature, with state inferred from
  the seed. Observations use `.head` and `.tail`. For indexed codata,
  the expected type supplies the initial indices. Each step takes all
  indices before the state, as in `|i: Nat, s: A| s`. Recursive observations
  may change indices. The seed type stays constant across indices.
- `inst fn`, `inst theorem` and `inst axiom` register a candidate by the
  head constant of its conclusion. Local instance binders take precedence,
  then newer candidates in that bucket. A trie indexes each argument by
  rigid head. Flexible positions on either side match all heads. Search
  merges matching leaves in declaration order, newest first. If the first argument is headed by an unsolved hole,
  search waits for its assignment and retries with the original local
  instances. After matching the conclusion,
  only `inst` premises trigger recursive search. Revisiting a class requires
  a structurally smaller goal. This conservative rule can reject same-size
  conversions. Unresolved candidate arguments cause backtracking.
  Fuel, depth and overflow errors stop search after rollback.

## Implementation notes

Temporary constant IDs descend from the maximum. Temporary level IDs
follow the declaration’s universe parameters. A term slot is a function of its creation telescope applied
to the corresponding variables. Substitution therefore handles weakening
and instantiation without changing global offsets. The store inverts
distinct-variable spines and checks scope, occurs and type before writing.
A snapshot consists of vector lengths. Failed attempts unwind solutions,
new slots and watch registrations. Blocked equations are closed over their
context and retried from the assignment trail outside speculation.
Assignments and rollback invalidate cached substitutions.

Conversion tries shared heads first. On mismatch it unfolds transparent
heads in descending global ID order, which respects dependency order.
Each declaration shares a reduction and conversion budget across all
attempts, with a separate depth limit of 64. The elaborator reduces open
eliminators locally. Before calling K1 for conversion, it checks both
terms and retained domains for holes. It replaces unused local domains
with Nat to preserve indices while excluding unrelated holes.
After solving, every declaration is zonked and `Env::add` runs
`Env::check_decl` before publishing any names.

The next useful measurement is allocation and rechecking cost on large
dependent telescopes. Ground conversion closes both sides under
lambdas. The small fixtures do not establish million-declaration performance.
Like K1-ref, use external process and stack limits for adversarial inputs.

## Equality proofs

In a position with an expected equality, write `by { simp(rule1, rule2) }`
or `by simp(rule1, rule2)`. A bare `by simp` takes no arguments.
Each argument is a proof term. Use a theorem name for a first-order
pattern, an application for a specialization, or a local equality for an
exact rewrite. For example, `by { simp(@length_rev.[u]) }` gives the
universe explicitly and leaves all term parameters for pattern matching.
The left side must have a global constant head and bind every remaining
parameter. Rules run left to right on both endpoints, outermost first,
with a shared limit of 64 rewrites. Unrestricted commutativity can loop.

Other single-call proofs accept both `by tactic(...)` and `by { tactic(...) }`.

- `by rw(p, -q, (r, 1))` rewrites once per step, then closes by conversion.
  Use `-p` for reverse, `(p, n)` or `(-p, n)` for a zero-based occurrence
  in preorder across the left then right endpoint. The default is zero.
  A quantified rule can infer parameters from the selected occurrence.
- `by { rw_then(p, -q, (r, 1), body) }` uses the same steps and transports
  an inferable proof of the rewritten goal back to the original goal.
  For goals other than equality, occurrences count across the whole type,
  including predicate arguments. Use `by { rewrite(p, q, body) }` or
  `by { rewrite p, q; body }` for the same operation. Rewriting uses the
  available Nat order and installs computational order if needed on first use.
- `by { unfold_eq(f) }` unfolds the left head once and checks conversion
  to the right. `unfold_eq((f, g))` takes two head steps with either name.
- `by { ext_pi }` checks function equality by conversion, including eta.
  `by { ext_sigma(p, q) }` takes a path between first projections and a
  path from the transported second projection to its target.

- `by { calc(x, (Eq, y, p), (Le, z, q), (Lt, w, r)) }` proves `x < w`
  from `p: x == y`, `q: y <= z`, and `r: z < w`. Equality-only chains
  work over any type. `calc(x)` proves reflexivity. Step numbers start at one.
- `by { linarith_chain((2, p), (3, q)) }` adds weighted Nat bounds in
  order. A positive strict summand makes the result strict. A strict
  cycle such as `x < y` and `y <= x` with equal positive weights proves
  `Empty`. Weights are Nat literals. Zero-weight proofs are checked.
  Both tactics install checked computational Nat definitions on first use.
  Omega uses separate sealed order and multiplication definitions. When both
  are installed, declarations containing these chains use computational
  arithmetic. Other declarations use omega arithmetic. Avoid passing order
  proofs between the two representations.
- `by { chain_eq(x, (y, p), (z, q)) }` checks each endpoint in order.
  Here `p` proves `x == y` and `q` proves `y == z`. Use `chain_eq(x)` for reflexivity.
- `by { congr_args(f, p, q) }` proves e.g. `f(x, a, y) == f(y, a, z)`
  with the same paths. Supply one proof per syntactically changed argument
  from left to right. Use `@f` to leave implicit arguments unapplied.
- `by { nat_ring(add, mul, add_zero, zero_add, add_succ, add_assoc, add_comm,
  mul_zero, mul_succ, mul_assoc, mul_comm, left_distrib) }` normalizes small
  Nat polynomials with monomorphic operations. Associativity points right.
  The successor laws rewrite `add(x, Succ(y))` to `Succ(add(x, y))` and
  `mul(x, Succ(y))` to `add(mul(x, y), x)`. The last law distributes
  `mul(x, add(y, z))`. See the [checked example](../k1-corpus/corpus/nat_arith.hthr).
- `by { finite_cases(a, b, c) }` splits local two-constructor enumerations
  in order and reports the first assignment that fails reduction.
- `by { rewrite_exact(p, q) }` uses each equality once on the left endpoint,
  at the first exact occurrence. Local function heads work here.
- `by { expose(f, rule) }` or `by { expose((f, g), rule1, rule2) }` opens one
  layer of the named definitions inside out, then runs simp. Rules are optional.
- `by { frame(previous, weaken, p, q) }` takes the two lower-bound lemmas
  and one or more consecutive Result proofs. It proves reads from the
  final state or preservation below the starting destination. For preservation
  the arguments may also be direct preservation proofs.

The elaborator resolves the goal, rules and relevant local types before
passing core expressions to `heather_k1_tactics::Simp`. It checks the
returned proof as part of the enclosing declaration like any other body.

## Local state and structural loops

```text
fn advance(mut x: Nat, n: Nat) -> Nat {
    for n |i| { x = Succ(x); }
    x
}
```

`var x: T := init;` can omit the type. Each assignment to a simple local
name checks against its original type and introduces an immutable binding.
Earlier values stay available to expressions that captured them. A `mut`
parameter of a `fn` is an explicit argument passed by value. Use the block's
tail expression to return the updated value. There is no caller write-back,
reference mutation or early `return`.

Statement blocks pass visible mutable locals as one value, a nested Sigma
tuple or Unit for empty state. Branch and loop locals stay inside their
block. A shadowing binding hides the outer name. Ordinary subexpressions
and closures cannot assign to enclosing state.

- `if b { x = a; } else { x = c; };` uses the eliminator of a declared
  `inductive Bool { False, True }`. Both branches produce the same state
  type. The semicolon makes this a statement. Captures and value-producing
  conditionals are unsupported. Nat comparisons produce propositions,
  so they cannot serve as Bool conditions.
- `for n |i| { ... }` on Nat uses `ElimNat` with indices from zero up to
  but excluding `n`. A declared non-indexed, non-mutual `List` with
  `Nil` and `Cons(head, tail)` (one plain field and a direct recursive
  tail) uses its generated eliminator at type `State -> State`. The head
  updates state before the tail, preserving source order. A declared `Option` with
  `None` and `Some(value)` skips the body or executes it once, respectively.
  All loops evaluate the iterator expression in the incoming scope.
- Every `while` is rejected at its statement span. The parsed form has
  no explicit fuel or measure and the elaborator does not infer one.
  Use a structural `for` with a known bound instead.

## Linear Nat arithmetic

`by omega` and `by { omega }` use local arithmetic hypotheses automatically.
For example, `theorem lt(x, y: Nat, h: x <= y): x < y + 1 = by omega;`.
Use K1's primitive `Nat`, equality, `!=` (equality implies `Empty`), `<`,
`<=`, `+` and multiplication by a closed constant. `Empty` requests a
contradiction. The arithmetic operations also have the spellings `Lt`,
`Le`, `Add` and `Mul` when no local or global declaration shadows them.

The first declaration using omega installs checked definitions and proofs
before that declaration, including in the `extend_with` stream. The first
call preflights the existing prefix so a failed proof publishes nothing.
Later calls reuse the same IDs. The operations are available from that
declaration onward. The solver uses rational relaxation and can miss
integer contradictions such as `2 * x == 1`. Proof size and fuel are bounded.

## Release benchmark

Run `cargo run --release -p heather-elab-v2 --example waves` from the checkout.
Append `-- waves12` for the previous two-wave workload or `-- synthetic`
for 10,000 independent Nat definitions. The example
loads source text once and measures parsing, elaboration, K1 admission and
module teardown. It reports the median of 30 runs after one warmup and the
process high-water RSS on Linux. Wave 1 uses independent modules. Waves 2 and 3
each share a fresh module in dependency order. Wave 3 follows the corpus
entry point's import postorder, counting shared dependencies once. Throughput
counts 427 source declarations (263 for Waves 1+2). The timed work includes
57 additional arithmetic declarations per shared module.

### Release comparison

On an AMD EPYC 9V74 with rustc 1.100.1, using the same example for both
elaborators, the back-to-back release measurements were as follows.
The synthetic row uses the median of five runs per binary, alternating
which binary ran first. Deltas are elapsed time relative to master.

| Workload | Master `ea7e1003d` | Branch `a73522bd1` | Delta |
| --- | ---: | ---: | ---: |
| Waves 1+2 | 695.118 ms | 683.834 ms | −1.62% |
| Waves 1+2+3 | 1395.484 ms | 1422.974 ms | +1.97% |
| Synthetic 10k | 14.612 ms | 14.865 ms | +1.73% |

These are local measurements. Synthetic medians ranged from 14.260 to
16.696 ms on master and 14.645 to 18.253 ms on the branch.
