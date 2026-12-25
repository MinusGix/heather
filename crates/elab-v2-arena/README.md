# Declaration-local elaboration

The open builder owns a flat vector of nodes and direct metavariable slots.
Each declaration (including a whole inductive block) resets that scratch.
After solving, only reachable roots are copied to a
`k1_arena::Arena` with 24-byte nodes and 4-byte expression IDs. The
module checkpoints before exporting inputs. On rejection, `add_checked`
rewinds terms automatically. Export and block errors rewind explicitly.
Recovery is constant in the
committed prefix and removes only new inputs. Failed declarations
publish no names, instances, signatures or callbacks.

`Module::extend_with` passes `Checked::Term`, `Checked::Block` or `Checked::Coind` to the
sink. Keep IDs with their owning module. `Module::len` counts kernel slots,
including generated recursors. The optional `Module::reference` converts
the `CheckedTerm` payload for differential tests. It carries the declaration
and its universe arity together because interned type roots can be shared. The bridge reads nontrivial
universe arguments through the kernel's public export of individual leaves.
A module starts without a reference environment. The first tactic builds
a K1 view of the checked prefix. Later tactics synchronize just the missing
slots. Ordinary declarations never update that view. The default arena
enables interning when the initial file successfully installs omega.
`Module::with_interning(false)` disables this automatic choice. Use
`Module::with_interning(true)` to select sharing up front for large
computations in a multi-file project.

The solver uses K1 tag discriminants. One exhaustive table in `solve.rs`
specifies the children and binder depths used for traversal, comparison
and copying in both directions. Metavariables stay local. Recursors cross
the bridge as constants with the motive or state level appended to their
family arguments. The bridge test round-trips every entry in `Tag::ALL`.

Errors expose a UTF-8 byte `span`, a `message` and `is_resource_error()`.
Expression errors keep their innermost span. Deferred checks fall back to
the enclosing declaration when no more specific location is available.
When a body’s inferred and expected types are both equalities and
all metavariables are solved, the arena kernel decides endpoint conversion
at publication. Nested expressions still use elaborator conversion.

## Cutover syntax

`class Order<A: Setoid>` is a class that needs another. `bounds.rs` adds the needs of
a bound that nothing else gives, and `Search::without_needs` finds them for a type.

`class X<C> extends ToNat<C> as base` adds an initial dictionary field named
`base`. Omitting the tag uses the parent family name. The constructor takes
this field as an instance argument. A named field can override the default.
A child dictionary supplies parent evidence in instance search, coerces to
its parent and supports inherited methods.

Load `OPERATOR_PRELUDE` as ordinary source to opt into the four classes
`Not`, `And`, `Or` and `Ord`. Their methods are `not`, `and`, `or` and `le`.
Provide instances for the desired carriers. Explicit designations take
precedence. Projects with their own logical connectives pay no extra slots.

`omega()` and `le_unique()` recognize equality of Nat order proofs.
`cutsat(bound, ...)` checks intermediate Nat bounds before the goal.
Signed `iLe` uses cross sums or the imported constructor case definition.
Equalities under matching `OfNat` or `NegSucc` constructors lift Nat proofs.
For `rSame` on like-signed `Rat::mk` fractions the ring producer checks the
cross products. Every candidate is checked against the original goal.

Telescope export iterates over the domains. Closed declarations still have
to fit K1's nesting limit, including their result and body. The limit belongs
to the running thread (`crates/k1/src/nesting.rs`): 160 on an ordinary stack,
4,000 on the larger stacks that `heather` gives its threads. It only bounds
stack use, so raising it can't make a wrong proof pass.

## Wave 1

`cargo test -p heather-elab-v2-arena --test wave1_arena` parses each
of the seven unmodified files in `../k1-corpus/wave1` into a fresh module.
All 99 declarations pass, counting each checked block once. Each test
asserts the number of callbacks so skipped declarations fail the test.

## Blocks and corpus coverage

Defaults are elaborated in the declaration's lexical scope with only
the preceding parameters available. K1 checks even unused values before
publication. Closed defaults survive across files and are applied to the
actual prefix on a call. A bare reference keeps its explicit parameters.

Assignments introduce a new immutable version of a local `var` or `mut`
function parameter. A caller retains its original argument. A statement
`if` returns the visible state as Unit, a single value or a
right-nested Sigma. Branch-local bindings stay local.
K1 checks discarded assignments and unused local proofs.

`&mut` ([lend.rs](src/lend.rs)) is a new version too. `Module` keeps, for each function and class
field, which parameters are lent, and importers get that with the interface. A call that
lends runs before the rest of its statement: its places get their new values, and the call
then stands for its answer. The claims and proofs of theorems use the same functions.
A block, `if` or `match` whose arms change variables and also has a value ends in `ending`,
which gathers both. A call written without `&mut` is an ordinary one.

`while` and `for` become the library's `Loop` ([loops.rs](src/loops.rs)), so
they need `std::core::loop` in scope. The state holds the variables that the
body assigns, in the order of their declarations. Each loop is published before
its function as `f::loop`, closed over what it uses, with its
unfolding equation `f::loop_eq`. A `for` goes over a number from zero, a list from
its head, or an Option zero or one times. In a function with `decreases`, a
recursive call inside a loop has to give the same value in every round. The loop
then takes that value as an argument.

A test ([condition.rs](src/condition.rs)) is a Bool, a decidable proposition or a
Nat. Its arms, and the body of a loop, get what it says as hypotheses.

The corpus tests check all 74 files and 812 source declarations in
Waves 1–5, five selfcheck files with 140 declarations, all 13 standalone
corpus files and `tests/data.hthr`. They also replay the
exported streams through K1. Save `Module::len()` before an
extension and call `Module::reference_batch(start, &batch)` on the
collected callbacks for wire export. This preserves the universe arity
of each slot even if interning shares the same type between declarations.

## Tactics

The bridge handles `omega`, `rw`, `rewrite_exact`,
`calc`, `linarith_chain`, `simp`, `nat_ring`, `finite_cases`, `frame`, `expose`,
`unfold_eq`, `ext_sigma`, `ext_pi`, `chain_eq` and `congr_args`. Surface
arguments are elaborated locally. The producer receives solved terms
with rigid universe parameters. Proofs come back through arena checking.
For local rewrites, the producer can work under fresh hypotheses for
the rules and continuation. The bridge substitutes the actual arguments
before returning the proof. If matching fails, it retries with the original
terms and reports diagnostics in the original context.

After successful omega search, a short application of an installed law
can replace a refutation certificate. The reference kernel checks that
candidate against the closed goal. On failure the bridge keeps the
original certificate. The arena kernel checks the resulting open proof
in its enclosing declaration, including unused local bindings.

The first arithmetic installation stages the producer's declarations
and preflights them together with the client in a disposable arena.
A successful installation emits the helpers before the client. Failed
proofs leave the checked prefix and callback stream untouched.

## Supported fragment

- Lexical namespaces, shadowable `Type`, generated syntax heads, angle
  arguments, named constructor fields and receiver calls. Function-valued
  fields take precedence over methods in the family's namespace.
- Equality transport with `J` and legacy proof-first `j`, Unit, Empty,
  Squash and their eliminators. Lambda binders can use a known Pi domain.
- Dependent pairs via `Sigma`, tuples and `.fst` / `.snd`, strict equality
  (`SEq`, `SRefl`) and `SEmpty` with `ElimSEmpty`.
- Universe parameters on functions, axioms, theorems and nominal blocks.
  Calls infer levels or accept an explicit list, as in `@id.[u](A, x)`.
  Unconstrained type parameters in angle brackets generalize at the end
  of the declaration. Explicitly declared levels remain rigid.
- Positional calls, typed lambdas, implicit pattern assignment,
  Nat elimination and equality. Nat literals accept decimal, hexadecimal
  (`0x`), binary (`0b`) and octal (`0o`) digits with optional underscore
  separators, at any size. Local lets share their values under
  binders. A lambda application keeps even unused annotations and proofs
  subject to kernel checking.
- An argument that fails to check while its type still has unknowns waits. It is
  tried again whenever some of them are solved, and its first error is reported
  if that never helps. A failed try leaves nothing behind (`tried`, `postpone`,
  `settle`).
- A type settles the class instances it can before anything is checked against
  it, and so does a comparison that failed (`resolve_known`). Otherwise two
  equal uses of an operator look different, and both sides are unfolded.
- The expected type picks the constructor when types share a name, even if the
  bare name already means another one here.
- A solution may not mention variables its hole can't see. Holes inside it are
  narrowed first, where that removes the variable (`prune`).
- A comparison that gets expensive, in one step or in many, is given to the
  kernel if it has no holes and no free variables (`ask.rs`).
- Universe holes in `Sort(_)` and `Sort(?u)`, natural offsets and binary
  `max`. Level equality isolates a single hole plus offset and checks for
  cycles after substitution. Against a constant bound, each variable
  whose offset reaches the bound must be zero. Export rejects unsolved holes.
- Checking and unification use metered head reduction for transparent
  definitions, beta redexes, Nat elimination and inductive recursors.
  Theorems stay opaque. Conversion leaves original terms intact for K1.
- Pattern solutions pass an occurs check including abstracted domains.
  Equal spines of the same hole need no assignment. Blocked non-pattern
  equations watch their term holes, including those in arguments. The
  assignment trail drives retries. Backtracking undoes watches, retired
  equations and both kinds of assignments.
- Mutual inductives share a parameter telescope and support arrow
  indices, explicit indexed results and recursive fields under Pi. Matches
  accept explicit motives (a tuple for mutual blocks) or abstract variable
  indices and the scrutinee from the expected type. Each induction
  hypothesis uses its recursive field's member, indices and value. Supply
  IHs after the fields or with `with (...)`. Struct fields lower to primitive
  projections. A struct match applies its single branch to those projections.
  K1 checks dependent motives using definitional η.
- Bare field names bind unless they name a constructor of the field's
  normalized type. Earlier tests refine dependent field types. If the
  carrier stays stuck, an ambiguous constructor name is rejected. Bare
  IH names always bind. Nat literal patterns split on Zero and Succ.
- Nested patterns use first-match order. A row with no test in the chosen
  column follows every constructor. Each source arm must be selected at
  least once. With an inferred motive and a single index on a single member,
  two different constructors in that index rule a constructor out. This works
  for `Zero` and `Succ` and for the values of a plain enumeration. The generated
  motive returns Unit at the goal level in impossible cases, with a Triv minor.
  Unknown indices still require coverage.
- A match on several values splits the first one that a row tests, then the
  others inside each branch. Values that aren't variables are bound first.
  Recursion descends on the first split. Rows may name a whole value.
- A split also refines the types of the fields beside it, so in
  `ask(flag(b), k)` the function `k` takes what `flag` answers with. A later row
  that names a value of an indexed family keeps the value it named.
- Recursion may go to a part of a part, as in `Cons(a, Cons(b, rest))`, also
  through a function field.
- `P ∧ Q`, `P ∨ Q` and `P ↔ Q` are `And`, `Or` and `Iff` from `std::core::logic`.
  Without that module `P ↔ Q` is a pair of `P → Q` and `Q → P`.
- `class C<K> { add as +: K → K → K }` gives `+` a meaning at every type with a
  `C` (`src/operators.rs`).
- An arm that names the matched value gets the constructor it matched, also
  in a recursive fold. A call under a function field, as in
  `next(|b| bind(k(b), f))`, uses that field's hypothesis.
- An argument waits when it is `_`, or a lambda whose parameter types are not
  known yet. A variable stands for it until the later arguments and the goal
  have been used. An argument that is still unknown then is an error.
- A record's parents are ordinary fields, unlike a class's, which are found
  by instance search. Projection and update take the shortest path to an
  inherited field.
- Coinductive families have independent observations and direct
  recursion. Step types use the chosen index-independent state and the
  checked field signatures. Conversion reduces saturated projections of
  matching corecursors. A recursive observation constructs a suspended
  corecursor at the declared next indices. Bare corecursors never unfold
  and conversion does not use coinductive eta.
- Instance arguments are resolved after ordinary constraints, with saved
  locals first. A flat trie indexes the class and up to seven argument
  heads. A heap merges matching leaves newest first. Failed candidates
  roll back assignments and allocations. Repeated classes must decrease
  in size, with aliases unfolded. If a candidate matches a goal by unfolding a
  name in it, what it says may be larger than the goal, and its needs may be as
  much larger. An instance about a wrapper such as `mark(P)`, which unfolds to
  `P`, gives no such room, since it leads back to the same goal. What the
  candidates say is compared before what they need.
- A need can be `∀ a: A, C<f(a)>`. It is searched for a variable `a`, and what
  the class tells may not depend on `a`. An instance argument of such a type is
  an instance for each `a`.
- Zonking follows function and solution edges iteratively, memoizing each
  bare alias before applying arguments. Assignment and rollback invalidate
  the ID memo. Tests query all prefixes in descending order at 10k and 20k
  and bound growth of fuel and node/memo counts by 2.2×. A separate
  200-hop test checks saturation with two different arguments.

## Current limits

General max constraints remain open. Checked matches support explicit
generalization of multiple parameters and structural recursion on a
non-final argument. Direct positional recursive calls generalize changing
explicit accumulators and can apply the result to further arguments.
In a direct recursive Nat match the parent denotes Zero or Succ of the
current predecessor. Index discrimination
is limited to the outer Nat constructor. Non-variable scrutinees need explicit motives for dependency.
The iterative spine guarantee covers zonking. Other traversals, including
signature import and root copying, still have depth and fuel limits.
Instance search has no module graph or shared subgoal cache.

Measurements are made with `scripts/perf` ([perf/README.md](../../perf/README.md)).
