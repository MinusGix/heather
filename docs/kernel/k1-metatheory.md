# K1-ref metatheory and Lean 4 proof plan

This describes [the Rust kernel](../../crates/k1/src/) at
`20f86819e700a1d33a91faa931757f3aa7086359`. It resolves choices left open in
[the design draft](k1-spec.md). No Lean theorem about K1 is assumed here.

* The level decision procedure is exact. The checker is partial.
* Distinguish **finite successful comparisons**, **typed judgmental equality**
  and **equality in a model**. Below we give rules for the first, an equivalence
  proof for the second, and the hypotheses for transferring equivalence to the
  algorithm. Model equality alone cannot justify the checker's inversions.
* Small indices protect the groupoid interpretation. Independent observations
  admit a particularly simple encoding by finite experiments. A full
  conservativity theorem for the kernel remains open.
* Keep ordinary accessibility and library recursion. A constructor guard on
  irrelevant evidence leaves an open conversion problem.

## Levels ([level.rs](../../crates/k1/src/level.rs))

In a scope of size u, write L = (c,K), with K a strictly key-sorted finite
map on [0,u), offsets ≤ c. For ρ in ℕᵘ put

```
Lρ = max({c} ∪ {ρ(p)+K(p) | p ∈ dom K}).
```

Thus L0 = c. The constructors for constants and parameters are (c,∅)
and (0,{p ↦ 0}). Increasing the floor and every offset by k adds k
(distributivity over nonempty finite maxima). Taking the maximum floor and
union with maximum on collisions computes pointwise max. Both preserve
canonicity. In the merge, everything emitted precedes both remaining cursors,
and equal keys advance both. No final floor repair is needed.

**Order theorem.** `is_leq(L,R)` iff ∀ρ, Lρ ≤ Rρ. The sorted scan discards
only right keys smaller than the next required left key. Thus it tests
cL ≤ cR and inclusion of each left key with at least its offset. These
conditions dominate each summand. Conversely use zero for the floor, then
set just p to cR+1. All other right summands are ≤ cR. The right side must
contain p with offset ≥ K(p). This valuation is mathematical even when cR
is the largest machine integer. Antisymmetry of map inclusion with these
offset inequalities gives uniqueness of representatives. Consequently
derived level equality decides equality at all assignments.

**Instantiation theorem.** Given canonical arguments A in the destination
scope covering the referenced keys, the unique representative S satisfying
Sρ = L(p ↦ A[p]ρ) for every ρ has
```
floor S = max({c} ∪ {floor A[p] + K(p) | p ∈ dom K})
S[q]    = max {A[p][q] + K(p) | p ∈ dom K, q ∈ dom A[p]}
```
with empty offset sets omitted. Expand the maxima and distribute addition
to prove the equation. Each offset is bounded by the corresponding floor
summand. After any prefix of the outer loop these formulas restricted to
the prefix are the accumulator invariant. The two big-endian bytes of q
address a unique slot. `None` differs from `Some(0)`, and scanning pages
then slots restores strict order. This proves soundness and completeness
of `subst_metered` **on representable results with sufficient fuel**.
Precisely, the charge is |K| + Σ over p in K of |dom A[p]| + |dom S|.
The checked floor additions suffice for every unchecked offset addition.
An overflowing summand forces the unique floor out of range. Missing
arguments or insufficient fuel also prevent success. Instantiation preserves
order and composes by the valuation equation and uniqueness. It need not
reflect order at a particular instance.

## Typed syntax and successful derivations

Use Δ (absolute global prefix), u and Γ (outermost-first telescope).
Γ extends by A when A is a type there. Write e ⇒ T for synthesis,
e ⇐ T for synthesis of B followed by `types(B,T)` at a known well-formed
expected type, H(e) for WHNF and e ⇒! T for synthesis followed by H.
Write A : Uᵢ in formation premises for A ⇒! Sort(i). Uᵢ denotes Sort(i).
All explicit levels must validate in u. B[a] substitutes for the innermost
binder. Named fresh variables below include weakening of outer expressions.
These are finite derivation rules for success, suppressing resource checks.
For ordinary declarative typing read ⇒ and ⇐ as typing, allow replacement
of a type by a judgmentally equal well-formed type, and read head premises
up to typed conversion. Keep both presentations separate.

### [check.rs](../../crates/k1/src/check.rs)

* Var(k) synthesizes the domain k slots back from the newest, lifted by
  k+1. Const(d,ls) looks up Δ extended by the current generated prefix,
  checks exact level arity and returns the entry type instantiated by ls.
  Globals are closed in term variables. Sort(i) ⇒ Uᵢ₊₁. No cumulativity.
* A : Uᵢ and Γ,x:A ⊢ B : Uⱼ give Pi(A,B) and Sigma(A,B) type U(max(i,j)).
  A : Uᵢ and Γ,x:A ⊢ b ⇒ B give Lam(A,b) ⇒ Pi(A,B).
  f ⇒! Pi(A,B) and a ⇐ A give App(f,a) ⇒ B[a].
* T : Uᵢ, H(T) = Sigma(A,B), a ⇐ A, b ⇐ B[a] give Pair(T,a,b) ⇒ T
  (retain the annotation). From t ⇒! Sigma(A,B), Fst(t) ⇒ A and
  Snd(t) ⇒ B[Fst(t)].
* Unit(i), Empty(i), SEmpty(i) ⇒ Uᵢ and Triv(i) ⇒ Unit(i).
  Write Fam(M,D) for Γ,x:D ⊢ M x : Uⱼ at some j. For t ⇒! D with D
  respectively Empty(i) or SEmpty(i), Fam(M,D) gives ElimEmpty(M,t)
  or ElimSEmpty(M,t) respectively type M t. Either can target any level.
* For E = Id or SEq, A : Uᵢ, x ⇐ A, y ⇐ A give E(A,x,y) ⇒ Uᵢ.
  With just A and x, Refl(A,x) or SRefl(A,x) synthesizes the corresponding
  E(A,x,x). For p ⇒! Id(A,x,y) require
  Γ,z:A,q:Id(A,x,z) ⊢ M z q : Uⱼ and b ⇐ M x (Refl(A,x)).
  Then J(M,b,p) ⇒ M y p. Both binders are fresh even on loops.
  There is no SEq eliminator or relevant `transp`.
* A : Uᵢ gives Squash(A) ⇒ Uᵢ and with a ⇐ A gives MkSquash(A,a) ⇒
  Squash(A). From p ⇒! Squash(A), Fam(M,Squash(A)) and
  b ⇐ Π x:A. Squash(M (MkSquash(A,x))) infer ElimSquash(M,b,p) ⇒
  Squash(M p). From the same p premise alone if H(A) = Empty(i),
  UnsquashEmpty(p) ⇒ Empty(i). No general extraction.
* Nat ⇒ U₀. Zero and NatLit(n) synthesize Nat for every u64 n, as does
  Succ(t) for t ⇐ Nat. Fam(M,Nat), b ⇐ M Zero,
  s ⇐ Π n:Nat. Π h:M n. M (Succ n), t ⇐ Nat give
  ElimNat(M,b,s,t) ⇒ M t.

### Computation ([reduce.rs](../../crates/k1/src/reduce.rs))

H peels applications, contracts a lambda with the next argument by
substitution, unfolds a transparent definition at its actual levels and
reapplies unused arguments in order. Force only the indicated scrutinee
for the following rules, continuing with the result.

```
Fst(Pair(T,a,b)) → a                  Snd(Pair(T,a,b)) → b
J(M,b,Refl(A,x)) → b
ElimSquash(M,b,MkSquash(A,x)) → b x   UnsquashEmpty(MkSquash(A,x)) → x
E(Zero) → b                           E(Succ n) → s n (E(n))
```

Here E(t) = ElimNat(M,b,s,t). Literal zero takes the zero rule and positive
literal n uses literal n−1 as predecessor. A bare literal stays compact.
Nominal contractions below consume through the target only. A failed
shape match leaves the stuck eliminator with its original operands.
No evaluation under binders or empty elimination rule.

## Nominal extensions ([nominal.rs](../../crates/k1/src/nominal.rs))

A telescope in a Π or λ expands outermost first. Juxtaposition applies
all components in order. Every displayed global is a Const at the block
levels, with one **additional last** level v for Rec or Corec. All signatures
are closed by their displayed binders. These are fresh nominal constants,
even for identical declarations.

Check raw user expressions against the old prefix, including under binders
and inside discarded arguments. Reject every ID ≥ old length. Parameters
P form any well-formed telescope. In P, each member index telescope Iᵢ
must have **each** domain in a sort ≤ sᵢ under the preceding indices.
Use universal level order, including for fields. Finish all index checks
before staging families. Validate family sorts in the generated signatures.

### IndBlock

There is at least one member. Write p:P and z:Iᵢ(p). For constructor c
of i, check its telescope F in p, with each domain under previous fields.

* Plain(T) contributes T.
* Rec(j,D,q) contributes Π d:D. Xⱼ p q(d), with j a valid relative
  member and q of exactly the required dependent index telescope. This
  is the sole recursive position. The **whole** domain must be small
  in sᵢ, hence every D domain and sⱼ are ≤ sᵢ.
* The result tuple r has exactly Iᵢ(p)'s arity and types in p,F.
  No later raw field, recursive telescope, index argument or result
  may mention a recursive child. At depth h, Var(k) with k ≥ h tests
  slot k−h against the forbidden list. Advance old slots per field,
  adding slot zero for a new recursive field. Thus deleting children
  and renumbering preserves scope. Plain data can determine branching
  and outputs. There is no nested recursion or inductive-recursion.

Publish families first, then constructors flattened in member order,
then one recursor per member. For a recursive slot a write jₐ,Dₐ,qₐ
for its data. The common prefix B is p, all M, then all b.

```
Xᵢ     : Π p:P. Π z:Iᵢ(p). U(sᵢ)
Cᶜ     : Π p:P. Π f:F. Xᵢ p r
Mᵢ     : Π z:Iᵢ(p). Π t:Xᵢ p z. U(v)
IHₐ    = Π d:Dₐ. Mⱼₐ qₐ(d) (fₐ d)
bᶜ     : Π f:F. Π h:(IHₐ in recursive field order). Mᵢ r (Cᶜ p f)
Recᵢ   : Π B. Π z:Iᵢ(p). Π t:Xᵢ p z. Mᵢ z t

Recᵢ B z (Cᶜ p' f)
  → bᶜ f (λ d:Dₐ. Recⱼₐ B qₐ(d) (fₐ d))ₐ
```

All fields precede all hypotheses. The constructor's recorded recursor
must match. The minor slot is |P| + #members + zero-based constructor
ordinal. Instantiate D,q with constructor levels, p' and earlier fields.
Use the eliminator's levels and prefix for sibling calls. The implementation
does not compare p with p' or z with r at contraction. Subject reduction
needs nominal spine injectivity to recover these equalities. Then each
recursive application has exactly the displayed IH by substitution and
the minor result converts to Mᵢ z t. Motives vary over **all** indices
and the target. Even a nominal reflexivity constructor gives no rule
specializing the motive to loops only.

### CoIndDecl

Use one family X, indices I and sort s with the same bounds. Each field
Tₐ(X) is independently Plain(A) or Π d:D. X p q(d) in p,z only,
with relative member zero for recursion. No self or preceding observations
are in scope. In Tₐ[S] replace X p by S. Publish in this order.

```
X      : Π p:P. Π z:I(p). U(s)
Projₐ  : Π p:P. Π z:I(p). Π t:X p z. Tₐ(X)
Corec  : Π p:P. Π S:(Π z:I(p). U(v)).
         Π g:(gₐ : Π z:I(p). Π w:S z. Tₐ[S])ₐ.
         Π z:I(p). Π w:S z. X p z

Projₐ p z (Corec p' S g z' w)
  → gₐ z' w                                          (plain)
  → λ d:D. Corec p' S g q(d) (gₐ z' w d)             (recursive)
```

Require the recorded Corec ID. D,q use the levels of the producer and its
actual p',z'. Reuse the producer head with its state level. No check
compares levels, p' or z' with those of the projection. Levels of the
projection together with p' would need that comparison.
Spine injectivity again converts p',z' to p,z. The step supplies exactly
the next state at q(d), so the recursive result has the required type.
No bound by s on v, no standalone Corec unfolding, no η or bisimulation
test, no guardedness checker. Local shape restrictions alone do not prove
termination of all well-typed comparisons.

## Conversion

### Finite success rules

Write E(A,a,b), T(A,B), R(a,b) for `equal`, `types`, `rigid`.
At either E or R, identical node pointers succeed immediately.
Otherwise R, and E unless H(A) is one of the types in the first row below, may
succeed by **C(a,b)** (`alike`): a and b are spines Const(i,ls) xs and Const(i,ls) ys of the
same length, and E(D_k[x_1 … x_(k-1)],x_k,y_k) holds for each k in order, where D_k is the
k-th domain of the declared type of i at ls. This is typed congruence, so it is sound for any
two typed spines, and it needs no common type for a and b: equal prefixes make the next domains
convertible. A C that fails decides nothing. An implementation may give up on it at any time,
and this one does, by a budget. The equivalence below is about the rules without C. If
E is stable under retyping and reduction, as assumed there, C accepts nothing more.
Otherwise E inspects H(A).

* Unit, Empty, SEq, SEmpty, Squash succeed unconditionally at this
  common type. This includes ordinary Empty.
* Pi(D,B) requires E(B,a x,b x) under fresh x:D.
* Sigma(D,B) requires E(D,Fst a,Fst b), then
  E(B[Fst a],Snd a,Snd b).
* Otherwise use R. T is R directly.

Let L(a,b) = E(infer(a),a,b) (`term`) and F(a,b) =
T(infer(a),infer(b)) followed by L(a,b) (`same_family`, reusing
the left type). R compares H(a),H(b) by the following exhaustive table.
Require matching tags unless an exception is shown. Primes denote right
operands. Conjunctions run left to right.

| Heads | Required comparisons |
|---|---|
| Var, Const | same index, or same ID and level vector respectively |
| Sort, Unit, Triv, Empty, SEmpty | same level |
| Pi, Sigma | T on domains, T on bodies under the left domain |
| App | flatten both spines, same length, R on heads, L on each pair of arguments in order |
| Fst, Snd, Succ | R on operands |
| Squash | T on contents |
| Id, SEq | T(A,A'), E(A,x,x'), E(A,y,y') |
| Refl | T(A,A'), E(A,x,x') |
| ElimEmpty, ElimSEmpty | F on motives, L on targets |
| UnsquashEmpty | true |
| J | F on motives, L on paths, L on bases |
| Nat, Zero | true for same tag |
| NatLit | equal payloads, also Zero matches literal 0 both ways |
| Succ vs positive literal n, either order | R on successor argument and literal n−1, argument first |
| ElimNat | F on motives, L on bases, L on steps, R on targets |

All other pairs fail. In particular there is no structural Lam, Pair,
SRefl, MkSquash or ElimSquash case. Typed occurrences are handled by E.
Never η-expand a stuck function prefix or operand of a stuck projection.
The UnsquashEmpty row alone cannot certify equal result levels.

### What justifies a one-sided comparison?

`def_eq` infers the left, **checks** the right at that type, then calls E.
L does no such check. Its general contract requires both terms typed in
the same valid context and the right type convertible to the synthesized
left type **before using type-directed shortcuts**. L(Triv(0),Zero)
would otherwise succeed. In an application derive common domains by
rigid head agreement, Π inversion and substitution of the already equal
prefix. For empty elimination use motive domain agreement. For Nat use
motive agreement and congruence to identify base and step types.

J needs a sharper lemma. F identifies A and x by inversion of the two
motive domains, hence identifies the base types. It does **not** identify
y and y'. For example in Γ with x,y,z:A, p:Id(A,x,y), q:Id(A,x,z),
use the same constant Nat motive and Zero base. The path call is reached
even for distinct y,z. Here both path types expose Id, so E can only
use pointer identity or R. Both paths are stuck (Refl already reduced).
Prove **synthesis for matching neutrals** from separate typings, yielding
equal types as well as equal terms. Apply it here, then invert Id to
obtain y ≡ y'. Assuming the general L contract at this call would be
circular. Pointer identity needs uniqueness of typing too.

For this lemma induct on successful comparisons. Variables and constants
have unique declarations. Applications extend agreement one argument at
a time, projections use Σ inversion, and stuck eliminators use the motive
and target arguments above. A stuck Rec or Proj is an application spine.
Restrict synthesis to relevant neutral heads and their rigid prefixes.
UnsquashEmpty returns Empty, so cannot head a typed application, project
as a pair or serve as an Id path. Prove this exclusion by head separation,
including for stuck primitives. Do not postulate synthesis for arbitrary R.

### Equivalence, with the hypotheses exposed

Define declarative equality at Γ,A by finite zigzags of typed elementary
steps. Take the least simultaneous typing and equality judgments with
the typing rules above, typed congruence in every argument (including
annotations, contexts extended at convertible domains and instantiated
dependent tails), change of convertible type, the computations above,
Zero ≡ NatLit(0), Succ(NatLit(n)) ≡ NatLit(n+1) when representable,
the five common-type irrelevances and the Π and Σ extensionality rules
of E with declarative equalities as premises. Type equality uses a common
sort. Endpoints must be typed. Permit elementary steps in either direction.
This is a **target theory**, with no claim that Rust decides its closure.

**Proof of equivalence.** At fixed Γ,A the empty path at each typed
object proves reflexivity. Reverse a path and reverse each edge to prove
symmetry. Given a path a to b and b to c concatenate at the typed b to
prove transitivity. With convertible annotations first change to the
common type. In particular swapping a Σ comparison changes the type
of the second comparison by congruence of B on equal first projections.
For composition convert the second path's second projection comparison
from B[Fst b] to B[Fst a] using the first path. The Π argument uses
context conversion under the fresh variable. These rules imply the usual
η equations by projection or application computation and reflexivity.

**Algorithmic version (conditional).** Here is a more demanding proof
criterion which does not add symmetry or transitivity rules to Rust.
Work without resource cutoffs. Assume typed reduction and uniqueness,
head separation and injectivity, sound successful comparisons (including
neutral synthesis), and finite stable observations as follows.

1. Each well-typed comparison input admits a finite unary tree obtained
   by reading its side of E or the applicable R rows, ignoring pointer
   shortcuts. Use one leaf for irrelevance, fresh application for Π,
   projections for Σ, full unary numerals, and otherwise the rigid tag,
   payload and ordered children. Include the inferred type child for F.
   L uses its own synthesized type. Keep rigid prefixes rigid. For J use
   the stuck path tree. Require shape coverage and successful synthesis
   for all visited terms.
2. The tree of the **same expression** is unchanged on changing to a
   convertible expected type or convertible telescope (with the same
   binder positions). This is stability under retyping, weaker than
   assuming equality of trees for all convertible expressions. Proving
   it needs compatible head exposure and substitution, including the
   η cases. For Π compare the same fresh application under convertible
   domains, for Σ use congruence on first projections.

Then successful typed comparison iff the two trees coincide. Forward,
induct on the successful trace. Identity uses stability. Other branches
give matching labels and equal children by induction, retyping the right
child to the left domain using earlier successes. For J the Id path
trees are rigid even before endpoint agreement. Reverse, induct on tree
height. Matching labels select the same row, earlier equal children
give successful comparisons by induction and hence the conversions
needed for later children by soundness. A compressed literal run skips
common successor labels. Two literal leaves compare by numeric equality.
This proves the criterion. Reflexivity follows by comparing a tree with
itself, symmetry by swapping identical trees, transitivity by identifying
the two trees of the middle term by stability and composing tree
equalities. For T use type trees, for R only the covered rigid positions.

Finiteness and stability are **open K1 proof obligations**. Even this
criterion does not prove completeness for all declarative equations
without showing every generator preserves trees. Unrestricted R is not
reflexive on separately allocated lambdas. At zero fuel even public
reflexivity errors. Thus neither the raw helpers nor fixed-budget success
can be advertised as equivalence relations on all terms.

## Relative interpretations

Assume no axioms or supply sections for every axiom instance. A checked
opaque definition keeps its witness in the interpretation even though
Rust drops the body. Consistency means no closed inhabitant of Empty or
SEmpty. To transfer it to Rust requires the soundness bridge below.

### Schematic universes and pure sets

For each entry d of arity u construct externally a family of meanings
Dᵈ(ν) at ν ∈ ℕᵘ. In environment ρ interpret Const(d,ls) by
Dᵈ(map (fun l => lρ) ls). Definitions use the earlier prefix at that
assignment. Interpret a block jointly, with the last level used only by
the eliminator or producer. The level theorem makes iterated instantiation
strictly compositional. There is no internal product over assignments.
For a fixed derivation at fixed values, close under the referenced
declaration instances including bodies, signatures and universe formation
premises. Earlier source declarations strictly decrease, with a block
treated as one construction. This gives finitely many demands.

In the [K0 Aczel construction](../../crates/core-kernel/lean/CoreKernel/Spec/Consistency.lean),
`ZFSet.{u} : Type (u+1)` and `univSet.{u} : ZFSet.{u+1}` collects the
lifted u-small sets. If the highest **universe object required** is U_N,
use `ZFSet.{N+1}` in this convention, lifting each univSet into it.
Thus U₀ through U₃ use `ZFSet.{4}`. Counting only written subscripts
misses successors (typing Sort(3) at Sort(4) with both objects interpreted
needs U₄) and specialized dependencies. This is a construction bound,
not a lower bound on every consistency proof. K1 has no level-3 restriction.
Even one polymorphic parameter ranges over unbounded naturals. A uniform
external hierarchy needs all finite stages (often written informally
`ZFSet.{ω}` for an ambient bound above them). Lean 4 has no such level
literal or quantification over Lean universe levels by Nat. Use a
metatheoretic scheme of finite proofs, or explicitly assume/build a
coded tower in a larger model. A single bounded Lean theorem does not
by itself give the internal universal theorem.

Interpret contexts as dependent tuples, terms as sections, Π by graphs,
Σ by pairs, universes by the indicated sets, Nat by ℕ, Unit by a singleton,
both empties by ∅. Id and SEq are singleton exactly on equality, Squash
singleton exactly on nonemptiness. J uses the base on the diagonal.
ElimSquash has inhabited output whenever its input exists by applying
the branch to any witness. Uniqueness gives strict computation without
choosing a witness as output. UnsquashEmpty has empty domain. Extensional
graphs and pairs validate η. These choices validate UIP, so use a
different interpretation to test independence.

### Initial algebras and finite observations

Fix parameters. Combine plain fields of c into a dependent tuple a.
Recursive positions are pairs (slot,d) with d in that slot's telescope.
The raw exclusion gives this rearrangement by exchange past independent
children. For sets the polynomial at (i,z) sums over (c,a) with r(a)=z,
taking the product over positions of the child fibres at (j,q(a,d)).
Use well-founded trees. The constructor grafts, and recursion on immediate
subtrees with the dependent motive gives exactly the minor and IH rule.
For smallness fix the root bound and collect only reachable members.
Their sorts cannot increase along edges. All labels and positions are
small at this bound. Trees embed by labelled finite addresses in a
power set of small data in a Grothendieck universe. Restrict to legal
well-founded trees with the prescribed output. Even for large set
indices the output test is a predicate on small data. No large index
needs storage. Use the same tree representation across roots.

For codata put A(z) equal to the tuple of plain observations, B(z)
the sum of recursive telescopes, t(z,b) their destination. Empty products
are Unit and empty sums Empty. The indexed Petersson–Synek functor is
```
F(Y)(z) = A(z) × (Π b:B(z). Y(t(z,b))).
```
In sets store a plain tuple at each legal finite path. Read the root and
restrict to a child by prefixing one move. From any coalgebra label a
path by iterating its steps. This commutes with observation by definition
and is unique by induction on path length. Hence a final coalgebra.
Small indices bound all path data. With large set indices one can instead
generate reachable nodes by depth from a fixed root, taking small sums
of small successor sets at each stage and a countable union. Use local
move labels, omitting large index values. Large state is never stored.

There is also a direct **intensional** computation argument for these
independent records. Define by Nat recursion into families
```
D 0 z       = A(z)
D (n+1) z   = Π b:B(z). D n (t(z,b))
X z         = Π n:Nat. D n z
run 0 z w       = plainSteps z w
run (n+1) z w   = λ b. run n (t(z,b)) (next z w b)
```
Use Corec z w = λ n. run n z w, plain observations from depth zero
and recursive observation b by λ n. x (Succ n) b. Both equations compute
even with n open. Finite sums select a slot by case analysis. Nat and
finite tags can use W with the corresponding elimination rules. This
needs large elimination to define D, and level-correct tuple and sum
formation (or universe lifting in the target). It uses neither equality
of infinite functions nor internal finality.

**Strength ledger.** With the same predicative hierarchy, Π, and existing
base rules, the set constructions require no new inaccessible for either
extension. The usual reduction of indexed trees to W uses unindexed
labelled trees plus a recursive goodness predicate checking each output
by Id and each subtree recursively. For example, at a common level let
Z be the tagged sum of the index telescopes, L the sum of constructor
labels with plain data, o : L → Z the output and t : Π a:L. B(a) → Z
the input at each recursive position. With W = W(a:L). B(a) define
by large W elimination
```
Good (sup a k) z = Id(Z,o a,z) × (Π b:B(a). Good (k b) (t a b))
Tree z           = Σ w:W. Good w z.
```
Grafting uses the first projections of the children for k, reflexivity
at the root and their second projections for the remaining data.
A candidate induction proof recurses on w with motive quantifying over
z and Good w z, uses J on the output path (varying z), then applies the
minor to the repacked children and the recursive results. This explains
both the size condition on Z and the need for a varying index motive.
For a syntactic translation one must also eliminate dependently over
the goodness witnesses and recover judgmental ι for every field telescope.
In particular splitting a function returning a Σ into child data and
proofs and reassembling it needs the right η laws. For unequal member
levels a single maximum-level W can overshoot a smaller member's sort.
One route is to process strongly connected components (equal levels
within each), treating earlier components as parameters and computing
their IHs separately. Prove substitution coherence across level
specializations. These steps and a translation of the strict proposition
rules if absent in the target are **not proved here**. Closure in an
inaccessible model does not establish zero proof-theoretic increase over
bare W + Id + Σ + binary sums + Unit + Empty. The relative model bound
and the observation encoding are the narrower conclusions available here.

### Groupoids and the index bound

Use [no-uip-model.md §§2–3](no-uip-model.md). Contexts are groupoids,
types split functors, terms functorial sections, substitution precomposition.
At level zero use small sets and bijections as codes, above it small
groupoids and strict isomorphisms. Id is the discrete hom-set with
conjugation action. J transports the base along the given arrow from the
fixed endpoint, strictly identity at reflexivity. SEq tests existence of
an arrow, Squash existence of an object, returning literal terminal or
empty fibres. These tests are invariant under transport. The eliminators
work as for sets by strict uniqueness. At the universe of small sets the
two bijections of a two-element set give distinct loops with empty Id
between them. Thus UIP fails provided the nominal extension validates
the model.

For an indexed constructor use the **homotopy fibre** of its output map.
At z a node carries its shape a and an arrow e : r(a) → z, together with
a section of the child family over positions. A shape arrow h must satisfy
e' ∘ r(h) = e, with compatible child arrows. Transport in z postcomposes
e. The constructor uses identity, and elimination transports the minor
along e, including the induced arrow of trees. At identity this gives
the intended β. With small indices these hom-sets are small and at level
zero on discrete indices the extra datum is unique when present.
Parameters are fixed before forming fibres, so no sum over a large
parameter groupoid is required.

**Why a uniform relaxation fails.** Suppose in parameters A:U₁, a:A
one allowed index y:A for a U₀ family R(y) with the sole constructor
c:R(a). There are no fields. Large elimination defines
decode : Π y. R(y) → Id(A,a,y) by sending c to reflexivity. For every
automorphism g of a, transport c along g. Naturality of decode into the
discrete hom family forces decode at this object to be g (postcompose
identity by g). Thus distinct g give distinct objects in R(a). Choose
A a one-object groupoid with automorphism group of cardinality κ₀,
for example the direct sum of κ₀ copies of the two-element group.
This is κ₁-small but R(a) cannot be κ₀-small. In sets the same family
just tests equality. This argument uses only the constructor and
eliminator, so changing the tree representation cannot repair it.
It refutes unrestricted large indices for induction. It does not show
every larger index is unsafe, or force the same necessity for negative
records. For records the common bound suffices for the small indexed
functor construction. Use section groupoids for D above, with actions
on moves and their dependent destinations, and the product over n.

**Remaining model obligation.** Construct the simultaneous split tree
families on objects *and arrows*, including varying parameters. Bound
section data and tree ranks (choose a regular cardinal above all branching
sizes below the inaccessible), prove functoriality, strict reindexing,
and the dependent section computation on morphisms. For codata verify
that the tuple and finite-depth constructions commute strictly with
substitution and give both β laws on sections. Abstract existence of
initial/final objects up to equivalence alone does not give these strict
laws. In particular the linked argument for earlier formers is not a
mechanized no-UIP theorem for K1.

## Decision on sAcc and Fix

Neither is in K1. To make the [proposal](minimal-core-redesign.md)
testable, fix A, R : A → A → U, P : A → U and
```
step : Π x. (Π y. R y x → P y) → P x
intro : (Π y. R y x → sAcc y) → sAcc x
Fix x : sAcc x → P x
Fix x (intro f) → step x (λ y r. Fix y (f y r)).
```
Assume judgmental irrelevance at sAcc, with no general large eliminator.
For this rule alone, given typed constructor inversion at x, substitution
types f y r at sAcc y, hence the lambda at the step domain and the
contractum at P x. This is the local subject-reduction calculation.
If x is an implicit constructor index recover it by inversion first.
It says nothing about type preservation for an algorithm using invalid
head discrimination.

In sets take the least accessible subset. In groupoids iterate the
predicate “every predecessor with a relation witness is already in the
subset” from empty by transfinite stages, taking unions at limits.
Transport gives a bijection of predecessor data with inverse transport,
so each stage is invariant, including the least entry rank. Interpret
membership by literal terminal/empty fibres. At accessible x every
predecessor has lower rank. Recursion on that rank supplies the values
for step and, on arrows, uses the lower-rank section laws for the
recursive argument. Identity and composition then follow from step's
section laws. Evidence plays no role. This suggests a split interpretation
for this restricted rule. Formalizing rank stability under substitution
and strict equality of section data is still required. Ordinary Acc
being propositionally subsingleton with funext would not alone justify
judgmental irrelevance.

**Open terms give a specific failure.** In a context with p:sAcc x
and f:Π y. R y x → sAcc y take P constant Nat and step constantly Zero.
Congruence and irrelevance give
```
Fix x p ≡ Fix x (intro f) ≡ Zero.
```
Guarded WHNF leaves the left neutral. A rigid neutral versus Zero test
fails. Thus that comparison is incomplete for the proposed
equations. This example alone does not refute transitivity of the
strategy that always forces first. Unconditional unfolding
is no solution. Take A = Unit, R constantly Unit, P constantly Nat and
step x k = k x Triv. In a hypothetical accessible context unrestricted
recursive unfolding demands the same x forever. Open checking must work
even in semantically empty contexts.

There is also a conservativity test. With ordinary Acc an opaque variable
and an introduction need not be judgmentally equal. Erasing sAcc to
Acc therefore fails to preserve the displayed conversion. Squash cannot
extract a relevant recursive result. A replacement needs a comparison stable
under substitution that accounts for invisible evidence, normalization on
open contexts, typed inversion and a computational interpretation into
the base. **Stay with Acc + Below** unless such proofs and a measured
benefit are available.

## Plan: data types keep the logic consistent

*2026-12-24, for the rules at `da43266103b9`.* Nearly all of the library uses data types,
so a proof that K1 is safe has to cover them. This was the plan for a Lean theorem in
[`lean/k1`](../../lean/k1/README.md), and all its steps are done (`consistent` in `Signatures.lean`,
and `Checked.empty_needs` in `Finite.lean` for what the kernel checks):

> Take any list of declarations that follow the rules, with inductive blocks and
> coinductive records, without axioms, and with universes up to 3. No closed term has type
> `Empty`.

[What it doesn't say](#what-this-theorem-doesnt-say) is as important, above all that nothing
connects it to the Rust kernels.

The proof gives each type a set and shows that every rule is true of sets. `Empty` is the
empty set, so nothing is in it.

The log is in [a closed issue](../../issues/k1-data-types-consistent-in-lean.md). What connects
the proof with the kernel is [the next one](../../issues/k1-lean-checker-with-data-types.md).

**Size:** about 4,400 lines of Lean in steps 2 to 5. My estimate was 2,500 to 3,500. For comparison, the
core rules took 2,100 lines.

| Step | What | Lines |
| --- | --- | --- |
| 0 | Sets for mutual indexed families and indexed records. **Done** | 224 |
| 1 | Prove the core for K1's own rules, not for a stricter version. **Done** | 24 fewer |
| 2 | Write down in Lean what a declaration adds. **Done** | 340 |
| 3 | Give telescopes, constructor fields and recursive positions their sets. **Done** | 1,600 |
| 4 | Show that each new constant is in its type, and that its reduction is true. **Done** | 2,150 |
| 5 | Add the new rules to the main induction, and conclude. **Done** | 460 |

**Step 0, done.** `treeSet` is a block and `recordSet` a record, each with its
constructor, eliminator, computation rules and universe. Two questions were open:

- *Can members of a block have different sorts?* Say `A : Sort 0` and `B : Sort 1` in one
  block, where `B` contains an `A`. One big set of trees for both would be too large for
  `A`. `tree_restrict` shows that a tree in `A` only uses constructors that `A` can reach,
  and those are small.
- *Is it safe that ι doesn't compare parameters?* `Rec p … (C p' f)` reduces without a look
  at whether `p` and `p'` agree. For typed terms it's safe. A tree determines its label,
  children and index (`tree_inv`), and a function determines its domain (`piSet_domain`). The
  label has everything that the reduction needs from `p'` (step 3). So this proof doesn't need injectivity
  of `Const` applied to arguments, which subject reduction does.

**Step 1, done.** `K1.Model` used to ask for more than K1 does. For `(λ x: A. b) a → b[a]` it wanted
a proof that `a : A`, and similar for `Succ`, `MkSquash` and `UnsquashEmpty`. K1 only knows that
the whole term has a type. Getting from there to `a : A` seems to need injectivity of Π, and
in sets Π isn't injective. The proof avoids that. Its induction also says that a
typed term has well-behaved parts (`Fits`): in `f a`, the value of `f` is a function on some
set that contains the value of `a`. For a λ that set must be its own domain, by
`piSet_domain`. No rule needed a condition that K1 doesn't have. The bound on universes is
now the only difference between the rules in `Model.lean` and in `Typing.lean`, which
the checker in `CheckSound` is proved to follow.

**Step 2, done.** `Declare.lean` has the generated types of families, constructors, recursors,
projections and `Corec`, and the reductions. `Step` got one new case, "a reduction that the
signature lists", and the comparison got one for structures with η. Proofs about signatures
without data types say so (`Bare`) and close these cases at once. Reduction is still
deterministic for every signature (`step_unique`).

The generated types are long and easy to get wrong. A Rust test
(`crates/k1/src/lean_tests.rs`) writes `Generated.lean`, which has the types and reductions that
`crates/k1` gives three examples: a mutual indexed block, a structure with η and a record. Lean
checks that `Declare.lean` gives the same, and the test fails if the file isn't
current. I put 15 mistakes into `Declare.lean`, such as a shift that is off by one, or the levels
of the recursor in place of those of the constructor. The comparison found each of them.

**Step 3, done** (`Telescope`, `Family`, `Block`, `Values`). Parameters are part of the environment. A
label is a constructor's number with a tuple of its plain fields, a position is a recursive field
with a tuple of its arguments. The label also remembers the domains and index arguments of
each recursive field. Otherwise ι would fail in the model. Take a field
`Π (x : p) (e : Empty). X p`. No value of `x` and `e` exists, so without a record of the domains,
the trees for `p` and for `p'` are the same set. But the hypothesis is a λ over `p'`, and the
minor premise expects one over `p`. The domains and indices fit into the label
because the kernel requires them to be small. Later fields can't mention a recursive one, and
`Nominal.Raw` says so. The values of indices and arguments therefore depend on the label only.

**Step 4, done** (`Recursor`, `Admit`, `Structures`, `Records`, `Corec`). A recursor takes parameters, motives,
minor premises, indices and a tree, each shifted past the others. The mathematics is `tree_rec` and
`record_corec`. A structure with η has one constructor and only plain fields, so its set is a set of
tuples.

A block's fields are typed while its families are only names. To learn that the fields are small
one needs a value for the families, and that value should be the set of trees, which needs small
fields. A first model breaks the circle: each family is the largest set of the universe below
(`low_valid`). It shows that the fields are small, because their sizes don't depend on the families.

**Step 5, done** (`Model`, `Signatures`). Data types extend `SigValid`, like definitions do.

**Then: one check covers all levels** (`Natural`, `Once`, `Finite`, 1,370 lines). The kernel checks a declaration once, with
level parameters, and step 5 asks for a check at every instance in use. The one check gives the others, because
all generated types and reductions commute with putting in levels. The theorem is now about `Checked`, which
uses the kernel's own rules without a bound: *if the kernel accepts a proof of `Empty`, then that proof needs
`Sort u` for some `u ≥ 3`*. An example has the polymorphic identity, `List.{u}`, the natural numbers, a structure and a
record in one development, each with one check. While a block is checked, only its families are there, in the theorem and in the kernels. Until
2026-12-24 the kernels already had earlier constructors and projections, and η of the structure.

**One rule was wrong in one kernel.** `Projₐ p z (Corec p' S g z' w)` reduces to a term with the field's domains
and indices in it. `crates/k1` took these at the *levels* of the projection and the *parameters* of the
`Corec`. The proof needs both from the `Corec`, as `k1-arena` had it, and `crates/k1` now has too. For a typed
term, the kernel's comparison makes the levels equal, and I know no way to misuse the old rule. But safety then rests on
a property of conversion that nobody has proved. No other rule needed a condition
that the kernels don't check.

**Levels need a limit.** `Sort 3` has no type in this model. So `List.{u} (A : Sort u)` can't pass the
checks at `u = 3`, and a theorem that asks for them at every level says nothing about `List`. A signature
therefore has a set of instances in use (`usable`). The checks are needed at those, and terms
may only use those, for example all levels up to 2.

### What this theorem doesn't say

- **Every universe.** The bound is a number in Lean. With the universes as a parameter, any
  fixed bound works, at one more universe of Lean each. One proof for all bounds needs the other
  model, `K1.RawConv`. It covers all levels, but no definitions at all. Adding definitions
  and data types there is a second project, probably larger than this one. The library
  writes nothing above `Sort(1)`. I didn't measure which levels its generic definitions are
  used at.
- **That K isn't provable.** In sets, any two proofs of an equality are equal.
- **That checking always ends**, or that reduction preserves types.
- **That the Rust kernels follow the rules.** `CheckSound` has a checker in Lean for the core. It
  would need data types too, perhaps 1,000 lines. After that, that checker could check the
  library itself, which says more than a comparison of Rust with Rust.

## Lean 4 twin and trust boundary

Use two layers, unbounded inductive derivations and a partial executable
machine with explicit errors. Suggested files and obligations follow.

1. `K1/Level.lean` — finite canonical maps, valuation, merge and scan
   invariants, radix-table refinement, checked arithmetic and charges.
   Distinguish raw u16 keys from valid keys below the declaration arity.
2. `K1/Syntax.lean` — mirror Node, declarations and entry metadata,
   telescopes and application stacks. Prove that only the second children
   of Pi, Lam and Sigma increase binder depth. Prove exact u64 loose
   count (even Var(u32::MAX)), hence the skip when loose ≤ cut.
   In replace(args,up,cut), preserve lower slots, substitute slot cut+j
   by the reversed j-th argument lifted by cut, and send remaining i to
   i−|args|+up. Prove identity, composition, weakening, exchange where
   independent, commutation with levels, and closedness of global entries.
   Empty level arguments skip traversal only on level-closed inputs.
   Model sharing by erasure. Pointer identity implies syntax equality,
   hash equality never suffices. Account separately for iterative Arc
   destruction and host stack use.
3. `K1/Typing.lean` — define abstract signatures with computation data,
   context formation, typing, equality and typed substitution mutually.
   State regularity, context conversion, universe instantiation and
   prefix weakening. Retain opaque witnesses in a validity relation.
   Declare abstract nominal rule schemas here to avoid import cycles.
4. `K1/Conv.lean` — implement the WHNF stack, successful traces and
   mutually calling infer/check/comparison using abstract validated rules.
   Prove head separation and injectivity independently (for example via
   a syntax-sensitive domain model as in K0). A set model identifying
   Empty and SEmpty cannot do this. Prove uniqueness, typed reduction,
   neutral synthesis and positive comparison soundness by a well-founded
   dependency order. Handle stuck scrutinees, overapplication, skipped
   pointer branches, numeric overlap, motive checks and J explicitly.
   Keep normalization and negative-answer completeness separate.
5. `K1/Nominal.lean` — refine the schemas by raw scans, generated
   telescopes and iota metadata. Prove valid lookup in the staged prefix,
   exact arities, contiguity of IDs, field independence and forbidden
   slot updates. Verify insertion of motives before fields, later fields
   and prior IHs before recursive binders, prior minors outside each
   minor, and S, state and earlier steps at their distinct cutoffs.
   In `Fuel::recursive` replace actuals under j earlier domains and
   under all domains in indices, lift builder and child, apply fresh
   variables outermost first. Derive exact saturated value lengths from
   typing before indexing slices. Check which head supplies each level
   vector. Prove each generated entry well formed even where Rust checks
   a telescope and tail separately.
6. `K1/Model.lean` — validate declarative rules at bounded instances
   first, with an explicit tower interface, then prove the no-empty
   corollary. Keep split groupoid validation and independence separate.
7. `K1/CheckSound.lean` — induct on successful machine runs and declaration
   lists. For a valid Δ prove successful infer gives typing, successful
   checked whnf (including `whnf_in` after telescope validation) preserves
   type and equality, `def_eq = Ok(true)` gives a common type and equality,
   and successful add extends validity by exactly its returned range.
   Def requires a sorted type and checked body before selecting Def or
   Opaque. Axiom requires a sorted type and adds an explicit assumption.
   `check_decl` only returns pending entries. On error publish none.
   Finally compose with model soundness for axiom-free replay.

### Refinement checklist

* [lib.rs](../../crates/k1/src/lib.rs) and [expr.rs](../../crates/k1/src/expr.rs)
  use u32 IDs and indices, a representable exclusive range end, checked
  extra u16 universe slot, u64 literals, levels and fuel. Unbounded Nat
  is still expressible by Succ. Prove machine-word bounds also for
  intermediate usize sums, casts, indexing, `expect` and `unreachable!`.
  Do not assume arbitrary host allocations succeed.
* MAX_DEPTH = 160 limits nested instrumented calls independently of
  ticks. Width checks cover parameters, index lists, fields, recursive
  telescopes and the inductive parameter + member + constructor count.
  The explicit member test is 1 through 65536 before that width bound.
  These are not a global generated expression depth limit. Track enter
  and leave, loop ticks, charge subtraction and early errors. Fuel is
  neither a memory bound nor a proof of total normalization.
* [wire.rs](../../crates/k1/src/wire.rs) needs a separate parser theorem.
  Check magic, little-endian counts, tags, booleans, backward DAG edges,
  shared subtree depth, canonical offsets (initial validation at
  u16::MAX then actual scopes), aggregate node, element, offset and
  declaration limits and no trailing bytes. Decode is untrusted.
  Replay starts empty, shares fuel and reconstructs all entries from
  source declarations. Failure returns no partial environment.
* A Lean twin proves properties of its own machine. Relating Rust runs
  requires a simulation or independently replaying the same artifact
  with a verified decoder and checker. Differential tests such as the
  [Rust suite](../../crates/k1/src/tests.rs) are useful regression
  witnesses, never a substitute for that bridge.
