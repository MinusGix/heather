# Casting: what a cast is in Heather, and how it is written

Date: 2026-10-30. Status: **decided 2026-10-30** (§8: option B, `↑`, and the
recommended answer to every other question); §6.4 is the open design.
**What is built in K1 is §18.** §9 to §17 are about the toolchain before it.
Owner: [casting-standard](../../issues/casting-standard.md). Consumer:
[push-cast-through-embeddings](../../issues/push-cast-through-embeddings.md).

Heather has avoided a coercion story so far, deliberately: every past round
that met one declined it (the `Expr`/`Ty` bridge coercion was built and
retired, `docs/language/surface-polymorphism.md` §5; implicit `Ok`-wrapping was
refused, `issues/prelude-option-and-friends.md` 2026-08-13; `Pos` chose
search over insertion, `docs/library/positivity-evidence-design.md` §4). Meanwhile
the library grew a numeric tower whose casts are written five different ways
and recognized by four tactics, each by its own spelling. This note proposes
the standard: what counts as a cast, how one is written, what it elaborates
to, and how tactics move casts around.

**The proposal in one paragraph.** A cast is an *explicit mark with an
inferred target*: `↑x` says "a cast happens here", and the elaborator decides
which one from the expected carrier, by the same bounded bidirectional
protocol numerals already use. Only lossless embeddings, declared as edges of
one cast graph, can be written `↑`; every lossy conversion stays a named
function. A cast elaborates to the edge functions themselves, composed along
the one path the graph allows, so `↑n` at `Rat` *is* `Rat::ofInt(OfNat(n))`,
the term the numeral `3` already has the shape of. Each edge carries its law
table, and one tactic family (`push_cast`, `norm_cast`) reads it, so `ring`,
`linarith`, `mono` and `intervals` stop recognizing casts by hand. Nothing is
ever inserted where the source did not write `↑`, and a mismatch that a cast
would fix gets a diagnostic that says so.

## 1. What the library does today

Counts are over `lib/` at `f61b59d`.

### 1.1 Five spellings for one idea

| Edge | Spelled | Uses | Laws named |
|---|---|---|---|
| `Nat → Int` | `OfNat(n)` (constructor), `n.int()` (method, `int.hthr:658`, unfolds to `OfNat(n)`) | 1325 / 731 | `Int::ofNat_add`, `ofNat_mul`, `ofNat_le_iff` |
| `Int → Rat` | `Rat::ofInt(i)` | 127 | `Rat::ofInt_add`, `ofInt_mul`, `ofInt_le`, `ofInt_inj` |
| `Rat → CReal` | `CReal::ofRat(q)` | 268 | `CReal::ofRat_add`, `_mul`, `_neg`, `_inv`, `_le`, `_lt`, … |
| `Int → Dyadic` | `Dyadic::ofInt(i)` | 11 | `Dyadic::ofInt_le`, `ofInt_lt` |
| `Dyadic → Rat` | `d.rat()` (method) | 464 | `Dyadic::rat_add`, `rat_mul`, `rat_ofInt`, … |
| `Nat → Rat` | no function: `Rat::ofInt(OfNat(n))` | 76 | `Rat::ofNat_nonneg` |
| `Dyadic → CReal` | no function: `CReal::ofRat(d.rat())` | — | `Dyadic::real_add`, `real_mul`, `real_neg` |
| `Finite(F) → Rat` | `x.val()` | 6 | — |
| `BitVec(n) → Nat` | `x.toNat()` | 1006 | `BitVec::toNat_ofNat`, `toNat_lt_pow`, … |
| `Char → Nat` | `c.toNat()` | 1 | — |

and the lossy direction, which is a different kind of thing:
`BitVec::ofNat` (wraps mod `2^n`, 966 uses), `Int::toNat` (truncates at 0),
`Interval::of_rat(q, p)` (rounds outward at precision `p`).

Three conventions are mixed: `Target::ofSource(x)` (static), `x.target()`
(method on the source) and a bare constructor. Composite casts have no name
and are written as the composition, and lemma names follow whichever
spelling the edge has (`Rat::ofInt_add` vs `Dyadic::rat_add`), with the
composite's laws named for a function that does not exist
(`Dyadic::real_add`).

### 1.2 One cast that is already implicit: numerals

`docs/language/carrier-directed-numerals-design.md` is the one place the language
already inserts an embedding: a numeral checked at `A` resolves
`Numeral<A>` and applies its `ofNat`, so `3 : Rat` elaborates to
`Rat::ofInt(OfNat(3))` and `3 : CReal` to `CReal::ofRat(Rat::ofInt(OfNat(3)))`.
It is narrow on purpose: checking position only, a bounded search for an
anchor leaf in an operator spine (`operator_carrier_leaf`,
`crates/elab/src/surface.rs:19`), no delayed metavariables, `Nat` by default.
Characters, strings and decimal literals follow the same ladder
(`crates/elab/src/literals.rs`). It works and nobody has wanted to retire it.
It is also the precedent this proposal builds on: a literal is notation for a
value at a carrier, not a conversion of a value someone already has.

### 1.3 Tactics recognize casts by spelling, each its own way

- `omega` reads `OfNat(e)` / `int::OfNat(e)` through the Nat side
  (`crates/elab/src/omega_cert.rs:822`, `:1031`).
- `ring` at `Rat`/`CReal` reads a cast of a Nat sum, product or successor as
  an atom with a definition, by recognizing `…OfNat(e)…` with only closing
  parentheses after it (`docs/tactics/ring-normalization-design.md` §8, "Casts"),
  with its own push lemmas `RingExpr::of_nat_add`/`of_nat_mul`/`of_nat_succ`.
- `bv_omega` reads `toNat`/`ofNat` of words (`crates/elab/src/bv_omega.rs`).
- `intervals` has an `OEmbed` operation for `CReal::ofRat`
  (`lib/std/tactic/interval_tactic.hthr:146`).
- `mono` knows no casts, which is why `interval.hthr` names `rat_add` at
  every bound (`docs/library/interval-proof-shapes.md` §2) — the trigger issue.

And the classes carry embeddings with laws already: `CommRingOfInt.of_int`
with its four homomorphism laws (`lib/std/algebra/semiring.hthr:162`) and
`OrderedField.of_nat` with two (`docs/library/constructive-ordered-field-design.md`).

### 1.4 Where it hurts

- **Spelling is identity.** Evidence search, `rel_cong` and the tactics
  compare spellings (the note on `Numeral<Rat>`, `rat.hthr:80`), so
  `n.int()` and `OfNat(n)` are two atoms to `ring` though they convert, and
  `Dyadic::ofInt(n).rat()` and `Rat::ofInt(n)` are two values related only by
  `Dyadic::rat_ofInt` (a diamond, bridged by hand at
  `lib/std/num/float/error.hthr:346`).
- **Image laws by hand.** Every arithmetic step on bounds owes a
  homomorphism law on the side it happens on (the issue's example).
- **Noise in statements.** `x * CReal::ofRat(Rat::ofInt(OfNat(n + 1)))`
  (`ring_field_tests.hthr:37`) says "`n + 1` as a real" in 40 characters.

## 2. How other systems do it

From the systems' documentation and long use, not re-measured here.

**Lean 4 / Mathlib.** Coercions are inserted when unification fails at a
known expected type: `Coe`, `CoeTail`, `CoeHead`, `CoeOut`, `CoeDep`
(value-dependent), `CoeFun`, `CoeSort`, chained through `CoeT`. Instances
are unfolded at elaboration, and `@[coe]` heads (`Nat.cast`, `Int.cast`,
`Subtype.val`) are displayed as `↑x`. The numeric tower runs through classes
(`NatCast`, `IntCast`, `RatCast`), so `((n : ℤ) : ℚ)` and `(n : ℚ)` are
different terms, related by simp lemmas (`Int.cast_natCast`). Inside
arithmetic, `binop%` computes the "maximal" carrier of an operator tree and
casts at the *leaves*: `(a + b : ℤ)` with `a b : ℕ` is `↑a + ↑b` (Lean 3 cast
at the root; the change moved where truncated subtraction bites). The cast
tactics are a tagged simp set: `@[norm_cast]` lemmas are classified as
*move* (`↑(a + b) = ↑a + ↑b`), *elim* (`↑a = ↑b ↔ a = b`) and *squash*
(`↑↑a = ↑a`); `push_cast` moves casts to the leaves, `norm_cast` moves them
up and eliminates them, `exact_mod_cast`/`assumption_mod_cast` compare up to
that normal form, and `zify`/`qify`/`rify` lift a goal into a bigger
carrier. What users fight: the target of `↑x` is invisible in goals; where a
cast landed depends on elaboration order and unification failure; diamonds
between composite casts need squash lemmas; and `↑(n - 1)` vs `↑n - 1` is
the classic Nat-subtraction trap, made worse by not seeing which was
inserted.

**Coq / Rocq.** `Coercion f : A >-> B` declares an edge of a global
coercion graph; paths are composed, inserted on mismatch, and Coq reports
"ambiguous paths" when two paths join the same classes (newer versions
accept them only if the paths are convertible). `Funclass`/`Sortclass`
coercions too. The standard library writes the numeric tower *explicitly*
(`Z.of_nat`, `IZR`, `inject_Z`) with numerals resolved by notation scope
(`%Z`, `%R`), and `lia`'s preprocessing `zify` pushes `Z.of_nat` inward.
**Mathematical Components** is the interesting middle: subtype projections
(`val`) and structure projections are coercions, but numeric casts are
explicit *postfix notations*: `n%:R` (Nat into any ring), `n%:Z`, `x%:num`,
with laws named by cast and operation (`natrD : (m + n)%:R = m%:R + n%:R`,
`natrM`, `ler_nat`). A cast is two characters, always visible, and its
target is inferred.

**Agda.** No coercions at all. The standard library writes `+ n` (the
constructor `+_`), `toℕ`, `fromℕ`, `ℤ→ℚ`, explicitly. Literals are
overloaded through the `Number` record (`fromNat` with a `Constraint`, which
is how `Fin` literals check their bound) — Heather's `Numeral` plus its `Fin`
rule is the same design. The cost is noise: casts are full names.

**Idris 2.** Idris 1 had `implicit` conversion functions; Idris 2 does not.
What remains is the `Cast from to` interface: `cast x` is explicit, and its
target comes from the expected type. Literals go through `fromInteger`,
`fromString`, `fromDouble`. One lesson to not copy: `Cast` covers lossy
conversions (`Double → Int`) under the same name as lossless ones.

**Rust** (the surface Heather's syntax resembles). No implicit numeric
widening. `From`/`Into` are lossless by convention and `x.into()` takes its
target from the expected type; `TryFrom` is the partial one; `as` covers
primitive casts *including truncating ones*, which is widely regretted
(Clippy's `cast_possible_truncation` and friends exist to flag it).

What the survey says, in one line each:

1. Every system that keeps implicit insertion pays in diagnostics (which
   cast? where?) and in coherence lemmas between paths.
2. The systems people praise for numeric code (MathComp, and Lean *with*
   its cast tactics) win on the *tactic* side and on short visible notation,
   not on insertion.
3. "Explicit mark, inferred target" (MathComp's `%:R`, Idris's `cast`,
   Rust's `into`) is the stable middle ground.
4. Lossless and lossy conversions must not share a spelling.

## 3. What a cast is: three kinds of conversion

The standard sorts every conversion into one of three kinds, and only the
first is a cast.

1. **Embeddings** — total, injective, and the source is a substructure of
   the target: `Nat → Int → Rat → CReal`, `Int → Dyadic`, `Dyadic → Rat`,
   `Finite(F) → Rat`; later a subtype's projection to its ambient type
   (`Pos<Nat> → Nat`), `Fin(n) → Nat`, `Char → Nat`, and `BitVec(n) → Nat`
   (injective, but its laws are conditional, §6.3). These are written `↑`.
2. **Lossy conversions** — not injective or not total: `BitVec::ofNat`
   (wraps), `Int::toNat` (truncates), floor/round from `Rat`, a float's
   `round(mode)`. **Always a named function, never `↑`.** Their name should
   say what is lost (`wrap`, `truncate`, `floor`); renaming the existing ones
   is a separate, optional tidy (§7.4).
3. **Structural adaptations** — `Prop → Bool` by `decide`, `T → Result<T, E>`
   by `Ok`, `Nat → Pos<Nat>` with a searched proof, a record used as a
   function. These are not casts and do not go through `↑`; each keeps its
   own recorded decision (`issues/bool-from-decidable-prop.md`,
   `issues/prelude-option-and-friends.md`,
   `docs/library/positivity-evidence-design.md`).

## 4. The options

**A. Status quo plus a cast tactic.** Casts stay named functions, written in
full. Add the edge registry and `push_cast`/`norm_cast` (§6) only. Smallest
change; fixes the trigger issue; leaves the five spellings and the noise.

**B. Explicit mark, inferred target (recommended).** `↑x` is a cast whose
target comes from the checking position or an operator anchor; `cast<B>(x)`
names the target where none is known. Only declared embedding edges qualify;
the result is the composed edge functions. Plus everything in A. Nothing is
inserted that was not written.

**C. B, plus leaf insertion inside anchored operator spines.** In an
operator tree whose carrier is decided (by the expected type or an anchor
leaf, the numeral protocol), a leaf whose own type has an embedding edge
into that carrier is cast without a mark: `n + x` with `n: Nat, x: Rat`
elaborates to `↑n + x`. This is Lean 4's `binop%` restricted to lossless
edges and to operator notation. "Smart", bounded, but implicit: the source
`n + 1 - x` hides which subtraction ran.

**D. General coercion on mismatch** (Lean `Coe`, Coq `Coercion`) at every
checking position, including function arguments. Rejected: it is the
mechanism every past Heather round declined, for the reasons recorded there
(the elaborated term diverges from the written one, which is what `refl`
unfolds, diagnostics print and theorems are stated over), and it is where
the survey's costs live.

| | A | B | C | D |
|---|---|---|---|---|
| Source shows where a cast is | yes (full name) | yes (`↑`) | no, inside arithmetic | no |
| Source shows which cast | yes | no, inferred | no | no |
| `Rat::ofInt(OfNat(n + 1))` reads | as is | `↑(n + 1)` | `↑(n + 1)`; bare `n + 1` at `Rat` means `↑n + 1` | `n + 1`, at the root or the leaves by elaboration order |
| New elaborator machinery | none | a checking-only leaf in the numeral protocol | B + leaf search per operator node | coercion insertion everywhere |
| Diagnostics | unchanged | name the edge on a `↑` failure; suggest `↑` on a mismatch | must explain insertions | must explain insertions |
| Reversible later | — | to C, cheaply | to B, costly (source loses marks) | — |

## 5. The recommendation: B, in detail

### 5.1 The cast graph

An edge is a registered map. The sketch below shows only the map, as a
one-field class the way `Numeral` is; §5.6 refines it so that an edge is a
*morphism value* (the map and its laws as a record), which is the form that
also replaces the combined classes (`CommRingOfInt`, `OrderedFieldOfInt`, the
proposed `OrderedFieldOfRat`):

```heather
class Cast<A, B> { cast: A → B }

instance Cast<Nat, Int>      { cast := OfNat }
instance Cast<Int, Rat>      { cast := Rat::ofInt }
instance Cast<Rat, CReal>    { cast := CReal::ofRat }
instance Cast<Int, Dyadic>   { cast := Dyadic::ofInt }
instance Cast<Dyadic, Rat>   { cast := Dyadic::rat }
```

declared beside the target type (an edge into `Rat` lives in `rat.hthr`,
where `Numeral<Rat>` is), and visible exactly when both types are. Only
*primitive* edges are declared. A composite cast is the composition of the
edges along a path, found by the elaborator, never declared as its own
instance — so `Nat → Rat` is `Rat::ofInt(OfNat(n))` and needs no
`Rat::ofNat`.

**Paths are unique by the shortest-path rule.** Between two types the
elaborator takes the shortest path; two shortest paths of the same length is
a refusal *at the edge declaration that created the second one*, naming both
paths. `Int → Rat` directly (length 1) beats `Int → Dyadic → Rat`
(length 2), so `↑i : Rat` is always `Rat::ofInt(i)`, and
`Dyadic::rat_ofInt` becomes the one coherence law the cast tactics use to
normalize the long path to the short one (a *squash* law, §6.1). Why
shortest: it is the spelling the numerals already produce (`Numeral<Rat>` is
`Rat::ofInt(OfNat(n))`, the `Nat → Int → Rat` path), so `↑n` and `3` have the
same shape and `ring`'s existing reading serves both.

**One spelling per edge.** `↑n : Int` is `OfNat(n)`, not `n.int()`. The
method stays (it is convenient in code that wants no `↑`), but the cast
tactics normalize `n.int()` to `OfNat(n)` by its δ-step, and new library
statements use `↑`.

### 5.2 Writing a cast

- **`↑e`** is a prefix operator at the precedence of `-` and `¬`. It is a
  *checking-only* form, exactly as `one<A: Numeral>()` is to the numeral
  protocol's classifier: it supplies no carrier and needs one.
  - At a checking position expecting `B`: infer `e : A`, find the path
    `A ⇝ B`, emit the composed edge functions applied to `e`.
  - As a leaf of an operator spine: the spine's carrier comes from its
    expected type or from an anchor leaf (`operator_carrier_leaf`, unchanged:
    `↑` leaves are skipped as anchors, like numerals and `one()`). So
    `↑n * x` with `x: Rat` reads `↑n` at `Rat`.
  - Nowhere else. `let y = ↑n;` is refused: "a cast needs a target here;
    write `cast<Rat>(n)` or annotate `let y: Rat = ↑n`". No delayed
    metavariables, by the numeral design's rule.
  - `A = B` is allowed and elaborates to `e` (so generic code can write `↑`
    where the carrier may already be the target), and is linted when both
    are concrete and equal.
- **`cast<B>(e)`** is the same with the target named, usable anywhere,
  including inference position. It is an ordinary generic function whose
  elaboration is special-cased to unfold to the path, so it never appears in
  a term.
- **Precedence settles the subtraction trap visibly**: `↑(n - 1)` casts the
  truncated Nat difference, `↑n - 1` subtracts at the target. The source
  always says which.

Glyph: `↑` matches the library's existing Unicode operators (`≈`, `¬`,
`⁻¹`, `∑`) and Lean's display, which readers of exported proofs know. The
lexer needs the symbol and the editor grammar its inventory entry
(`tree-sitter` drift, `issues/tree-sitter-grammar-drift.md`). If an ASCII
form is wanted, `cast<_>(e)` is it; no second operator.

### 5.3 What a cast elaborates to, and how it is printed

The term is the edge functions applied, β-reduced through the instance as
the numeral's `ofNat` is: `↑n : CReal` is
`CReal::ofRat(Rat::ofInt(OfNat(n)))`, byte-identical to what is written
today. So nothing downstream changes: `refl`, conversion, module images,
export to Lean/Rocq, and every tactic see the term they see now. The
change is surface-only, and the library can migrate statement by statement.

The speller prints an application of a declared edge (or a path of them)
back as `↑e`, so goals and diagnostics show what was written. In a type
mismatch whose two sides differ under a cast, the speller names the target,
`cast<Rat>(n)`, because there the target is the information the reader
lacks — the Lean complaint (§2) fixed where it matters, without cluttering
every goal.

### 5.4 Smart without implicit: the diagnostic

When a checking position expecting `B` receives `e : A`, and the cast graph
has a path `A ⇝ B`, the mismatch error says so and offers the fix:

```
error: expected `Rat`, found `n: Nat`
  help: `Nat` embeds in `Rat` (Nat → Int → Rat); write `↑n`
```

This is the "smart" half of the user's lean: the elaborator knows the cast
and says which one, at the place it is needed, and the source still records
it. Lossy conversions get the same help naming their function, worded as a
choice (`BitVec::ofNat(n)` wraps mod 2^64; is that intended?).

### 5.5 Why not C now

C is cheap to add later (the leaf search already exists for numerals) and
expensive to take back (sources written under C have lost their marks). B
also produces the data that decides C: once the library is migrated, count
the `↑` per statement. If it is dense in exactly the arithmetic spines C
would cover — e.g. `interval.hthr` bounds — C can be turned on per module
(an attribute, like the lint profile) rather than language-wide.

### 5.6 An edge is a morphism, not a combined class

Added 2026-10-30, after Minus's objection (on
[interval-containment-once-over-ordered-field](../../issues/interval-containment-once-over-ordered-field.md))
to classes like `CommRingOfInt`, `OrderedFieldOfInt` and `OrderedFieldOfRat`,
which fuse a structure with one particular map into it. The cast graph wants
the same split, so the standard is:

- **A morphism is data.** A record per kind of structure-preserving map,
  indexed by the two carriers' relations and operations the way the layers
  are (`docs/library/constructive-ordered-field-design.md`):

  ```heather
  record OrderedRingHom<A, B>(…A's ≈ < <= + *…, …B's…) {
      map: A → B,
      map_respects, map_zero, map_one, map_add, map_mul,
      map_le_iff, map_lt_iff,     // order-embedding: preserves and reflects
  }
  ```

  with weaker records (`RingHom`, `OrderEmbedding`) for edges that are not
  ordered-ring maps. The structures stay plain `OrderedField`, `CommRing`.
- **A cast edge is a registered morphism value**, not an instance of a
  combined class: `Rat::ofInt_hom: OrderedRingHom<Int, Rat>(…)`, with
  `map := Rat::ofInt` and the existing `Rat::ofInt_*` lemmas as its fields.
  `↑` elaborates to the `map` field unfolded, so §5.3's terms are unchanged.
  The §6.1 law table *is* the record's fields (typed, not lemma names), plus
  any extra laws listed beside it (`↑(a⁻¹)`, `↑(a ^ n)`).
- **Generic code takes the morphism as a parameter**, not a bigger class:
  `section<K: OrderedField(≈, <, <=, +, *)>(φ: OrderedRingHom<Rat, K>(…))`
  for interval containment. At `Rat`, `φ` is the identity morphism and at
  `CReal` it is `CReal::ofRat_hom`, the same values the cast graph holds. One
  definition of "the embedding" serves `↑`, `push_cast` and the generic
  lemmas.
- **The more fundamental constraint, for `Int`.** `Int` is initial among
  rings: any `CommRing` already has a map from `Int` (by `0`, `1`, `+`,
  negation), and any two ring morphisms out of `Int` agree up to `≈`. So
  generic code needs no `of_int` field at all: it can define the map, and a
  carrier's own spelling (`Rat::ofInt`) is related to it by the uniqueness
  theorem, which is exactly a *squash* law (§6.1). The open question is only
  whether `ring`/`linarith` can read coefficients through the generic map at
  acceptable cost, or need the carrier's spelling handed to them (then as a
  morphism parameter, not a class field). The same holds for `Nat` among
  semirings. `Rat` is initial among fields of characteristic zero, but its
  map needs inverses and apartness, so `Rat → K` stays a parameter.

## 6. The cast tactics

Independent of the syntax choice (A, B and C all need it), and the part
that closes [push-cast-through-embeddings](../../issues/push-cast-through-embeddings.md).

### 6.1 One law table per edge

Beside each edge, a table of its laws. Under §5.6 the table is the
morphism record's fields plus extras; the first cut can be lemma names in
`mono`'s style
(`lib/std/tactic/mono.hthr`: records of lemma names, skipped when the name
does not resolve), sorted by Lean's three classes because the three are used
differently:

- **move**: `↑(a + b) ≈ ↑a + ↑b`, `↑(a * b)`, `↑(-a)`, `↑(a⁻¹)`, `↑(a ^ n)`,
  `↑0 ≈ 0`, `↑1 ≈ 1` — the existing `Rat::ofInt_add`, `CReal::ofRat_mul`,
  `Dyadic::rat_add`, … under their names.
- **elim**: `↑a ≤ ↑b ↔ a ≤ b`, `↑a < ↑b ↔ a < b`, `↑a ≈ ↑b ↔ a = b`
  (`CReal::ofRat_le`, `Rat::ofInt_inj`, `Int::ofNat_le_iff`, …).
- **squash**: coherence of a long path with the short one
  (`Dyadic::rat_ofInt`), and `↑(numeral) ≈ numeral`.

Laws are along the target's relation (`≈` at `Rat`/`CReal`, `=` at `Int`),
which is what setoid `rewrite` already takes. For a class carrier the table
can name class laws (`CommRingOfInt::of_int_add`), so generic sections get
the cast tactics too. Naming standard for new laws: `<edge function>_<op>`
in the edge function's namespace, as most already are (`Rat::ofInt_add`,
`Dyadic::rat_add`); a composite's laws are not stated (they follow by
composing), so `Dyadic::real_add` and friends become derivable and can be
retired.

### 6.2 `push_cast`, `norm_cast`, `exact_mod_cast`

- **`push_cast`** rewrites bottom-up along the target relation with the
  move and squash laws, images outward to images at the leaves, through
  `rewrite`'s `Respects2` crossing (`docs/tactics/equation-rewrite-design.md` §9). It
  is a Heather-side tactic over the host interface, like `mono`.
- **`norm_cast`** is `push_cast` on both sides, then the elim laws: when
  both sides of a comparison are images of one source along one path, the
  goal is lifted back to the source (a `Rat` comparison of two Int casts
  becomes an Int goal that `omega` decides). This is Lean's `zify` read the
  other way, and it is what lets the strong solvers at the small carriers
  close goals stated at the big ones.
- **`exact_mod_cast(h)`** normalizes `h` and the goal and compares.
- **Consumers.** `mono` runs `push_cast` on both sides before comparing
  (the issue's sketch); `ring`'s spelling-based cast reading
  (`RingExpr::of_nat_add`, …) becomes a `push_cast` preprocessing step, and
  `intervals`' `OEmbed` reads the table. `omega` and `bv_omega` keep their
  own readers: their casts are the solvers' atoms, not rewrites.

### 6.3 Conditional laws

`BitVec(n) → Nat` is injective, but `↑(a + b) = ↑a + ↑b` holds only without
overflow. The table admits a law with premises (`toNat_add_of_lt`), each
discharged by `omega` over the context, and a failed premise is reported by
name, as `bv_omega` does (`docs/tactics/bv-omega-design.md`). Until that lands,
`BitVec → Nat` stays out of `↑` and `bv_omega` owns it.

### 6.4 Doing better than Lean's cast pushing

Added 2026-10-30. Minus's verdict on `push_cast`/`norm_cast` from use: hard
to direct, and troublesome. Where the trouble comes from, and what Heather
does instead:

| Lean's trouble | Its cause | Heather's answer |
|---|---|---|
| The goal comes back in a shape nobody asked for | a simp set rewrites everywhere to *its* normal form, with lemma priorities and other simp lemmas deciding the outcome | the user says the shape (*state, don't steer*, below); the tactic only checks it |
| Hard to aim at one subterm | simp has no location short of `conv` | a located move takes a pattern (`push_cast(at: ↑(n + 1))`), the way `rewrite` does |
| A missing lemma silently does nothing | `@[norm_cast]` tagging, and the elim/move/squash class is guessed from the lemma's shape | an edge is a morphism record (§5.6): its laws are its fields, so coverage is fixed by the type and a missing law is a named refusal, not a silent stop |
| Partial progress, then an opaque "failed to simplify" | the simp loop has no notion of what was owed | a refusal names the subterm that blocked and why: no law for `↑(a / b)` on `Int → Rat`, or a side condition `b <= a` that `omega` could not prove from the context |
| Numerals need special splitting (`(2 : ℝ)` as `((2 : ℕ) : ℝ)`) | numerals and casts are different terms | free: a numeral at `Rat` *is* `↑` of a `Nat` numeral (§1.2) |
| Diamonds of composite casts need squash lemmas | many spellings of one composite | one spelling per path (§5.1); squash laws are only the declared second paths |
| Nat subtraction and division need hand-applied lemmas | conditional laws are not simp lemmas | conditional laws are part of the table, discharged by `omega` against the context and reported by name when they fail (§6.3) |

The two ideas that do most of the work:

**1. Cast-transparent tactics, so cast pushing is rarely a step at all.**
In Lean you push casts *so that* `ring`, `linarith` or `omega` can see the
goal. In Heather the arithmetic tactics read casts themselves. Their reifiers
already build an expression tree; each node also records the carrier it is
computed at, and the casts are edges between carriers. The tactic then
*chooses* where to decide: the lowest carrier every atom lives in (two
`Int` images compared at `Rat` are decided at `Int` by `omega`), or the
target carrier with every image pushed to the leaves (for `ring` and
`linarith` over mixed atoms). It emits the morphism laws as part of its own
certificate. No intermediate goal is shown, so there is no normal form to be
surprised by. `ring` already does a fragment of this by hand (§1.3), and
`mono` gets it by reading both sides through the same tree.

**2. State, don't steer, when the user does want a different goal.**
Instead of a sequence of moves whose result you discover, you write the goal
you want:

```heather
// goal: ↑(n + 1) * x <= ↑m * x   at Rat, with n, m: Nat
cast_to(↑n * x + x <= ↑m * x);    // a goal stated at the shape wanted
cast_to(n + 1 <= m);              // or at the carrier wanted: decided by omega
```

`cast_to(S)` reads both the goal and `S` through the carrier tree, checks
that they agree modulo the edges' laws (and the context, for conditional
ones), and replaces the goal by `S`. When they do not agree, it reports the
first subterm where the two readings differ, the way `ring` names what
clearing leaves. `have h: S := cast_from(h0)` is the same for a hypothesis.
This replaces `norm_cast`, `push_cast`, `exact_mod_cast`, `zify`, `qify`
and `rify` with one directed form, where the direction is whatever the user
wrote. The located `push_cast(at: pattern)` stays for the case where writing
the whole goal out is longer than naming the one subterm.

What it costs: the carrier-annotated reader is shared by `ring`,
`linarith`, `mono`, `omega` and `cast_to`, so it is one piece of work with
five consumers, built on the existing reifiers. `cast_to`'s check is a
normalization of both sides with the move laws, then a syntactic comparison,
so it is as predictable as the morphism tables are complete.

## 7. What changes, in order

1. **Decide** (§8). This note and its issue only.
2. **Law tables + `push_cast`** for `Nat → Int → Rat → CReal`,
   `Int → Dyadic → Rat`; `mono` preprocesses with it; `interval.hthr`'s
   `rat_add` calls go away. Needed under every option.
3. **Under B: `Cast` edges, `↑` and `cast<B>`**, the speller's `↑`, the
   mismatch help. Tests along the four axes of
   `docs/testing-generated-terms.md` (literal and neutral operand, open
   carrier, checking position, a negative control: `↑` with no target, a
   lossy edge, an ambiguous second path).
4. **`norm_cast`/`exact_mod_cast`**, and `ring` reads casts through
   `push_cast`.
5. **Optional tidy**: migrate statements to `↑` where it shortens them;
   rename lossy functions for what they lose; retire composite-law lemmas.
   Never a bulk rewrite in one PR.

## 8. Decisions (Minus, 2026-10-30)

1. **Option B.** C stays available as a per-module opt-in if `↑` proves
   dense (§5.5); D is rejected.
2. **Glyph `↑e`**, with `cast<B>(e)` as the named form.
3. **Edges**: the numeric tower and `Dyadic`/`Finite` now; subtype
   projections next; `BitVec → Nat` only with conditional laws (§6.3).
4. **Diamonds**: shortest path wins, with a squash law for the other path.
5. **Edges are morphism values** (§5.6), replacing the combined
   `…OfInt`/`…OfRat` classes over time.
6. **`↑` produces `OfNat(n)`**, and the tactics normalize `.int()` to it.

7. **The cast tactics are §6.4's**: cast-transparent tactics through a
   shared reader, and `cast_to(S)` for stating the goal wanted (Minus:
   stating the goal is what a model writing mathematics does most easily).

## 9. Slice 1: the edges, and `mono` reading them (2026-10-30)

What landed, against §7's step 2:

- **`OrderedRingHom<A, B>`** (`lib/std/algebra/morphism.hthr`), with the
  map and both sides' relations and operations as indices and the ten laws
  as fields, and a theorem per field (`OrderedRingHom::add_law`, …) taking
  the morphism explicitly. A call names the carriers
  (`OrderedRingHom::add_law<Dyadic, Rat>(Dyadic::rat_hom(), a, c)`): the
  record is structural, so `B` occurs in a morphism's type only through its
  indices' types, and nothing infers it from the morphism.
- **Three edges**: `Dyadic::rat_hom`, `CReal::ofRat_hom`, `Rat::ofInt_hom`,
  each beside its target type and built from the existing image lemmas.
  Every index is a named global: `Int`'s `≈` is the new `Int::Same` (`=`),
  because a λ there is β-reduced out of the field types and then cannot be
  inferred back.
- **`lib/std/tactic/cast.hthr`**: `cast_move(h, depth)` reads an image one
  layer in (`(a + c).rat()` to `a.rat() + c.rat()`, and an image of an image
  through `respects_law` on the outer edge), returning the moved term and its
  `≈` proof without touching the goal. The law is applied to fresh holes, one
  per index, with the target carrier's hole set to the image's type first
  (the structural record again).
- **`mono` reads casts** where a goal's sides do not split by a law: an
  order between two images of one edge becomes the source order
  (`le_law`/`lt_law`), else a side that an edge moves is moved and the goal
  continues on the moved side (`Rat::le_of_same_of_le` and its three
  siblings per carrier, `MonoCarrier.pushes`). Probes in
  `lib/_tests/std/tactic/cast_tests.hthr`.
- **Customers**: `interval.hthr`'s negation, sum, positive-product and
  corner bounds, and `creal_interval.hthr`'s, are `by mono_with([…])` over
  the bounds' facts; `Dyadic::real_neg`/`real_add`/`real_mul` (the
  two-edge composites) are retired, as §6.1 predicted.

What it does not do yet, each for a reason:

- **Not a normal form.** `mono` moves an image only where its own split
  stops, layer by layer; a hypothesis stated at the fully pushed form is not
  matched against an unpushed goal. (Slice 2, §10, adds that.)
- **No `0`, `1` or subtraction moves** in `mono` yet (the fields exist), and
  `Nat → Int` is not an edge yet: it needs an `OrderedSemiringHom` (`Nat`
  has no negation), with its laws stated at `Int::Same`.
- **A client imports `morphism`.** The tactic looks the field theorems up by
  name where the `by` is, so a module using `mono` across casts imports
  `morphism` (and the edges' modules, which it already does for the types).
- **Host gaps found on the way.** The tactic side cannot project a record
  field (no projection globals; a record value views as `HOther`), so the
  laws are read through the field theorems. `apply` of a generic class lemma
  at a concrete carrier fails to infer the relation's carrier, so the push
  lemmas are per carrier. Two open types compared by the host are now the
  same when they are the same syntax (`same_ty`'s `(None, None)` case, which
  answered `false`): a hole whose type mentions earlier holes,
  `map: ?A → ?B`, needs it.

## 10. Slice 2: the normal form, `cast_from` and `cast_to` (2026-10-30)

- **The normal form** (`cast_push`, `lib/std/tactic/cast.hthr`): a side
  read with every image pushed to the leaves. An operation of the carrier
  has its operands read and is rebuilt by its `respects` lemma; an image an
  edge moves is moved (`cast_move`) and read again; anything else is a leaf.
  The proof `h ≈ normal` is built as it goes, `None` where nothing moved. The
  carriers it is read at are a table of names (`cast_carriers`: `Rat` and
  `CReal`, their relations, `≈` laws and the `+`, `*`, `-` congruences).
- **`cast_from(h)`** proves the goal from `h` when the two are one relation
  whose sides agree in normal form, carrying `h` along the four `≈` proofs
  (`le_respects`/`lt_respects`, or `trans` for `≈`). It accepts `h` pushed
  in, pulled out, or stated at a carrier an edge maps into the goal's:
  `h: a <= b` at `Dyadic` proves `CReal::ofRat(a.rat()) <= CReal::ofRat(b.rat())`
  through two edges, and `h: m + 1 <= n` at `Int` proves
  `Rat::ofInt(m) + 1 <= Rat::ofInt(n)` (a `Rat` numeral is `Rat::ofInt`'s image
  of an `Int` one, §1.2). Lifting is lazy and uses only the goal relation's
  law (`le_law`, `lt_law`, `respects_law`), straight into the goal's carrier
  first and through another carrier second: an eager lift of every fact
  through every edge and law ran out of tactic fuel.
- **`cast_to(S, prove)`** is §6.4's "state, don't steer": `S` proved by
  `prove`, then carried by `cast_from`. `S` is any statement the goal agrees
  with through casts, including one at the source carrier
  (`cast_to(a <= b, assumption())`).
- **`mono` consumes it**: where its split and the cast moves stop, a given
  term or local whose statement agrees with the goal through casts closes
  it (`cast_from` without lifting; orders between images are already
  `le_law`'s). So `h: a.rat() + b.rat() * c.rat() <= x` closes
  `(a + b * c).rat() <= x`, which slice 1 could not.
- **A disagreement is not diagnosed yet**: `cast_from` reports that the
  two differ, not the first subterm where they do (§6.4 asks for that).

## 11. Slice 3: `ring` and `linarith` read casts (2026-10-30)

- **`ring`** (`crates/elab/src/ring.rs`, `Reifier::edge_image`): an edge's
  image of `+`, `*` or negation is an atom read with a *definition* fact,
  the edge's field (`(Dyadic::rat_hom()).map_add(a, c)`), whose right side,
  the images of the operands, is read the same way. An image of an image
  carries the inner law through the outer edge's `map_respects`, up to three
  edges deep. It is the mechanism `ring` already had for `Nat` casts inside
  `Rat::ofInt(OfNat(…))` (`RingExpr::of_nat_add`, §1.3), now fed by the
  edges, so the certificate eliminates the atom exactly as it did those.
  The law is read off the edge value's own field, so a client needs no
  `import morphism`; the edge table (`EDGES`) names the maps, the values and
  the source operations.
- **`linarith`** reads a defined atom as its definition
  (`FieldReading::read`), so its linear forms see through casts, and the
  combination's `ring` check cites the same facts. This also applies to the
  `Nat`-cast definitions that `ring` already read.
- **`omega`** is unchanged, by design: it decides at `Int`/`Nat`, where its
  casts (`.int()`, `OfNat`) are its own atoms (§6.2). A fact `omega` proves
  at `Int` reaches a `Rat` goal through the edge
  (`linarith(Rat::ofInt_le(m + 1, n, k))`, with `Rat::ofInt(m + 1)` read as
  `Rat::ofInt(m) + 1`), or through `cast_from`.
- **The one normal form is not literally shared yet**: the Rust reifier and
  `cast.hthr`'s `cast_push` read the same edges by the same laws, in two
  implementations. Making `cast_push` the reader `ring` calls would need
  `ring` to run as a `Tac`, which it does not.

Next ([[cast-carrier-reader]]): the located diagnostic for `cast_from`,
`0`/`1`/subtraction, `Nat → Int` as an `OrderedSemiringHom` edge, and the
library's remaining hand-named image laws (`arith.hthr`, `round.hthr`,
`series.hthr`, `error.hthr`); `↑` and `cast<B>` after (§7 step 3). Done in
slice 4, §12.

## 12. Slice 4: `0`, `1`, subtraction, `Nat → Int`, and the diagnostic (2026-10-30)

- **Subtraction** is every carrier's `x + -y`: `ring` reads an image of a
  subtraction with the add law at `-y` (the caller converts the image to the
  law's left side), and `cast_push` moves it the same way. `0` and `1` move
  by `zero_law`/`one_law`. A `mono` goal written with `-` on one side and
  pushed to `+ -` on the other is still not closed (`mono` matches heads
  before it pushes); state it with `cast_from` or `cast_to`.
- **`Nat → Int` is an edge** of its own family: `OrderedSemiringHom<A, B>`
  (`lib/std/algebra/morphism.hthr`) has no `neg`, and its section's laws
  are `OrderedSemiringHom::…_law`. `Int::ofNat_hom()` (`int.hthr`) is its
  value; its laws hold by computation except `map_add`
  (`Int::ofNat_add`). `Nat::Same` and `Int::Same` are named globals (a λ
  index is β-reduced and cannot be inferred back).
  - The cast tactics' edge table (`cast_edge_table`) records each edge's
    family and its count of leading indices, and a law is the family's by
    name (`cast_law_of`). An edge is tried for a lift only when its map's
    codomain is the target carrier (`cast_edge_into`); without that check a
    candidate the host accepted could still be ill-typed in the kernel.
  - `Int` is a cast carrier (`Int::Same` is `=`, with its `respects`
    lemmas), so `cast_from` carries a `Nat` fact to an `Int` goal, or on to
    `Rat` two edges deep.
  - `ring` at `Int` reads `OfNat(m + n)`, `(m * n).int()` and `OfNat(Succ(m))`
    with the edge's law as a definition fact, as `edge_image` does the
    others (`Reifier::nat_image`). The image stays an atom: a first
    version that replaced it by the sum of the parts' images broke
    `rat.hthr`'s denominator proofs, where `Rat::add(x, y).den.int()` and
    `(x.den * y.den).int()` are one atom only because atoms are identified
    up to conversion. The parts are spelled as the image was (`OfNat(m)`
    beside `OfNat(m + n)`), so they are the atoms the goal names.
- **The diagnostic**: `cast_from` (and `cast_to`) on a failure push the fact
  and the goal to cast-normal form and name the first subterm where they
  differ (`cast_differ_in`, outermost first, below every head the two
  share): "at `rat(neg(lo))`, the fact's left side in cast-normal form, has
  this; at `neg(rat(lo))`, the goal's, has this instead". Its first real
  customer was a module that had not imported `morphism`, where the push
  could not find the laws and stopped at the first image.
- **The float library**: `arith.hthr`'s `add_correct`/`mul_correct`/
  `fma_correct`/`fma_zero`, `round.hthr`'s `val_neg`, and `series.hthr`'s
  `widen_has` read their images by `ring`, `cast_from` and `linarith`. What
  stays hand-named reads through a wrapper `ring` keeps as an atom
  (`Finite::val`, `Format::grid`, `CReal::at`, which are images under
  another name), a step that holds by computing a constructor
  (`Dyadic(NegSucc(k), e)`'s negation), or a `Dyadic` order goal, which no
  cast carrier reads yet.

Left: `↑`/`cast<B>` (§7 step 3); reading `Finite::val`-like wrappers as the
images they unfold to; `Dyadic` as a carrier; `mono` pushing before it
matches heads; the tactics needing `import morphism` where they run (a
missing import degrades to "differ" rather than saying so). All but the
first done in slice 5, §13.

## 13. Slice 5: lowering, wrappers, subtraction in `mono` (2026-10-30)

- **A missing `import morphism`** is named: `cast_from`/`cast_to` look the
  family laws up first and, absent, fail with "the edges' laws are not in
  scope here; `import morphism;` in this module" (the laws are found by
  name where the tactic runs, so an import in `cast.hthr` would not help).
- **Lowering the goal.** `cast_from` lifted a fact *up* an edge into the
  goal's carrier; it now also restates an order goal at `C` as the order of
  the two sides' images along an edge out of `C`, proves that from the
  fact, and reflects it back by `le_of_map_law`/`lt_of_map_law`
  (`cast_lower`). A `Dyadic` goal `0 < -hi` takes the `Rat` fact
  `-Dyadic::rat(0) < -hi.rat()`, and `cast_to(a.rat() + c.rat() <= …,
  mono())` proves a `Dyadic` order with `mono` working at `Rat`. `Dyadic`
  is a cast carrier (with a new `Dyadic::le_respects`). `≈` is not lowered:
  no family has an injectivity law, and `Dyadic::Same` is the images' `≈`
  by definition, which `cast_from` reads directly.
- **Wrappers.** `ring` reads a definition whose first few δ-reducts reach an
  edge's map applied (`Finite::val(x)` is `x.dyadic().rat()`,
  `Format::grid(F, n)` is `Dyadic(n, …).rat()`) as that image
  (`Reifier::wrapped_image`, at most four steps). The reduct is read back by
  its spelling and re-elaborated: a δ-step's term carries the definition's
  own substitution, which `named_args` does not see through. `CReal::at`
  unfolds to `x.seq(n).rat()`, whose field read does not spell
  (issues/ring-field-read-atom-spelling.md), so its laws are still not read.
- **Subtraction in `mono`.** Where the two sides share no operation and one
  is a subtraction, `mono` restates it as `x + -y`, which it is by
  definition at every carrier, before reading casts (`mono_unshared`): the
  push of `(a - c).rat()` is a sum, and now meets `x - y`.
- **Float library**: `arith.hthr`'s `add`/`mul` correctness state the exact
  value as written (`a.val() + b.val()`) again, and `add_zero`/`fma_zero`
  read `zero` through `ring(zero)`; `error.hthr`'s `grid_scale` and one
  `creal_interval.hthr` sign step use `ring`/`cast_from`.

Left: `↑`/`cast<B>` (§7 step 3, the surface); field reads in ring atoms'
spellings (`CReal::at`); `ofInt` across two edges (`Dyadic::ofInt(n).rat()`
against `Rat::ofInt(n)`, a composite-edge law); `Dyadic(NegSucc(k), e)`'s
negation, which holds by computing a constructor.

## 14. Slice 6: `↑` and `cast<B>` (2026-10-31)

§7 step 3, the surface.

- **Edges are `Cast` instances.** `class Cast<A, B>(map: A → B) { }` in
  `morphism.hthr`; each lossless edge is declared beside its target type's
  morphism, `instance Cast<Nat, Int>(OfNat) { }`, `Cast<Int, Rat>`,
  `Cast<Rat, CReal>`, `Cast<Int, Dyadic>`, `Cast<Dyadic, Rat>`. The instance
  table keys a `Cast` instance by its source carrier and its map, so one
  source has as many targets as it has edges. The graph is read where the
  cast is written: an edge whose module is not imported is not there.
  A constructor map (`OfNat`) takes its target from its inductive; any
  other map's target is its inferred type's codomain carrier.
- **`↑e`** lexes as `TokKind::UpArrow` and parses as a prefix operator at
  the precedence of `-`/`¬`, an `OpSymbol` application, so module images and
  the parser's AST are unchanged. `op_rewrite` turns it, at a checking
  position expecting `B`, into the maps of the shortest edge path from the
  operand's carrier to `B` applied innermost first
  (`dispatch/cast.rs`): `↑n : Rat` is `Rat::ofInt(OfNat(n))` by `refl`.
  An operand already of the target type, by conversion, is returned as it
  stands, so `fn g<A>(x: A) → A { ↑x }` and `↑x : Rat` at `x: Rat` are the
  identity (the §5.2 lint on a concrete identity cast is not built).
- **A leaf without a carrier.** `operator_carrier_leaf` skips a cast as an
  anchor and does not descend into it, as it does a numeral, so
  `↑m * x` and `x + ↑n - 1` take the spine's carrier from `x` and the cast
  checks there.
- **`cast<B>(e)`** is the same rewrite with the target named (lowered by
  `elab_ty`), at checking and inference positions alike:
  `let y = cast<Rat>(n);` is fine. It is recognized syntactically, a
  type-applied `cast` that no local or global shadows, and is never a term.
- **Refusals**, each pinned in `lib/_tests/std/algebra/morphism_tests.hthr`:
  - no target: "a cast needs a target here: write `cast<B>(e)`, or give the
    position a type";
  - no path: "no cast from `Rat` to `Int`: … (the edges out of `Rat` here:
    …); a lossy conversion is a named function, never `↑`";
  - two shortest paths: "`↑` from `P` to `S` has 2 paths of the same length
    (…)", naming both. It does not say "ambiguous": a refusal whose headline
    says "is ambiguous" reads as a name-resolution slip to
    `--expectations`;
  - no `morphism` import: named, as the tactics' laws are.
- **The mismatch help** (§5.4): a checking mismatch between two carriers
  joined by an edge path appends "`Nat` embeds in `Rat` (Nat → Int → Rat):
  write `↑` before it". The lossy-function variant is not built.
- **Editor**: `↑` is in the Tree-sitter grammar's four prefix productions,
  `syntax-inventory.json` and both highlight queries; the formatter writes it
  tight (`↑n - 1`). A `match match …` that `mono.hthr` had grown, which the
  editor grammar cannot parse, is a `let` now.

Left: the speller still prints the maps, not `↑e` (§5.3). Printing `↑`
needs every reader of spelled source to read it back, and `ring` and the
tactics re-elaborate spellings at positions that may have no expected type,
where `↑` would be refused; it waits for a spelling that carries the target
where none is implied (`cast<B>`), and for the migration of §7 step 5.

## 15. A morphism in scope is an edge (2026-10-31)

Issue `cast-reading-through-local-morphism`, the step §5.6's generic code
needs: inside
`section<K: OrderedField(≈, <, <=, +, *)>({map: Rat → K}, hom: OrderedRingHom<Rat, K>(map, …))`
the morphism is a local, and the registered edges (`cast_edge_table`) name
only globals, so `mono` read nothing through `hom`.

- **Local edges.** `cast_local_edges` (`lib/std/tactic/cast.hthr`) reads
  every local of the goal whose type is an `OrderedRingHom<A, B>(…)` or
  `OrderedSemiringHom<A, B>(…)` as an edge. A morphism record is structural,
  so its type does not view as `HGlobal` and unifying it with the family's
  at holes solves nothing: its carriers occur only in its indices' types,
  and its indices only under the fields' binders. So the family's
  `respects_law` is applied to holes for its leading parameters, `A` and
  `B` set first to the carriers of a local map in scope (a local of type
  `A → B`, the section's `map: Rat → K`), and checked at the local: the
  application check solves the index holes, which are then the local's map
  and the source's `+`, `*` and negation (holes 2, 6, 7, 8). Only a local
  whose type the view does not present is tried, and only where a local map
  exists, so a concrete goal pays a view per local. A morphism over a
  global map with no local map of its carriers in scope is not found. An
  index may be a global or a local (`CastKey`), so a section's `map` and a
  class's `+` are matched by their local, and an image is an `HLocal` call
  as well as an `HGlobal` one. The source's subtraction, which the type
  does not carry, is the carrier's `sub` found by its `add` (`cast_subs`).
  The morphism itself is an `Expr` (`Candidate.edge`, `EdgeRef.hom`): the
  law is applied to the local as to a global. `cast_move` and `cast_from`
  read the local edges first, then the registered ones (`cast_all_edges`);
  `cast_from` reads them once per call and threads them through
  `cast_push`, since a failing `cast_from` search otherwise spent its
  request budget re-reading the context; `cast_hom`, the premise tactic for
  an order law, tries the morphism locals first.
- **The unifier learns a class's field read.** The section's indices
  `K.inv`, `K.unit` are field reads off the dictionary
  (`fst@(snd@(…(d)))`), and `?neg_b(map(x))` against `K.inv(map(x))`
  learned nothing: the value-spine rule aligns only against a rigid local or
  global head. A projection chain off a rigid receiver is now a rigid head
  too (`unification.rs`, `rigid_head`), learn-only as before.
- **The composite needs nothing new.** `map(Dyadic::add(a, c).rat())` is an
  image of an image: `cast_move` moves the inner one by `Dyadic::rat_hom`'s
  `add_law` and carries the move through `hom`'s `respects_law`, and the
  restated side `map(a.rat() + c.rat())` is then moved by `hom`'s own
  `add_law`.
- **`mono` at a class carrier reads casts.** A class carrier had no push
  lemmas, so `mono_cast_or_leaf` never tried a cast there. It now has
  `StrictOrder::le_of_same_l`/`_r` and `lt_of_same_l`/`_r`
  (`ordered_field.hthr`, the shape of `Rat::le_of_same_of_le`); since the
  order is a local and the lemma's leading parameters are the class's, the
  push is `apply`'d (`mono_push_applied`): the moved point is a hole the
  `≈` premise solves (`exact` of the move's proof) and the order premise is
  the restated goal. An order between two images of one local map
  (`map(p) <= map(q)`) is the morphism's `le_law`, as for a global map.
- **What it does not do.** `ring` and `linarith` read no class carrier at
  all (their carriers are `CommRingOfInt` instances), so a morphism local
  gives them nothing yet; `cast_from` reads local edges only at a concrete
  carrier (its carriers are `cast_carriers`, by global names). Both are
  issue `cast-reading-at-class-carrier`.

Pinned in `lib/_tests/std/tactic/cast_tests.hthr` (the `local_hom_…`
section).

## 16. `ring` and `linarith` at a class carrier (2026-10-31)

Issue `cast-reading-at-class-carrier` answers §5.6's open question for
`Int`: the tactics read coefficients through the derived map, and no
carrier spelling or morphism parameter is handed to them.

- **The derived map.** `semiring.hthr` defines, in a
  `section<A: Ring(≈, +, *)>`, `Ring::nat_cast` (by `A.unit`,
  `A.multiplicative.unit` and `+`, with `1` its own case so that
  `nat_cast(1)` is the unit and not `0 + 1`) and `Ring::int_cast`
  (`NegSucc(n)` ↦ `A.inv(nat_cast(n + 1))`), with their laws:
  `nat_cast_add`/`_mul`, `int_cast_add`/`_mul` (through
  `int_cast_sub_nat_nat`, following `Int::add`'s own cases), all up to `≈`.
- **The dictionary is built, not assumed.** `CommRing::with_ints()` and
  `OrderedField::with_ints()` build the `CommRingOfInt` record from the
  class in scope, with `of_int := Ring::int_cast` (2026-10-31: the
  `OrderedFieldOfInt` record `OrderedField::with_ints` built before is
  gone; linarith's lemmas take `OrderedField(…) + CommRingOfInt(…)`, one
  dictionary assembled from the section's field and this,
  issues/constraints-sharing-indices.md). The combined classes stay what the tactics' soundness
  theorems are stated over (`RingExpr::sound_rel`, linarith's
  certificate lemmas); at a class carrier they are now a derived value, so
  §5.6's retirement of them as *parameters* holds.
- **How the tactics find it.** `rel_carrier` (crates/elab/src/ring.rs)
  falls back from the concrete table to `class_carrier` when the carrier is
  a type local: it elaborates `with_ints<K>()` and reads `≈`, `+`, `*` off
  the call's implicit arguments (the record's type is structural, so they
  are not on its type), and zero, one and negation as `K.unit`,
  `K.multiplicative.unit`, `K.inv`. An operation is an `Op`: a global name
  (the concrete carriers, as before) or a term compared by equality (the
  section's locals, which have no spelling). linarith's `ClassField` does
  the same for `OrderedField::with_ints`, adding `<` and `<=`.
  The comparison reads through a parent class's dictionary (2026-11-01,
  issues/ring-atom-mentions-class-constant.md): a predicate defined in a
  parent's section (`AbsLe`, from `OrderedAddGroup`) reads `inv` off the
  parent dictionary, which at `K` is a record built from `K`'s fields, so
  the operation arrives as `fst(snd(…(pair(…))))`. `same_dictionary_read`
  takes that chain's component by syntax alone (`spelling::project_value`,
  no δ step) and compares it with the field read `K.inv` is, up to the
  projections' annotations. Atoms that mention `K`'s constants
  (`half(K.multiplicative.unit)`, a range product's `#op*@…`) have no
  parsing spelling and are named by aliases (`atom_alias`).
- **Certificates name it.** The certificate source cannot spell the
  section's operations, so each tactic binds the built dictionary for the
  certificate's elaboration: an alias (`__ring_ints`, `__lin_ints`) the
  instance search's first step finds, and a `DictBinder` so the scoped
  index pinning sees it (`class_dictionary_scope`). linarith spells its
  constants through `Spell`: `0` and `1` as `K.unit` and
  `K.multiplicative.unit`, another integer as `Ring::int_cast<K>(…)`.
- **A morphism in scope is an edge of both.** §15's local edges reach
  `ring`'s reifier too: `find_local_edges` collects the locals that are
  `OrderedRingHom<_, K>` values, and an image `map(op(…))` is pushed by the
  first of `add_law`, `mul_law`, `add_law` at a negated argument (for
  `Rat::sub`), `neg_law`, `zero_law`, `one_law` whose left side converts,
  and nested images move through `respects_law`. So `map(p + q) ≈ map(q) +
  map(p)` is `ring`, and `map(p) + map(q) <= x ⊢ map(p + q) <= x` is
  `linarith`, as are composites through `Dyadic::rat_hom`.
- **Cost shape.** A coefficient is a numeral inside `of_int(…)`, and the
  soundness theorem relates it to the goal through the dictionary's laws,
  so `nat_cast` is unfolded only where the goal itself spells a numeral at
  `K`; there it is unary, linear in the numeral. Goals at a class carrier
  spell `K.unit` and `K.multiplicative.unit`, which are read directly. Not
  measured: the round adds no inference route on a hot path.
- **What it does not do.** `cast_from` / `cast_to` still find their carrier
  in `cast_carriers()` by global names; issue `cast-from-at-class-carrier`.
  The concrete carriers keep their `CommRingOfInt` instances and their own
  integer spellings (`Rat::ofInt`); relating those to `Ring::int_cast` (the
  squash law of §5.6) is not needed by any tactic yet.

Pinned in `lib/_tests/std/tactic/ring_tests.hthr` and `linarith_tests.hthr`
(the `class_…` sections) and `cast_tests.hthr` (`local_ring_…`,
`local_linarith_…`).

## 17. Words at two widths (2026-11-18)

Zero extension between the machine widths is lossless, so it is an edge:
`↑b` at a `u64` is a byte read as a word, Rust's `u64::from(b)`. Each pair
(`8 → 16`, `8 → 32`, `8 → 64`, `16 → 32`, `16 → 64`, `32 → 64`) is its own
named map in `bitvec.hthr` (`BitVec::widen_8_64(x) = x.zero_extend(56)`)
and its own `Cast` instance, since an instance's index must be a global
(§15): a direct edge per pair is the shortest path, so no composite is ever
built.

`BitVec(8)` and `BitVec(64)` are one carrier to the carrier graph, which
keys a type by its head. A cast between two indices of one carrier is
therefore resolved apart from the path search: the edge whose map has
exactly the operand's type as its domain and the position's as its
codomain (`Casts::indexed_edge`, `crates/elab/src/dispatch/cast.rs`). None
is a refusal naming both types; narrowing stays the named `truncate`.

The tools read the edges as the zero extensions they are: a `runtime fn`
lowers `↑b` as `Zext` (`PWiden` in `rt_reflect.hthr`), `bv_omega` gives
the widened word its operand's value (`zero_extend_value`), and `bv_decide`
unfolds the map. `examples/utf8/utf8_check.hthr` reads its bytes as `u8`
and widens them with `↑` where a word is wanted. Pinned in
`lib/_tests/std/bitvec/bitvec_widen_tests.hthr`.

## 18. In K1 (2026-12-24)

`crates/elab-v2-arena/src/cast.rs`. A function to a larger type says so at its own declaration, and that is all there is to an edge:

```heather
fn ofInt as ↑(n: Int) → Rat { … }
```

| From | To | The step |
|---|---|---|
| ℕ | every type with numerals of any size | what numerals use there: `OfNat`, `Rat::of_nat`, `Mod::of_nat`, `K.of_nat` |
| ℤ | ℚ, `Dyadic`, every `Ring` | `ofInt`, `dofInt`, `Ring::of_int` |
| ℚ | ℝ | `ofRat` |
| `Dyadic` | ℚ | `drat` |
| `BitVec(n)` | `BitVec(m)` | `BitVec::widen`, which needs `n <= m` by `omega` |

- The type comes from the place. `(↑n: ℚ)` says it where no place does. There is no `cast<B>(e)`.
- The term is the call of those functions, with nothing around it. `(↑n: ℤ) = OfNat(n)` is `Refl()`.
- The shortest way is taken, and two are an error that names both. A function to every type of a class counts only where no other way goes, so `(↑i: ℚ)` is `ofInt(i)` and not `Ring::of_int(i)`.
- A type whose numerals end gets no `↑n` from ℕ, since different numbers would become the same. `Operator::Literal` has the limit. `Mod(n)` also makes numbers the same, and is allowed (Minus, question 411): that is what one wants there.
- Refused, each with its reason: the way down, `↑3`, `↑↑n`, and `↑x` where `x` has the type already.
- Goals print `↑x`, and a type where one is needed to read it back: `(↑a ^ k: Mod(n)) == ↑(a ^ k)`.
- A missing `↑` is found: "expected `Int`, found `Nat`. `↑n` is the same number in `Int`".

Not built: `ring`, `linarith` and `omega` see through `ofNat` and the like as they did before, and no further ([[cast-carrier-reader]]). `↑A` for a matrix whose size is
equal by `omega` is question 235.
