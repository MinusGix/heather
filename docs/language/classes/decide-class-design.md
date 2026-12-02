# `Decide`: the class of `P ∨ ¬P`, and the carrier widening it needed

Specification slice for `issues/decide-class.md`, landed 2026-08-17. What the
issue asked for and what the language turned out to allow differ, in two places
that are worth reading before the class itself — so §2 and §3 come first, and
§1 is short.

Companion records: `docs/language/classes/traits-layer1-design.md` (the canonical name, §4.1 and
§7.1), `docs/language/classes/traits-layer2-design.md` (resolution and the decrease discipline),
`docs/library/nat-order-design.md` (the propositional `Le` this decides).

## 1. The class

```heather
class Decide<P> { dec: Or<P, Not(P)> }
```

One field. `Decide<P>` already *is* the Bool with its evidence attached, and
there is no sort boundary to cross: Heather keeps proof relevance, so a `match`
on `dec` eliminates straight into `Type` and no `Decidable`-indexed-by-`Prop`
split is forced. That is the whole of why this is a one-field class here and a
two-object design in Lean; `issues/decide-class.md` argues it and is not
restated.

The content of the class is **"this disjunction reduces"**. A classical
`lem : (P: Type) -> P ∨ ¬P` makes every consumer typecheck and then compute
nothing, because `lem(…)` is a neutral constant with no reduction rule.

## 2. The carrier widening: an instance may be keyed at a **type former**

This is what the round actually cost, and it was not the thing the issue
expected to pay for.

### 2.1 What refused, and where

An instance's canonical name is `{Head}::{Class}`, where `Head` is the head
name of the carrier (`traits-layer1-design.md` §4.1). Two guards enforced it,
and both refused every proposition that is not a declared type:

- `head_name` (`crates/elab/src/traits.rs`) answered only for `TyKind::Nat` and
  `TyKind::Named`. A proposition stated by recursion into `Type` arrives as
  `TyKind::OfExpr(App{..})` — `Le(n, m)`, `Not(P)` — and fell through to
  `None`.
- `names_a_type` (`crates/elab/src/lib.rs`) required the head to be a declared
  inductive or a kernel type. `Le` and `Not` are `fn`s, so even with a head in
  hand, `Le::Decide` "attached to nothing".

The measured consequence: of the five carriers `issues/decide-class.md`'s
acceptance names, `∧` and `∨` worked already and `¬`, `Le` and `=` all refused,
with one diagnostic between them.

### 2.2 What the guards were actually protecting

**Not resolution.** This is the finding that made the round small. The resolver
(`crates/elab/src/resolve.rs`) selects a candidate by filtering the registry on
the **class key alone** and then elaborating each candidate in checking position
against the goal:

```rust
let mut cands: Vec<(String, bool, String)> = self
    .instances.iter()
    .filter(|((c, _, _), _)| *c == ckey)
```

The carrier head never enters the search. It is a *declaration-time* device: it
mints the canonical name and it detects duplicates. So the (class,
carrier-syntax) key that §7.1 and §8 defer to layer 2 — which is what a reader
of those sections would reach for here — is not what was blocking `Decide`, and
implementing it would have bought nothing this class needed.

§7.1's stated evidence for head-keying is that the name has to be *spellable*
"in a layer without resolution". Layer 2 has a resolver, so that premise has
partly expired; what survives is that the name still has to be an identifier,
which head-keying still delivers.

### 2.3 The widening

`head_name` gains the applied-type-former case, yielding the former's own name.
(Amended 2026-08-17: it walks the application *spine* rather than unwrapping
one node, so a former written with **type** arguments — `Tag<A>(n)`, whose
expression is an `App` around a `TyApp` — reaches the same `Var`. The first
version read the value spelling only, and
`issues/type-former-carrier-with-type-arguments.md` is where that was found:
the type arguments are no more part of the head than the value arguments are.)
`names_a_type` gains a companion, `names_a_type_former` — a global whose type,
after every argument is peeled, is a universe — and the two are used through one
predicate, `names_a_carrier`.

**Type formers and not merely any global**, because the name has to keep meaning
what it says: `Le::Decide` reads as "the `Decide` at `Le`", and that is a
sentence only when `Le` is something a proposition can be *of*. A global
returning `Nat` still refuses.

The owner rule is widened at the **member-declaration** check, not only on the
instance path, so that a type former owns a namespace uniformly. An instance's
canonical name has never been a special kind of declaration, and making it one
to avoid touching that check would have been the first time it was.

Two consequences worth stating plainly:

- **Duplicate detection coarsens.** Every `Decide<Le(…)>` collides at key `Le`
  regardless of arguments. That is the same narrowing already accepted for
  `Monoid<Pair<A, B>>` and it is a declaration error naming both, never a
  silent overwrite. (Across *modules* it no longer collides: the key's carrier
  component is the head's resolved declaration as of 2026-08-17,
  `docs/elaborator/instance-resolved-key-design.md`, which is what let `std/int` and
  `std/bool` register the `Decide` rows this section's widening had made
  spellable but not registrable.)
- **Paterson's condition had to learn the new syntax.** `ty_size` and
  `ty_var_count` fell through to `1`/`0` for `TyKind::OfExpr`, which was
  harmless only while such a carrier could not be declared — a head of size 1
  admits no strictly smaller subgoal, so *every* instance at one would have
  refused whatever it required. Both now walk the application spine, and
  `instance<P: Decide> Decide<Not(P)>` is admitted because `P` is strictly
  smaller than `Not(P)`.

`True` was also missing from `names_a_type` — a kernel type claimed as a surface
name with no declaration behind it, exactly like `Nat`, and simply not listed.

## 3. What `Decide` still cannot reach

Two boundaries, and they are different from each other. Neither is a defect in
the class.

### 3.1 An equation has no head — the genuine layer-2 case

`Decide<n = m>` refuses, and `head_name` **deliberately** does not answer for
`TyKind::Eq`. One reserved key would collide `n = m` at `Nat` with equality at
every other type, so keying it needs the endpoints' type in the key — which is
the (class, carrier-syntax) key of §7.1, wanted here for real. (That key landed
on 2026-08-17 in its cheap form — a tuple of resolved declaration references,
`docs/elaborator/instance-resolved-key-design.md` — so what is left here is the *name* for
a headless carrier, not the key. The issue's log carries the revised cost.)

`std/nat`'s `eq_dec` is therefore an ordinary `fn`, called by name.
`issues/decidable-equation-carrier.md` owns the key.

### 3.2 An instance cannot be generic over a **value** — closed 2026-08-17

**Superseded the same day**, by `docs/language/classes/value-generic-instances-design.md`. The
section is kept because §4's measurement was taken under it and because it is
the reason `Decide` shipped absent at the relations for one round. What it
describes below is now spelled `instance(n, m: Nat) Decide<Le(n, m)>`, which
`std/nat` declares and `list_algos` resolves to; the closing sentences of this
section and of §5 record the boundary as it stood.

This was the sharper of the two, and it is what stood between `Decide` and the
example the issue was filed for. `insert(x, Cons(h, t))` needs to decide
`Le(x, h)` at **open** `x` and `h`, so it needs

```heather
instance Decide<Le(n, m)>          // generic in n, m : Nat
```

and there is no spelling for it. An instance may be generic over *types*
(`instance<A> Monoid<List<A>>`) or carry fixed value *indices*
(`CommMonoid<Nat>(add)`), but nothing binds an ordinary value parameter:
`requires` accepts only class references, and `docs/language/surface-value-parameters.md`
§1 records why a value list there would be ambiguous.

So `Decide<Le(2, 5)>` — closed — registers fine and is useless, because
elaboration-time search already answered that case. The open case, which is the
only one `insert` has, is unreachable. `issues/value-generic-instances.md` owns
it.

**The class is therefore complete over the connectives and absent at the
relations**, and the relations keep deciding the way they already did: by
calling `le_dec`, or through `Cmp`'s `le_dec` field.

That held for one round. `issues/value-generic-instances.md` landed 2026-08-17
and the gap it names is closed: `std/nat` declares
`instance(n, m: Nat) Decide<Le(n, m)>`, `list_algos` reaches it by resolution
at open arguments, and the class is complete over `Le` as well as over the
connectives. `Cmp`'s `le_dec` field is untouched — it is a field and not an
instance — and equations are still out (§3.1).

## 4. The measurement: `list_algos` restated

`issues/decide-class.md`'s acceptance asks for `insert`/`isort` with no `Bool`
and no `= True`, and for the before/after to be recorded as what the round
bought. It is one-sided.

**Gone — thirteen declarations.** `andb`, `le_head`, `sortedb`, `ins_pick`; the
four congruences `cong_sortedb`, `cong_le_head`, `cong_andb_l`,
`cong_ins_pick`; the three `andb_true`/`andb_true_l`/`andb_true_r`; and
`leb_false_flip`.

**Arrived — two, plus one line elsewhere.** `LeHead` and `Sorted`, both
recursions into `Type`, and `le_of_not_le` in `std/nat`.

Three substitutions carry the whole difference:

| before | after |
|---|---|
| `andb_true_l` / `andb_true_r` | `hs.left` / `hs.right` — `And` is a record, so elimination is field access |
| `leb_false_flip`, an induction on `x` with `y` generalized | `le_of_not_le`, one line: `le_total` with the refuted side resolved away |
| a convoy `match leb(x, h) as λ b => (leb(x, h) = b) -> …` applied to `refl`, then `trans` of two congruences | `match le_dec(x, h) as λ d => …`, whose motive names `or_pick`'s own scrutinee |

The proofs lost **every** `j`, **every** `trans`, and every congruence. The
reason is structural rather than lucky: a `Bool` scrutinee has to be reached by
an equation, because nothing about `b` tells the goal which branch was taken; a
decided disjunction is reached by a motive that mentions the scrutinee, so each
arm's goal has already reduced to the branch that arm picked. `le_head_insert`'s
two arms are now a hypothesis handed back unchanged, both of them.

What did *not* change: `insert` and `isort` still compute. `isort([3,1,2])` is
`refl`-provably `[1,2,3]`, which is the property the whole "a decider is a `fn`,
never a `theorem`" discipline exists to protect.

The discipline outlived its first reason. A theorem whose statement carries
data now keeps a sealed proof that a stuck elimination opens
(docs/kernel/theorem-witness-unfolding-design.md), and a decision's statement
does. Checked 2026-12-01 (same doc, §7): a theorem decider would compute
where it is matched on, but not where a decision is compared as a value
(`Bool::is_true_dec_yes`, a picked value such as `max_of(2, 5) = 5` when the
picker is a theorem), and every opener would lose its verdict-store entry
and the `unfold` primitive (the untrusted evaluator and goal-motive synthesis
through definitions were also lost then, and see a sealed proof since
2026-12-02, same doc §6). Nothing is bought in exchange: every client of a decider opens it. So `dec` and
`DecEq::eq_dec` stay `fn`-shaped and the deciders stay `fn`s.

## 5. Residue

- **The equation carrier** (§3.1) — `issues/decidable-equation-carrier.md`.
- ~~**Value-generic instances** (§3.2)~~ — landed 2026-08-17,
  `docs/language/classes/value-generic-instances-design.md`. It was the one that unblocked the
  relations, and it cost a binder list: the resolver, the registry key and the
  unifier all needed nothing.
- **`Decide` is now the widest class in the registry**, and selection tries
  every candidate of a class in sorted order. Seven instances after the
  value-generic one, each a
  checking-position elaboration per goal. Not measured — per `CLAUDE.md` this
  was not a perf round — and filed as
  `issues/resolution-candidate-fan-out.md`.
- **`Iff` has no composition instance.** Nothing wanted one yet; it is
  `And<P -> Q, Q -> P>` in content, and deciding implications is a bigger
  question than this class settled.

## 6. Instance ordering (added 2026-09-09)

Resolution now tries the instances registered at the goal carrier's own head
before the rest, when the head can be read off the solver parameter's written
type at the call site; the mechanism, why it is an ordering and not a keying,
and the measurement that made it load-bearing are
`docs/tactics/reflection-through-decide-instances-design.md` §2–§3. For `Decide` the
consequence is that a value-generic instance keyed at a specification's head
— `Decide<unsigned_lt(n, a, b)>` in `std/bitvec` — is built before the
derived `Le`/`int::Le` instances that fit the same goal by unfolding it, which
is the "more specific wins" that `issues/decidable-relations-and-comparison.md`
was asked to settle. The `decide` goal combinator (§4 there) is what consumes
the instance at a closed goal.
