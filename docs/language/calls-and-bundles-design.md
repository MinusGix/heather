# Method calls on hypotheses, operators on functions, and bundles

Status: proposed, 2026-12-23. The prototype and the trials are on the branch
`claude/design-calls`. Nothing in `lib/` has changed. The
[decisions](#decisions-for-minus) are at the end.

Three things make statements and proofs shorter:

1. `hf.add(hg)` calls `Deriv::add` when `hf: Deriv(d, f, p)`.
2. `f * g` is the function `λ x => f(x) * g(x)`.
3. Arguments that always travel together become a struct.

In this document, **checked** means that the prototype did it. **Assumed** means that
nobody has tried it.

## The result in one theorem

`Deriv::sub` and `Deriv::add` in `lib/std/analysis/calculus/derivative.hthr` today:

```
theorem sub({ f, g, p, q: K → K }, hf: Deriv(d, f, p), hg: Deriv(d, g, q)): Deriv(d, λ x => f(x) - g(x), λ x => p(x) - q(x)) {
    add(hf, neg)
}

theorem add({ f, g, p, q: K → K }, hf: Deriv(d, f, p), hg: Deriv(d, g, q)): Deriv(d, λ x => f(x) + g(x), λ x => p(x) + q(x)) {
    λ e he => Nearby::map(Nearby::and(hf(half(e), K.half_pos), hg(half(e), K.half_pos)), λ x y h _ _ _ near =>
        Bound::weaken(Bound::add(near.left, near.right), by ring, K.le_of_same(by ring(K.half_add_half(e)))))
}
```

With all three pieces (checked, `2b-step.hthr`):

```
theorem sub({ f, g, p, q: K → K }, hf: Deriv(d, f, p), hg: Deriv(d, g, q)): Deriv(d, f - g, p - q) { hf.add(hg.neg) }

theorem add({ f, g, p, q: K → K }, hf: Deriv(d, f, p), hg: Deriv(d, g, q)): Deriv(d, f + g, p + q) {
    λ e he => hf(half(e), K.half_pos).and(hg(half(e), K.half_pos)).map(λ x y h _ near =>
        near.left.add(near.right).weaken(by ring, K.le_of_same(by ring(K.half_add_half(e)))))
}
```

The proof now reads in the order in which it happens: take both estimates, join them,
and for each step add the errors and tidy up.

The trials are complete files that can be read next to the original. All of them pass
`check --deny-axioms`:

| File in `docs/language/calls-and-bundles/` | What it is |
|---|---|
| `1-calls.hthr` | `derivative.hthr` up to `quotient`, with method calls and `f * g` |
| `2a-step-with-points.hthr` | the same, with the points inside the step |
| `2b-step.hthr` | the same, with the points outside the step |
| `3-bounded-deriv.hthr` | a derivative that carries its bounds, and two callers |
| `4-target.hthr` | the rounding arguments of P3109 as a struct |

`1-calls.hthr` has 10% less text than the original (6150 characters for 6817, without
comments), and 6 qualified names such as `Bound::add` where there were
61. The gain is in the reading more than in the length.

---

# 1. Method calls on a hypothesis

## The rule

> For `h.f(…)`, read the type of `h` as it is written. If it is `Name(…)`, look for
> `Name::f`. If there is none, unfold `Name` one step and look again. A struct ends the
> search: it is its fields, then its methods.

`Deriv(d, f, p)` stands for `∀ e, 0 < e → Nearby(…)`. Today the type is unfolded all the
way before the name is looked up, so nothing is left of `Deriv` and the message is
`unknown observation or method`. The rule reads the name first.

What follows from it, all checked:

| Written | Means | Why |
|---|---|---|
| `hf.add(hg)` | `Deriv::add(hf, hg)` | `Deriv` is the name as written |
| `hf(e, he).map(…)` | `Nearby::map(…)` | the type of the call is a `Nearby` |
| `bf.left` | the first half of `Bounded` | there is no `Bounded::left`, and it unfolds to an `∧` |
| `hf(e, he)` | the estimate for `e` | `hf` is still a `∀`; calling it hasn't changed |
| `hf.neg` | `Deriv::neg(hf)` | nothing is left to write, so `()` can go |

`action_bind` already finds `T::bind` by unfolding a type step by step, so this isn't a
second idea in the elaborator.

**Which argument the receiver fills.** The first written parameter whose type is that
name. For `add(hf, hg)` it is the first argument. For `scale(c: K, hf: Deriv(d, f, p))`
it is the second, so `hf.scale(c)` works without moving parameters around. A parameter
in braces is never filled.

**A declaration that takes no such value is passed over.** `Deriv::pow` takes a bound
and a number, and no `Deriv`. `hf.pow(3)` can't mean anything, so it says so. This isn't
only for messages. `Held` in `access_frame.hthr` is a name for something that has a
method `at`, and `Held::at` takes no `Held`; without this rule that file stops checking.

**Clashes.** The outer name wins. If someone declares `Bounded::left`, then `bf.left`
means that one. For a struct, a field wins over a method, as today. There is no ranking
and no trying of alternatives: the first name that fits is the one.

**Facts of a class have no methods.** With `hx: 0 < x`, `<` is the class's own, so the
only place to look would be the class `K`. That is already written `K.half_pos(hx)`, and
one spelling is enough. The message says it (below).

**A dot after a call that leaves out proofs.** `hf.mul(hg)` still wants four bounds.
When a dot follows, they are found in scope first, as if the call were complete:

```
hf.mul(hg).add(hk)          // add(mul(hf, hg), hk), with the four bounds found
```

## One program, step by step

```
theorem t<K: OrderedField>({ d: K → Sort }, { f, g, h, p, q, r: K → K }, { m, n, a, b: K },
    hf: Deriv(d, f, p), hg: Deriv(d, g, q), hk: Deriv(d, h, r),
    bf: Bounded(d, f, m), bg: Bounded(d, g, n), bp: Bounded(d, p, a), bq: Bounded(d, q, b)):
    Deriv(d, f * g + h, f * q + g * p + r)
{
    hf.mul(hg).add(hk)
}
```

1. `.add` needs to know what stands before it, so `hf.mul(hg)` is read first.
2. `hf` has the type `Deriv(d, f, p)`. `Deriv::mul` exists, and its first written
   parameter about `Deriv` is `hf`. So this is `Deriv::mul(hf, hg)`.
3. That still takes four proofs. A dot follows, so they are looked up now: `Bounded(d,
   f, ?)` is `bf`, and so on for `bg`, `bp` and `bq`.
4. Its type is `Deriv(d, f * g, f * q + g * p)`. `Deriv::add` exists, and the call is
   `Deriv::add(Deriv::mul(hf, hg, bf, bg, bp, bq), hk)`.
5. The result has the type of the goal.

## Refused

Without `bq` in the program above (checked, as printed):

```
error: `hf.mul` needs `Bounded(d, q, ?24)`, and nothing in scope proves it
    { hf.mul(hg).add(hk) }
      ^^^^^^^^^^
in scope:
  bp: Bounded(d, p, a)
  bg: Bounded(d, g, n)
  …
```

The other messages:

```
hf.foo(hf)      `Deriv(d, f, p)` has no `foo`, and there is no `Deriv::foo`
hf.pow(3)       `Deriv::pow` takes no `Deriv`, so it can't follow a dot. Write `Deriv::pow(…)`
hx.half_pos()   `0 < x` has no `half_pos`. It is a law of the class: `K.half_pos(hx)`
K.thrice(x)     no class of `K` has `thrice`
```

## How it reads, and where it doesn't

A chain is better when one thing is worked on in steps. These are from `quotient` and
`close`:

```
Bounded::mul(Bounded::neg(Bounded::mul))          br.mul(br).neg.mul(bq)
Nearby::map(Nearby::and(steep(hf, bp),            hf.steep(bp).and(Nearby::within(pv)).map(λ …)
    Nearby::within(pv)), λ …)
```

The first one shows that shorter isn't always better. Today's line leaves out every
argument, and nobody can see what is multiplied. The chain is longer and says it.

A call is better in two cases:

- **Nothing to start from.** `Deriv::constant(c)` and `Nearby::within(he)` have no
  receiver.
- **The chain would start with a number.** `Deriv::constant(1).sub(Deriv::id)` says `no
  instance`: the receiver is read before the goal is, so `1` is a `Nat`.
  `Deriv::sub(Deriv::constant(1), Deriv::id)` works, because the goal gets there first.
  The message should name the `1`. This is a real limit of reading left to right, and
  session 2 (numerals) has the same question.

The order of the arguments is the order of the statement: for the goal `Deriv(d, f + g,
…)`, `hg.add(hf)` is refused, and the message shows `g + f` against `f + g`.

**Proposed style.** A dot when the value before it is the thing being worked on, and a
qualified call to begin. No `()` when nothing is written in it, on proofs: `hg.neg`, as
`K.half_pos` was decided. The target line in the surface plan has `hf.add(hg.neg())`;
both check.

---

# 2. Operators on functions

## The rule

> If a side of `+ - * %` or prefix `-` is a function, the operator works on the values,
> and the result is the lambda that one would have written.

`f * g` **is** `λ x => f(x) * g(x)`. It is not an instance for function types, and no
trace of the operator stays behind.

- Checked: a file with `f * g + -f - c`, `f * q + g * p` and `(q ∘ f) * p`, and the same
  file with the lambdas written out, give kernel declarations that are equal byte for
  byte (`heather wire`).
- So `ring`, `linarith`, and every theorem see what they see today.
- Mathlib has an instance for functions. `(f * g)(x)` then has to be unfolded before it
  is `f(x) * g(x)`, and some of its derivative rules are stated twice.

| Written | Is | |
|---|---|---|
| `f * g`, `f - g`, `-f` | `λ x => f(x) * g(x)`, … | checked |
| `c * f`, `f + c` with `c: K` | `λ x => c * f(x)`, … | checked |
| `u * v` with `u, v: Nat → K → K` | `λ n x => u(n, x) * v(n, x)` | checked |
| `u(3) * f` | `λ x => u(3, x) * f(x)` | checked |
| `f * λ x => x` | `λ x => f(x) * x` | checked |
| `g ∘ f` | `λ x => g(f(x))` | checked |
| `2 * f` with `f: Nat → Nat` | `λ x => 2 * f(x)` | checked |
| `2 * f` with `f: K → K` | refused, as `2 * x` is today | session 2 |
| `f ^ n` | should be `λ x => f(x) ^ n` | refused today, session 2 |
| `f / g` | refused | session 1, see below |
| `f <= g`, `f ≈ g` | refused | [decision 5](#decisions-for-minus) |

**Mixed sides.** One side may be a value of the type that the function gives. Both sides
as functions must have the same type. `u * f` with `u: Nat → K → K` and `f: K → K` could
mean `λ n x => u(n, x) * f(x)`, but it is refused. Written out, it is clear, and
guessing hides mistakes.

**When nothing is known.** `λ a b => a * b` with no types still fails with `unsolved
hole`, as it does today. If one side has a type, the other gets it. If neither has, the
goal gives it: `(λ x => x) * (λ x => x)` works as an argument of `Deriv`. A bare `1`
where a function is expected isn't the constant function. `λ _ => 1` says it.

**Types with names.** `fn Signal → Sort { Nat → Rat }` is a type of its own, and `s * t`
for two signals looks for what `Signal` declares, never for the lambda. Otherwise giving
a type a multiplication (a convolution, say) would be a trap.

**`∘`.** The parser already knows it, with no meaning attached. `chain` needs it to
state its result: `Deriv(d, g ∘ f, (q ∘ f) * p)`.

**Division.** `x / y` needs a proof that `y` is apart from zero. For `f / g` that is a
proof at every point, and the lambda has none in scope: `d(x)` isn't known inside `λ x
=> …`. The library's way, `f * r` with `r(x) * g(x) ≈ 1` on `d`, fits operators on
functions as it is. If session 1 chooses a division that takes no proof, `f / g` works
by the same rule with nothing to add.

## How goals look

Functions disappear when they are applied, so a goal should say `f(y) * g(y)`. The
elaborator didn't reduce that before printing. In the middle of `Deriv::mul`, the same
goal before and after (checked):

```
Bound((|u: K| f(u) * g(u))(y) + -(|u: K| f(u) * g(u))(x) + …
Bound(f(y) * g(y) - f(x) * g(x) - (f(x) * q(x) + g(x) * p(x)) * (y - x), e * h)
```

Three changes to messages did it: reduce lambdas that are applied, write `x - y` for `x
+ -y`, and write `f * g` for a lambda that is made only of operators on functions. A
lambda that uses its argument otherwise, such as `λ x => f(x) * x`, stays as it is. The
mismatch for `hf.add(hg)` where a difference is wanted becomes

```
expected: Deriv(d, f - g, p - q)
   found: Deriv(d, f + g, p + q)
```

One cost: someone who wrote the lambda also sees `f * g`. They are the same term, so the
printer can't know.

## One program, and one refused

`Deriv(d, f * g + h, …)` from the program above: the outer `+` has two sides whose names
say that they are functions `K → K`. The left side is `f * g`, which is a function for
the same reason. Under a fresh `x` the values are `f(x) * g(x)` and `h(x)`, and `+` at
`K` joins them. The result is `λ x => f(x) * g(x) + h(x)`.

Refused (checked):

```
fn t<K: OrderedField>(f: K → K, u: Nat → K → K) → K → K { u * f }
error: type mismatch
expected: Nat -> K -> K
   found: K -> K
```

## `·` should stay away

`·` was in the previous toolchain ([its design](argument-slot-sections-design.md)):
`-f(·)` for `λ x => -f(x)`. I recommend against it, and so against that document. K1
parses `·` and gives it no meaning.

I sorted the 515 lambdas in `lib/std/analysis` and `lib/std/algebra` with a small script
that reads the text, so the numbers are close and not exact:

| Lambdas | Count | `·` |
|---|---|---|
| several arguments | 278 | `·` names none of them |
| argument used more than once | 56 | needs `·₀` |
| argument not used, or a block, or only the argument | 44 | no use |
| used once, two or more brackets deep | 64 | **means something else** |
| used once, at most one bracket deep | 73 | works |

The fourth row is the trouble. The old rule gives `·` to the nearest argument that can
be a function, so `Bound(xs(·) - l, e)` is `Bound(λ n => xs(n) - l, e)` and not `λ n =>
Bound(xs(n) - l, e)`. A reader has to know the rule to read the line. In the last row, a
good part is `c * xs(n)`, `-f(x)` or `f(x) * z`, which are now `c * xs`, `-f` and `f *
z`. What `·` would still save is a few dozen lambdas such as `λ x => x - a`, by four
characters each.

---

# 3. Bundles

The test for all of them: **is it one thing with a name, and do several theorems speak
about it?** A struct that only shortens a parameter list moves the arguments somewhere
else.

## A step

Everything that `Nearby` gives takes seven arguments: two points, a distance, two proofs
that the points are in `d`, a bound, and that the distance is small. The three proofs
always say the same thing: *this is a step in `d`*.

```
// `x` and `y` are in `d`, and at most `h` apart.
struct Step<K: OrderedField>(d: K → Sort, x: K, y: K, h: K) {
    dx: d(x),
    dy: d(y),
    near: Bound(y - x, h),
}
```

I tried two versions, and the first one is worse:

| | Points inside (`2a`) | Points outside (`2b`) |
|---|---|---|
| A callback | `λ s near => …` | `λ x y h s near => …` |
| A statement | `Nearby(d, λ s => Bound(f(s.y) - f(s.x) - p(s.x) * (s.y - s.x), e * s.h))` | `Nearby(d, λ x y h => Bound(f(y) - f(x) - p(x) * (y - x), e * h))` |
| A caller with two points | `error(⟨x, y, y - x, dx, dy, hw⟩, short)` | `error(x, y, y - x, s, short)` |
| Text (the original in style 1 is 6150) | 6165 | 6103 |

With the points inside, the definition of a derivative no longer looks like one. A
definition is read more often than a callback, so the points stay outside.

**What it gives.** Lines of `derivative.hthr` and `continuous.hthr`, before and after:

```
λ x y h dx dy _ near => Bound::weaken(near, by ring(hfg(x, dx), hfg(y, dy), hpq(x, dx)), K.le_refl)
λ x y h s near => near.weaken(by ring(hfg(x, s.dx), hfg(y, s.dy), hpq(x, s.dx)), K.le_refl)

error(f(x), f(y), (1 + m) * h, maps(x, dx), maps(y, dy), steep, by linarith(K.mul_le(small, hl)))
error(f(x), f(y), (1 + m) * h, s.map(maps, steep), by linarith(K.mul_le(small, hl)))

hf.right(x, y, h, dx, dy, hxy)          // continuous.hthr, four times
hf.right(x, y, h, s)                    // assumed, not tried on that file
```

The second pair is the real gain. `f` turns a step in `d` into a step in `u`, and that
now has a name, `Step::map`. So do `s.nonneg` and `s.widen(inside)`.

**What it costs callers.** One that has two points builds the step: `have s: Step(d, x,
y, y - x) := ⟨dx, dy, by linarith⟩`. In `mean_value` (checked) this replaces a `have`
that was already there. One that takes a step apart writes `s.dx` where it wrote `dx`,
which is longer in a line that uses it twice. The callbacks lose two arguments, and `λ x
y h _ _ _ near` becomes `λ x y h _ near`.

**Verdict: worth it, with the points outside.** `Lipschitz` and `Deriv` then speak about
the same thing. The name `Step` is also used in `lib/x86` and in the SAT checker. That
only matters in a file that imports both.

`h` is there because no absolute value is needed to say that points are near. If session
2 adds `|x|` for any ordered ring, `near` can be written `|y - x| <= h`. The struct
doesn't change.

## A derivative that carries its bounds

Without division by zero or suprema, a product rule needs both functions bounded.
`Deriv::mul` takes four bounds, `chain` two and `quotient` four. The values of the
bounds never appear in the result. So bundle them:

```
fn IsBounded<K: OrderedRing>(d: K → Sort, f: K → K) → Sort { ∃ m: K, Bounded(d, f, m) }

// `f` has the derivative `p` on `d`, and both are bounded there.
struct BoundedDeriv<K: OrderedField>(d: K → Sort, f: K → K, p: K → K) {
    deriv: Deriv(d, f, p),
    value: IsBounded(d, f),
    slope: IsBounded(d, p),
}
```

The rules lose their side conditions (checked, all from `constant` to `pow`):

```
theorem mul(hf: BoundedDeriv(d, f, p), hg: BoundedDeriv(d, g, q)): BoundedDeriv(d, f * g, f * q + g * p)
theorem chain(hf: BoundedDeriv(d, f, p), hg: BoundedDeriv(u, g, q), maps: ∀ x: K, d(x) → u(f(x))): BoundedDeriv(d, g ∘ f, (q ∘ f) * p)
```

**A caller, both ways**: the derivative of `(x³ + c) * (1 - x)` on an interval (checked,
both in `3-bounded-deriv.hthr`).

```
Deriv::mul(
    Deriv::add(cube, Deriv::constant(c)),
    Deriv::sub(Deriv::constant(1), Deriv::id),
    Bounded::add(Bounded::pow(small, 3), Bounded::constant(c)),
    Bounded::add(Bounded::constant(1), Bounded::neg(small)),
    Bounded::add(Bounded::pow_slope(small, 3), Bounded::constant(0)),
    Bounded::add(Bounded::constant(0), Bounded::neg(Bounded::constant(1))),
)

BoundedDeriv::pow(small, 3).add(BoundedDeriv::constant(c)).mul(BoundedDeriv::sub(BoundedDeriv::constant(1), BoundedDeriv::id(small)))
```

Four of the six arguments repeat the formula, once for each bound. Bounds have to be
found by following the formula, and the bundle does that in the same step as the
derivative.

**It should be a layer, not a new `Deriv`.** Two theorems speak against putting the
bounds into `Deriv` itself:

- `mean_value` concludes `Bound(f(b) - f(a), m * (b - a))`. It needs the number `m`, and
  an `∃` hides it.
- `derivative_integral`, in the fundamental theorem of calculus, would have to prove
  that a uniformly continuous function on an interval is bounded. I searched for that
  theorem in the library by its words and found none.

**What it costs.** About 100 lines, and a second set of rules with the same names. And
today only two theorems in the library bring bounds by hand: `Deriv::pow` and
`taylor_term::deriv`. I rewrote the second one (checked): 712 characters for 820, with
the line `have size: Bounded(u, …)` gone. That is a small gain. The bundle pays when
formulas are differentiated, and the library doesn't do much of that yet.

**Verdict: the better form for callers, but not urgent.** Add it with the first file
that differentiates formulas (`exp`, `sin`, differential equations), and tell callers to
start there. `Deriv` keeps the definition, the proofs of the rules, and the theorems
that name a bound.

I would not call it `Smooth`, since that means *has all derivatives*.

## The other candidates

I read each file. Only P3109 was tried.

| Candidate | What travels | Verdict |
|---|---|---|
| `float/p3109/ops.hthr` | `F, s, hn, rnd, sat` in 34 lines | **Yes.** It is one thing: where a result goes, and how it gets there |
| `data/hash/swiss_table.hthr` | `c, s` open 84 declarations, `m, p, c, s` 51 | **Yes, after a design of its own** |
| `algebra/pcm.hthr` | `same, op, valid` | No struct. It is a class that doesn't own its operations yet |
| `lib/c0/k0_fund_main.hthr` | `env, wf, m, laws` | No struct. Parameters of a section |
| `algebra/hurwitz.hthr` | `r, rel, l` | Done already. It uses `K: CommRing`, and the issue is out of date |

**P3109** (checked, `4-target.hthr`):

```
fn op_add(F: Format, s: Signedness, hn: Truth(has_nan(F.specials)), rnd: Rnd, sat: Saturation,
    Fx: Format, x: Float(Fx), Fy: Format, y: Float(Fy)) → Float(F) { … }

struct Target { format: Format, sign: Signedness, has_nan: Truth(has_nan(format.specials)), round: Rnd, overflow: Saturation }

fn Target::add(to: Target, { F, G: Format }, x: Float(F), y: Float(G)) → Float(to.format) { … }
```

A call goes from `op_add(F, s, hn, rnd, sat, Fx, x, Fy, y)` to `to.add(x, y)`. They are
the same function: `Refl()` proves it. The theorems there take a layout `L` and use
`L.s` and `L.hn`, so a target with a layout in place of `sign` and `has_nan` may be
better. I didn't try that.

**The Swiss table.** `c` is the list of control words, `s` the list of slots, and `n`
and `e` count the full and the empty ones. An insertion changes all four together, and
`SwissValid(m, p, c, s, n, e)` is the statement that they belong together. That is a
data structure whose name is missing. The existing `SwissTable` is the *model*, a
function from keys to values. A raw table `{ ctrl, slots, len, empty }` would turn
`SwissValid` into a statement about one value, and `PhysicalHas(c, s, k)` into
`t.has(k)`. It touches at least 84 of the 373 declarations in the file, so it needs its
own round. Only `lib/std/data.hthr` imports it.

**`pcm`.** `class Pcm<A>(same, op, valid)` is how `Ring` looked before the algebra
hierarchy. The same answer applies: `class Pcm<A> extends Setoid<A> { op as …, valid, …
}`. A struct would be a second way to do what a class does.

**`c0`.** `wf` and `laws` are proofs, and `env` and `m` can be read off their types. A
section with `{ env, m }` in braces and the two proofs found in scope removes them from
the calls. No new feature is needed. Assumed, not tried.

---

# What the prototype showed

It is about 400 new lines in `crates/elab-v2-arena`, mostly in `methods.rs` and
`pointwise.rs`.

| Check, on the branch with master `4f9448cf4` merged, from empty caches | Result |
|---|---|
| `lib/std`, `lib/k1`, `lib/native` | 17,656 declarations pass, no file changed |
| `lib/x86`, `lib/c0` | pass, no file changed |
| `scripts/test -p heather-elab-v2-arena` | 292 passed, 2 ignored |
| `scripts/test -p heather-k1-cli --test front_door --test diagnostics` | 31 passed |
| Method calls that the library has already (352) | none changes which argument is filled |
| Time for a cold check of `lib/std/analysis.hthr`, three runs each, before the merge | 5.7–6.0 s without, 5.4–5.9 s with: no difference |

The full suite has not run, nor the tests of the formatter and the language server.

Building it turned up four faults that hide behind these features. The prototype fixes
them, and they are worth keeping whatever is decided here:

- After `let ⟨m, bf⟩ := h;` the goal `Deriv(…)` had turned into its `∀`, so the proofs
  that a call left out weren't found. A goal now keeps its name.
- A hypothesis out of an `∃` had the type `(λ m => P(m))(m)`, and wasn't found by name
  for the same reason.
- A lambda is now checked against a goal whose name stands for a `∀`.
- Goals and errors showed lambdas that were applied but not reduced.

**What is missing in the prototype.** Methods on something lent with `&mut` (`lend.rs`)
still use the old lookup. The message `no instance` for a number in a receiver names
nothing. A pattern in a lambda, `λ x y h ⟨dx, dy, near⟩ => …`, isn't parsed, and would
help with every bundle.

**Not tried:** the rest of the analysis files with these forms; `Step` in
`continuous.hthr` and `ftc.hthr`; the Swiss table, `pcm` and `c0`; `rw` along a
hypothesis that was stated with `f * g` (the term is the same, so I assume that nothing
changes).

# Where this touches the other sessions

| Session | Where |
|---|---|
| 1, division | `f / g` is refused, because the proof at each point isn't in scope. A division without a proof would work at once |
| 2, numerals, powers, sums, `\|x\|` | `2 * f` and `f ^ n` follow from `2 * x` and `x ^ n`: whoever adds an operator should go through `Elab::operate`, and gets functions with it. A number in a receiver is a `Nat`. `Step.near` and `Bound` could be written with `\|x\|` |
| 4, goals | Both change `surface.rs`, `scope.rs`, `nominal.rs` and `lib.rs`. A trial merge with `claude/design-goals` (`e00d44bad`) conflicts in one place in `surface.rs`, where that branch adds an argument to `field_call` in lines that I indented, and in the cache key. Goals that keep their name, and the new way they are printed, change what `apply`, `rw` and named goals start from |

# Older notes that this goes against

- [Argument-slot sections](argument-slot-sections-design.md) are implemented in the
  previous toolchain. I propose not to bring them back: operators on functions cover the
  good cases, and `·` is ambiguous to a reader in about half of the others.
- `issues/method-receiver-position.md` describes `x.f(a)` where the receiver was the
  last argument, and says that neither first nor last is right. This goes by type: the
  first parameter that is *about* the receiver's type.
- [Receiver member resolution](classes/receiver-member-resolution-design.md) also weighs
  functions in scope that aren't in the type's namespace. K1 doesn't, and this keeps it
  so: after a dot comes something of that type.
- The surface plan's target for `Deriv::sub` writes the lambdas out and has `hg.neg()`.
  This proposes `f - g` and `hg.neg`.

# Order of work

1. **Method calls**, with the four fixes and their tests. Merge with session 4 first,
   since both change the same files. Add `&mut` receivers and the message for numbers.
2. **Operators on functions** and `∘`, with the printing. Independent of 1.
3. **Rewrite the analysis files**, one commit each: `bound`, `nearby`, `derivative`,
   `continuous`, `mean_value`, `ftc`, `taylor`. `1-calls.hthr` is most of the third.
4. **`Step`**, in the same files. It is easier to review after 3 than mixed with it.
5. **`Target`** in P3109. Independent of everything above.
6. **The Swiss table**, with a short design first. `pcm` goes with the separation
   algebra.
7. **`BoundedDeriv`**, with the first file that differentiates formulas.

# Decisions for Minus

| # | Question | I recommend |
|---|---|---|
| 1 | Does `h.f` look at the name as written, then unfold a step at a time? | **Yes.** |
| 2 | Does the receiver fill the first parameter that is about its type, wherever it stands? | **Yes.** The alternative, always the first one, means moving parameters such as `c` in `scale(c, hf)` |
| 3 | `hg.neg` or `hg.neg()` when nothing is written? | **`hg.neg`** for proofs, as with `K.half_pos` |
| 4 | Is `f * g` the lambda, with `c * f` and `g ∘ f`? | **Yes**, and no instance for function types |
| 5 | Do `f <= g` and `f ≈ g` mean *at every point*? | **Not now.** They would be a `∀`, and the theorems here need it only on `d`. `∀ x, d(x) → f(x) ≈ g(x)` says which |
| 6 | Does `·` come back? | **No** |
| 7 | Do goals print `f * g` for a lambda that means it? | **Yes**, although the source may have had the lambda |
| 8 | `Step`: the proofs in a struct, the points outside? | **Yes** |
| 9 | `BoundedDeriv` as a layer over `Deriv`? | **Yes, but later**, with its first real caller. And is the name right? |
| 10 | Which other structs? | **`Target` now, the Swiss table after a design.** Not `pcm` (a class) and not `c0` (a section) |
