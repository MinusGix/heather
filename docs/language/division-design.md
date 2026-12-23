# Division: `x⁻¹`, `x / y`, and the tactic that finds the sign

Status: a design to decide on, 2026-12-23. A prototype is on the branch
`claude/design-division`, and every example below was run with it unless it says
otherwise. The decisions are [at the end](#what-minus-decides). Issue:
[powers, sums, division](../../issues/k1-math-notation.md).

Numerals from 2 up are another design. Until they are there, checked lines say `(1 + 1)`
where the library will say `2`, and `K.of_nat(4)` or `(1 + 1 + 1 + 1)` where it will say `4`.

## In short

- `x⁻¹` is the inverse of the class, `K.inv(x, h)`, and `h` is found. `x / y` is
  `x * y⁻¹`, as `x - y` is `x + -y`. Neither has a value at zero.
- One tactic, `sign`, finds `h`. It works out on which side of zero a number is, from
  how the number is made. It also proves `0 < x`, `0 <= x`, `x < 0` and `x <= 0`.
- What it knows about operations are theorems of the library. `register sign name;`
  adds one.
- `ring` knows that `x * x⁻¹ ≈ 1`, and `linarith` knows that `x / 2` is half of `x`.
- Two different proofs in scope are no error for `x⁻¹`. The choice doesn't depend on
  what a proof finds out later, and any two inverses of a number are `≈`.
- `half` goes away. `Reciprocal` stays.

## Before and after

I rewrote every use of `half` and of `K.inv` in `lib/std/algebra/field.hthr` and
`lib/std/analysis`. All of it checks. From `field.hthr`, before:

```
theorem small_factor({ c, e: K }, hc: 0 <= c, he: 0 < e): ∃ v: K, 0 < v ∧ c * v <= e {
    have pos: 0 < c + 1 := K.add_one_pos(hc);
    let v := e * K.inv(c + 1, Inr(pos));
    have pv: 0 < v := K.mul_pos(he, K.inv_pos(pos));
    have total: (c + 1) * v ≈ e := by ring(K.mul_inv(c + 1, Inr(pos)));
    ⟨v, pv, by linarith⟩
}
```

and after:

```
theorem small_factor(c, e: K, hc: 0 <= c := by sign, he: 0 < e := by sign): ∃ v: K, 0 < v ∧ c * v <= e {
    let v := e / (c + 1);
    have pv: 0 < v := by sign;
    have total: (c + 1) * v ≈ e := by ring;
    ⟨v, pv, by linarith⟩
}
```

More lines, each from the file named:

| File | Before | After |
|---|---|---|
| `sequence` | `let r := K.inv(1 - c, Inr(rest)); let w := d * r;` | `let w := d / (1 - c);` |
| `sequence` | `K.mul_nonneg(Bound::nonneg(first), K.le_of_lt(K.inv_pos(rest)))` | `by sign` |
| `sequence` | `by linarith(near(m, hm), near(n, hn), K.half_add_half(e))` | `by linarith(near(m, hm), near(n, hn))` |
| `halves` | `have times: (y - x) * r * t ≈ y - x := by ring(K.mul_inv(t, Inr(ht)));` | `have times: (y - x) / t * t ≈ y - x := by ring;` |
| `taylor` | `ih * K.inv(K.of_nat(Succ(m)), Inr(K.of_nat_succ_pos(m)))` | `ih / K.of_nat(Succ(m))` |
| `derivative` | `K.small_factor(K.mul_nonneg(br.left, hl), K.half_pos(he))` | `K.small_factor(m * (1 + n), e / (1 + 1))` |

The last line shows a change that comes with this. `K.half_pos(he)` also told
`small_factor` that its number is `half(e)`. `by sign` can't say which number is meant,
so the number is written and the proofs are left out. That reads better: the call says
what is made small, and not why it may be.

## What it stands for

The class says what `⁻¹` means, like its other operators:

```
class OrderedField<A> extends OrderedRing<A> {
    inv as ⁻¹: ∀ x: A, x < 0 ∨ 0 < x → A,
    mul_inv: ∀ x: A, ∀ h: x < 0 ∨ 0 < x, x * inv(x, h) ≈ 1,
}
```

`x / y` has no field, no definition and no lemmas. A lemma such as
`(a + b) / c ≈ a / c + b / c` is `by ring`, and so are the other laws that the previous
library stated by hand. `Nat` keeps its own `/`.

**In a statement.** The proof is looked for where the `⁻¹` stands, with what is in scope
there. `xs[i]` already does that with `omega`.

```
theorem fractions(a, b, x, y: K, hx: 0 < x, hy: 0 < y): a / x + b / y ≈ (a * y + b * x) / (x * y) { by ring }
theorem everywhere(f, g: K → K, apart: ∀ x: K, g(x) < 0 ∨ 0 < g(x)): ∀ x: K, f(x) / g(x) * g(x) ≈ f(x) { λ x => by ring }
```

A hypothesis has to come before the `⁻¹` that needs it. To give the proof yourself, write
`K.inv(x, h)`.

**No junk value.** Lean says `0⁻¹ = 0`. That was decided against on 2026-11-06, and this
keeps to it. For real numbers it isn't possible anyway: nothing decides whether one is
zero, and `cinv` in `lib/std/num/creal.hthr` computes with the distance from zero that the
proof contains.

## Which proof

The proof is a part of the value. Today `K.inv(x, _)` with two different proofs in scope
is an error ([rule 4](proofs-from-scope-design.md)), so that nothing is picked behind
your back. For division that rule is wrong.

**Do two proofs give the same number?** Yes, always up to `≈`. If `u` and `v` are both
inverses of `x`, then `u ≈ u * (x * v) ≈ v`. The prototype has it as a theorem:

```
theorem inv_congr({ x, y: K }, { hx: x < 0 ∨ 0 < x }, { hy: y < 0 ∨ 0 < y }, same: x ≈ y): K.inv(x, hx) ≈ K.inv(y, hy) {
    by ring(K.mul_inv(x, hx), K.mul_inv(y, hy), same)
}
```

They are not the same term. On `Rat` the inverse ignores its proof, but for any `K`, and
for real numbers, `K.inv(x, h)` and `K.inv(x, g)` don't compute to the same thing. We
can't hide the proof from the kernel either: a `Squash` may not be opened to make data,
and the inverse of a real number has to open it.

**Why an error is worse than a choice.** Facts pile up in a proof. With the error, this
would stop at `x⁻¹` because of the second line, although the statement was fine:

```
theorem t(P: K → Sort, c: K, h: c < 1, p: P((1 - c)⁻¹)): P((1 - c)⁻¹) {
    have pos: 0 < 1 - c := by linarith;
    have same: P((1 - c)⁻¹) := p;
    same
}
```

Taking the nearest fact is no better: the third line would mean another term than the
statement, and `p` wouldn't fit.

**The rule.** `sign` uses the shortest beginning of the context that is enough, the
oldest facts first, and always searches it in the same order. In the example `h` is
enough, so `pos` is as if it weren't there, and all three `(1 - c)⁻¹` are one term. A
hypothesis added at the end can't change what was found before.

**Where it still differs.** Two cases, and in both `by ring` closes the gap:

- A theorem used with your own proof. `P(K.inv(x, Inr(i)))` and `P(x⁻¹)` differ if `x⁻¹`
  found `h`. The message shows it:

  ```
  expected: P(K.inv(x, @Inr(x < 0, 0 < x, h)))
     found: P(K.inv(x, @Inr(x < 0, 0 < x, i)))
  ```

- A new rule. Rules are tried in the order of their names. I registered a second rule
  about `x * x` that comes first, and `1 / (x * x)` in that file was no longer the term
  that an imported definition had. Trying the rules of deeper imports first would make
  this rare. It can't rule it out.

`x⁻¹` is printed without its proof, unless the proof is all that differs.

## The tactic `sign`

It proves five things: `0 < x`, `x < 0`, `0 <= x`, `x <= 0`, and `x < 0 ∨ 0 < x`. For a
number it tries, in this order:

1. A fact in scope about just this number. It looks through `∧` and through names such as
   `Bound(y, m)`, reads `¬(x < 0)` as `0 <= x`, and uses `∀ x: K, g(x) < 0 ∨ 0 < g(x)` for
   `g(y)`.
2. A registered theorem about the operation that made the number. It then asks the same
   about the parts. A condition that isn't about a sign has to be in scope, or be proved
   by `omega`.
3. If that gives nothing, the same again, with `linarith` for the parts that no theorem
   settles. This is how `c < 1` gives `0 < 1 - c`.

### One program through all of it

`d / (1 - c)` from `sequence.hthr`, with `first: Bound(f(x) - x, d)` and `small: c < 1`:

```
let w := d / (1 - c);
have total: c * w + d ≈ w := by ring;
have hw: 0 <= w := by sign;
```

- **`/`** becomes `d * (1 - c)⁻¹`, and `⁻¹` asks for `1 - c < 0 ∨ 0 < 1 - c`.
- **`sign`** has no fact about `1 - c`. The theorems about `+` would need `0 <= -c` or
  `0 < -c`, and nothing says that. In the second round `linarith` gets `0 < 1 - c` from
  `small`.
- **`ring`** meets the unknown `(1 - c)⁻¹`, and adds `(1 - c) * (1 - c)⁻¹ ≈ 1` to what it
  may use. That is all `total` needs.
- **`sign`** again, for `0 <= d * (1 - c)⁻¹`. A product of nonnegatives is nonnegative
  (`mul_nonneg`). `0 <= d` is inside `first`. `0 < (1 - c)⁻¹` is `inv_pos`, which asks for
  `0 < 1 - c`, and `linarith` has that.

Without `small` it is refused at the first line:

```
error: nothing here says that `1 + -c` is above or below 0
    let w := d / (1 - c);
                 ^^^^^^^
```

### What a library adds

A rule is a theorem that ends in one of the five claims:

```
theorem mul_pos_neg({ x, y: K }, hx: 0 < x, hy: y < 0): x * y < 0 { … }
register sign OrderedRing::mul_pos_neg;

theorem inv_pos({ x: K }, { h: x < 0 ∨ 0 < x }, hx: 0 < x): 0 < K.inv(x, h) { … }
register sign OrderedField::inv_pos;
```

The prototype's 22 rules cover `1`, `+`, `*`, `-x`, `x * x`, `x⁻¹`, `K.pow` and
`K.of_nat`. Nothing about these is built into the tactic. A rule can be about your own
function, also where no search would find the reason:

```
fn size<K: OrderedField>(x: K) → K { x * x - x + 1 }
theorem size_pos<K: OrderedField>({ x: K }): 0 < size(x) {
    have h: 0 <= (x - 1 / (1 + 1)) * (x - 1 / (1 + 1)) := by sign;
    by linarith
}
register sign size_pos;
fn over_size<K: OrderedField>(x: K) → K { x / size(x) }
```

`register` refuses a theorem that could make the search run forever, or that is about
every number:

```
error: `worse` can't be a rule for `sign`: it asks for the sign of something that isn't a part of the number it is about
error: `any` can't be a rule for `sign`: it is about any number, and not about an operation
```

A law of a class has no full name to register, so the prototype states `mul_pos` and
`zero_lt_one` once more as theorems. `register` should take laws too.

### What it refuses

It names the part that it knows too little about, and not the whole number:

```
error: nothing here says that `b` is above or below 0, only that it is not below 0
fn f<K: OrderedField>(a, b, c: K, ha: 0 < a, hb: 0 <= b) → K { c / (a * b) }
                                                                    ^^^^^^^
```

| Written | Message |
|---|---|
| `x / y`, nothing known | `` nothing here says that `y` is above or below 0 `` |
| `x / y` with `h: ¬(y ≈ 0)` | the same. In a constructive field that isn't enough |
| `x / 0` | `this is 0, and 0 has no inverse` |
| `1 / K.of_nat(n)` | `` nothing here proves `0 < n` `` |
| `0 < (x - y) / x` with `x < y` | `` it is the other way around: `(x + -y) / x` is below 0 `` |
| `x <= y` with `by sign` | `` … and this is `x <= y`. Try `linarith` `` |
| `x⁻¹` in an ordered ring | `` no class gives `⁻¹` a meaning for `K` `` |

It doesn't look into the fields of a struct. With `hf: Contraction(f, c)`, `hf.nonneg` has
to be named, as for `linarith`.

### One tactic, and `linarith` beside it

**Positive and apart from zero** are one question. `x * y` is apart from zero if both
parts are, and to know that `x⁻¹` is positive one has to know that `x` is. Two tactics
would have the same rules and call each other. `sign` is the name for both, and `apart`
would be odd for `0 <= x`.

**`linarith`** is another question. It adds facts up and sees a product as one unknown.
`sign` multiplies and never adds two facts. `0 < e / (c + 1)` is for `sign`, and `linarith`
refuses it. `x <= y` is for `linarith`. `sign` calls `linarith` for parts, and `linarith`
doesn't call `sign`: when it needs `0 <= x * y`, write `by linarith(K.mul_nonneg(hx, hy))`
or a `have … := by sign`.

## `ring` and `linarith`

`ring` adds `x * x⁻¹ ≈ 1` for each inverse it meets, also for one inside another. This
goes for `x⁻¹⁻¹ ≈ x`, for fractions, and for two inverses of a number with different
proofs. It needed one repair in the search for combinations
(`crates/k1-tactics/src/ideal.rs`): from `2 * h = 1` and `4 * q = 1` it didn't see that
`h = 2 * q`.

`linarith` reads `x / n` for a number `n` as a fraction of `x`:

```
theorem shares({ x, y, z, e: K }, h: x < e / (1 + 1) / (1 + 1), g: y < e / (1 + 1 + 1 + 1), i: z < e / (1 + 1)): x + y + z < e { by linarith }
```

It multiplies each line until no fraction is left, and `ring` checks the sum.

## What becomes of the rest

**`half`** goes, with `half_pos`, `half_add_half` and `quarter`. The first is `e / 2`, the
next two are `by sign` and nothing at all, and a quarter is `e / 4`.

**`Reciprocal`** stays next to `Bounded`. `λ x => f(x) / g(x)` is a function of every
number, so `g` must be apart from zero everywhere, and not only on `d`. `Reciprocal(d, g, r)`
says less: `r` is `1 / g` on `d`, and anything elsewhere. `1 / x` on an interval above
zero needs that:

```
theorem one_over<K: OrderedField + Max>({ a, b: K }, ha: 0 < a): Reciprocal(Interval(a, b), λ x => x, λ x => 1 / K.max(x, a))
```

`K.max(x, a)` is `x` on the interval and positive everywhere. `sign` knows that from a rule
about `max` that I registered for this, and that would belong to the library.

**The quotient rule** stays as it is for that case, and gets the usual form beside it:

```
theorem Deriv::div(…, hf: Deriv(d, f, p), hg: Deriv(d, g, q), apart: ∀ x: K, g(x) < 0 ∨ 0 < g(x), …):
    Deriv(d, λ x => f(x) / g(x), λ x => (p(x) * g(x) - f(x) * q(x)) / (g(x) * g(x)))
{
    Deriv::congr(Deriv::quotient(hf, hg, λ x _ => by ring, bf, br, bp, bq), λ x _ => by ring, λ x _ => by ring)
}
```

With `λ x => by sign` for `apart` it gives the derivative of `x / (1 + x * x)`. It still asks
for a bound of `λ x => (g(x))⁻¹` on `d`. The other way would be derivatives of functions
that take a proof, `∀ x: K, d(x) → K`. Then every theorem about `Deriv` passes proofs
along, to help one of them.

## The previous toolchain

`lib/std/algebra/field_division.hthr` at `legacy-final-2026-12` had the same surface: no
junk value, a proof found at the call, `e / 2`, and a removed `half`. What is different:

| Then | Now | Why |
|---|---|---|
| `div(a, b, h)`, a function with laws of its own | `a * b⁻¹` | `ring` proves the laws. I checked twelve of them |
| Rules were `evidence theorem`s, found by the search for instances | `register sign` | One list for one tactic, and it can say what is missing |
| `PositiveBy(x)` and two more one-place names, so that the search ends | A check when a rule is registered | The statements stay as people write them |
| Then `nlinarith` | `linarith` for a part | There is no `nlinarith` now, and nothing in the trial needed it |
| It also knew `abs` | Not yet | It comes with `\|x\|` |

This goes against three older notes. [Division](../library/division-design.md) made `/` a
function of its own. [Inverse and power notation](../library/inverse-power-notation-design.md)
found the proof with `infer`. Rule 4 of
[proofs from scope](proofs-from-scope-design.md) makes two proofs an error, and here it
shouldn't.

## Where this meets the other designs

- **Numerals.** I need five things about `2: K`. It is one small term, and not a sum of
  ones ([measured below](#what-a-division-costs)). `0 < 2` is a rule of `sign`, with a proof
  of one step, for `1000` too. `ring` and `linarith` read `2` as the number. It is the same
  term in a statement and in a proof. And `e / 2` takes its type from `e`, so that `2` isn't
  a `Nat`. `K.of_nat(2)` has the first three already.
- **Powers and `|x|`.** `x ^ n` and `|x|` each bring their rules: positive, not negative, and
  apart from zero if `x` is. An even power is also never negative. `x ^ (-1)` isn't proposed.
- **Operators on functions.** `f / g` can't be made from the functions alone. It needs
  `∀ x, g(x)` apart from zero, which `sign` can find from a hypothesis or a rule.
- **Bundled arguments.** If facts in scope include the fields of a bundle, `sign` and
  `linarith` should both see them. They share the code that collects facts.
- **Working on goals.** `rw` with `x ≈ y` inside `x⁻¹` has to change the proof too. `inv_congr`
  is the step for it. A tactic for orders doesn't replace `sign`.

## What a division costs

The proof is part of the term, so each mention of `e / 4` carries a proof of `0 < 4`. The
fast kernel remembers what it has checked. The small one, which checks the library a
second time, doesn't. It counts steps, and gives up at 100 million. The steps for
`e / 4 + e / 4 + e / 4 + e / 4 ≈ e`, by `ring`:

| What stands for `e / 4` | Million steps |
|---|---|
| `e * i`, with `h: 4 * i ≈ 1` | 0.2 to 0.4 |
| `e / K.of_nat(4)` | 0.4 to 0.8 |
| `e / (1 + 1 + 1 + 1)` | 6.4 to 12.8 |

In the first form of the trial, with `1 + 1 + 1 + 1`, three theorems went over the limit:
`Bracket::cut`, `UnifCont::ivt_nonconst` and `HasIntegral::adjacent`. Two were within it
again with `K.of_nat(4)`.

The third had `let c := 3 / 4`, and then a page of statements about `c`. The value of a `let`
is in each of them. That proof only needs two facts about `c`, so it now hides the value:

```
have some: ∃ c: K, 0 < c ∧ c + c + c + c ≈ 1 + 1 + 1 := ⟨(1 + 1 + 1) / K.of_nat(4), by sign, by ring⟩;
have ⟨c, pos, hc⟩ := some;
```

So numerals have to come before the library is rewritten. If a large divisor turns out to be
slow as well, a found proof could become a theorem of its own, so that each mention only
names it. I tried that by hand for `1 + 1 + 1 + 1`: it saves a factor of two to four, and a
better numeral saves more. I would leave it until it is needed.

**Checking takes longer too.** `lib/std/analysis` from an empty cache took 2.3 s before
the trial and 2.8 s after (the averages of five runs each). Added up over the declarations,
which are checked in parallel, it is 2.3 s and 3.6 s in one run. The time goes to proofs
that now search for signs, most of all `Deriv::mul`, `Contraction::cauchy` and
`Bracket::cut`. I made the search itself faster while building it, but I haven't looked for
what is left. That belongs to step 2 below.

## What I tried, and what I didn't

Tried, on the branch:

- The operators, `sign`, `register sign`, and the changes to `ring` and `linarith`. All of
  `lib/std` checks with them. The only changes there are the new theorems and rules, and
  `as ⁻¹` in the class.
- The trial: `field.hthr` and `lib/std/analysis` use `/` instead of `half` and `K.inv`,
  except where a theorem is about `K.inv` with any proof. All of `lib/std` checks, 408 files,
  and the small kernel finishes every proof in the mathematics. It is a commit of its own.
- `Rat`: `0 < x / y ∧ y * (x / y) ≈ x` is `⟨by sign, by ring⟩`.
- Tests, with the rewritten library: those of the elaborator, the tactics, the modules and
  the parser, and `diagnostics`, `front_door` and `library` of the CLI. All pass. A new one in
  `diagnostics` has the refusals above.

Not tried:

- Real numbers. `CReal` has `cinv`, but no instance of `OrderedField` yet.
- A field without an order, such as the complex numbers. The operator doesn't mention an
  order, but the prototype always runs `sign`. See the first step below.
- Numerals themselves.
- The full test suite. Nothing in `lib/` outside of `std` uses these modules.
- What happens with hundreds of rules. The tactic compares the operation first, so a rule
  about another operation costs little.
- Trying rules in the order of imports.

Known faults of the prototype: `register sign` doesn't take laws of a class, and `x - y` is
printed as `x + -y` in messages.

## Order of work

1. **Let the class name the tactic.** A field with a signature,
   `inv as ⁻¹(x: A, h: x < 0 ∨ 0 < x := by sign): A`. The operator then runs what the class
   says, and a field without an order can name another one. Not built.
2. **Merge the operators, `sign`, and `ring` and `linarith`**, with laws in `register` and the
   order of rules by imports. Find out where the extra time goes.
3. **Numerals**, from the other design, with their rule for `sign`.
4. **Rewrite the library**: `half` goes, `small_factor` takes its numbers, `Deriv::div` comes.
   The trial shows how, and is best done again with `2` and `4`.
5. **`CReal` as an instance**, and rules for `|x|`, `max` and `x ^ n`.

Step 2 doesn't wait for step 3. Step 4 does.

## What Minus decides

1. **Is `x / y` just `x * y⁻¹`?** I recommend yes. A function of its own would need its
   laws, and `ring` would have to open it.
2. **May `x⁻¹` pick a proof when several fit?** I recommend yes, with the rule of the
   shortest beginning. The error stays for functions that don't name `sign`.
3. **One tactic, named `sign`?** I recommend both. `apart` is the other name I considered,
   and `positivity` is what Lean calls the part about `0 < x`.
4. **`register sign name;` for theorems, with nothing built in?** I recommend yes.
5. **Should `ring` and `linarith` know inverses without being told?** I recommend yes. Without
   it each `half_add_half(e)` comes back as `K.mul_inv(…)`.
6. **`x < 0 ∨ 0 < x`, or a name such as `Apart(x)`?** I recommend writing it out. It is short,
   `match` works on it, and it appears once `⁻¹` is there mostly in `∀ x, g(x) < 0 ∨ 0 < g(x)`.
7. **Does `half` go?** I recommend yes, together with the numerals.
8. **`Reciprocal` for a part of the numbers, and `Deriv::div` for all?** I recommend keeping
   both, and no derivatives of functions that take a proof.
9. **May a class name the tactic of an operator?** I recommend yes, before the complex
   numbers and not after.
