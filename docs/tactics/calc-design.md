# `calc`

A chain of steps, read like a calculation on paper. This is the design for the
K1 toolchain. It replaces [the equational design](calc-equational-chains-design.md)
and [the one for orders](calc-order-chains.md), which describe the toolchain
before K1.

```heather
theorem half_gap(a, b, c: Nat, h: a = 2 * b, g: b < c): a < c + c {
    calc {
        a = 2 * b := h,
        = b + b := by ring,
        < c + c := by omega,
    }
}
```

The first line is a whole statement. Every later line starts with a relation,
and its left end is the right end of the line above. Each line is a statement of
its own, and what follows `:=` proves it. The chain
proves `a < c + c`, because `=`, `=` and `<` together give `<`.

## A step is an ordinary statement

A step means exactly what the same text would mean in a `have`. The parser reads
`= b + b` as a statement whose left side is already there, so every operator
that a statement can use works in a step. The elaborator elaborates the
statement and then checks the proof against it. Four things follow.

- Any proof works that would work in `have … := proof`: a term, `by ring`,
  `by omega`, `by rw(h)`, `by { … }`, another `calc`. `?goal` prints what this
  step still needs.
- Each end is elaborated once. The next step gets the elaborated term, so
  neighbouring steps can't disagree about it, and nothing compares them.
- The relation comes from the elaborated statement and not from the symbol. If
  `<=` means `rLe` on the rationals, the relation of the step is `rLe`.
- A relation without a symbol can be used by name. In every step after the
  first, `_` in the statement stands for the end above:

  ```heather
  theorem same_rest(m, a, b, c: Nat, h: ModEq(m, a, b), g: ModEq(m, b, c)): ModEq(m, a, c) {
      calc {
          ModEq(m, a, b) := h,
          ModEq(m, _, c) := g,
      }
  }
  ```

  The two ends are the last two arguments. What comes before them, here `m`,
  belongs to the relation. An equation, or a step with a symmetric relation, can
  also be written from the other end, `ModEq(m, c, _)`, when the law at hand
  says it that way.

## Joining two steps

Equality needs no law. `a = b` followed by `R(b, c)` gives `R(a, c)` by
replacing `b`, and so does `R(a, b)` followed by `b = c`. This works for every
`R`.

For all other pairs, `calc` looks for an instance of one class from
`std::core::relation::laws`:

```heather
class Trans<A>(R: A → A → Sort, S: A → A → Sort, T: A → A → Sort) {
    rel_chain: (x, y, z: A) → R(x, y) → S(y, z) → T(x, z),
}
```

It knows `R` and `S` and leaves `T` open. **The instance says what the two steps
give.** The rationals have `Trans<Rat>(rLe, rLt, rLt)`, so `<=` and then `<` is
`<`. The compiler has no list of relations and no order among them.

- **A type of your own.** Declare `inst fn … → Trans<Word>(Prefix, Prefix, Prefix)`
  and `Prefix(_, w)` works as a step. A relation that has `RelTransitive`,
  `Preorder` or `LinearOrder` already needs nothing more.
  If a class declares the relation's operator, as in `le as <=: K → K → Sort`,
  a step can be written with it.
- **An abstract carrier.** `PseudoOrder<A>(rel, lt, le)` supplies all the pairs
  of `≈`, `<=` and `<`, and `OrderedField` leads to its `PseudoOrder`. A
  `StrictOrder` alone has no law for `<=` next to `<=` or `<`. `calc`
  also uses a class that a theorem takes as an ordinary parameter,
  `k: OrderedField<A>(o, eq, lt, le)`.

A chain can go down as well: `a > b`, `>= c`. The elaborator writes `a > b` as
`b < a`, so `calc` sees that the ends are the other way round and joins such a
chain from its last step to its first. An equation in it is turned around, and
so is a step with a `Symmetric` relation such as `≈`.

## What is refused

```heather
theorem bad(a, b, c: Nat, h: a <= b, g: c < b): a < c {
    calc {
        a <= b := h,
        > c := g,
    }
}
```

`a <= b` and `b > c` say nothing about `a` and `c`. The error is at the second
step:

```
calc step 2 goes down and the steps before it go up
        > c := g,
        ^^^
 step 1: a <= b
 step 2: c < b
```

A step whose proof fails is reported at the proof, like anywhere else, and the
last line says which step it is:

```
error: type mismatch
        <= d := h,
                ^
expected: b <= d
   found: a <= b
in calc step 2: b <= d
```

The other refusals:

| The chain | What is said |
|---|---|
| No `Trans` instance for a pair | the two statements, and the instance that is missing |
| A step starts with another end than the one above | both ends |
| The chain proves something else than the goal | both, at the whole chain |

`a < b`, `<= c` proves `a < c`. If the goal is `a <= c`, that is refused, and
the message shows both. `calc` doesn't weaken the result, since the reader could
not see where. Say it where it happens: `<= b := le_of_lt(h)`.

## Decisions on smaller points

- **A step without a proof is refused.** Of about 1,200 steps in the library
  before K1, 18 were `refl`. Leaving out `:= Refl()` saves little, and then a
  reader can't tell a step that holds by computation from one that somebody
  forgot. A default tactic would also hide what a step costs.
- **A step under a function is `:= by rw(h)`.** The step states both ends, so
  `f(a) + c = f(b) + c := by rw(h)` finds the place. `calc` needs no form of its
  own. Along `≈` it needs `rw` along `≈`, which is `rewrite-on-any-goal`.
- **The ends may differ from the goal by computation.** The result is compared
  with the goal as any term is with its expected type. So
  `calc { 2 * t + 2 * Succ(k) = … }` proves a goal about `2 * triangle(Succ(k))`
  only if the first end computes to it.
- **`calc` is a term.** It works wherever a term does, also where no type is
  expected, as in `let h = calc { … };`. The call `calc(x, (Eq, y, p))` is gone.

## The proof term

Steps are joined from the left. Two equations give `J`, and an equation next to
`R` gives `J` with `R` in its motive. A pair with an instance gives
`inst.rel_chain(x, y, z, p, q)`. A step's proof occurs once. The kernel checks it
once, against the statement that it was elaborated for.

Each pair of relations is looked up once in a chain. A failed search remembers
goals up to renaming of their unknowns, since the way from `OrderedField` to its
order passes the same classes many times.

The first version for K1 worked differently, and this explains the budget error
in `k1-calc-step-tactics`. It inferred the type of every step's proof in the
tactic kernel, compared the ends by conversion, checked the composed proof, and
inferred the whole again to compare it with the goal. A `by ring` proof of an
equation between products is long, and it was checked four times within one
budget.

## One arithmetic for `Nat`

A chain often mixes `by ring` and `by omega`. On K1 a declaration with `by ring`
used other constants for `+`, `*`, `<=` and `<` than one with `by omega`, so the
two could not be in one proof, and a lemma proved by `ring` could not be used in
a theorem without `ring`: the error showed the same text twice. `ring` now works
on the same operations as everything else. `*` and `<=` are sealed for `omega`,
with a path to the recursive definitions, and the laws that `ring` uses are
carried along that path. An equation between two fractions computes to one about
the recursive `*`, so there `ring` carries its result back.
