# Working on goals

How a proof says what is left to prove and works on it: `apply`, goals by name, one tactic
for several goals, `rw` in any goal and along `≈`, and chains in a plain order.

Status: decided by Minus on 2026-12-23, and being built on `claude/build-notation`. Named
goals come back, against what this design proposed. [What was decided](#decided) is at the
end, and wins where the text above it says something else. "The prototype" is the branch
`claude/design-goals`.

Every Heather program below was run on the prototype, and every message is what it printed.
The proofs marked "after" are in `crates/k1-cli/tests/goals.hthr`, and the refusals are in
`goals.rs` beside it. Where something is only an idea, the text says so. All of `lib/std`
still checks with the prototype (408 files, 16357 declarations), and no file of it changed.

## In short

| Question | Answer |
|---|---|
| What is left after `apply f;`? | The proofs that `f` takes, that you didn't write, and that nothing in scope proves. They have the names of `f`'s parameters, in that order |
| How do I prove several of them? | As named arguments: `f(up := …, down := …)`. The language has that already |
| What is `apply` for, then? | The one long proof that is left: `apply f(…); rest of the block` |
| `?name` with `on ?name := e;` | Doesn't come back. `?name` stays the way to look at a goal |
| `give`, `all_goals`, `split_all` | Don't come back. `match x { _ => t }` runs `t` in every case |
| `rw(h); p` | Changes any goal, at every place, along `=` and `≈`. `rw(h) in p;` changes a hypothesis |
| How does `rw` know what respects `≈`? | A theorem says it, and `register rw name;` adds the theorem |
| Order tactic | It is `linarith`. Without a `+` it looks for a chain. No second name |
| `induct f(x)` | Later, with the work on verified programs |

What it is worth, counted in `lib/std`:

| Piece | Places today | How many the prototype could replace |
|---|---|---|
| `rw` on a goal or a hypothesis | 396 `J` with a motive written out | 303 |
| the same, for `le_respects` and its three relatives | 202 calls | 114 |
| `match x { _ => t }` | 187 theorems with one tactic in all cases | all 154 that I ran, and they work today |
| `apply f(…); rest` | 141 calls that end in a long proof | 118 |
| `f(…, .. := t)`, a tactic for all other goals of a call | 37 | 17, and it saves almost nothing |

So `rw` comes first, by a wide margin. `.. := t` can be left out.

## Before and after

**Rewriting.** From `lib/std/data/graph/dijkstra.hthr`. Setting the distance of `u` and then
reading the one of `v` gives two cases. Today:

```
Inl(eq) => {
    let get = J(|i: Nat, q: u == i| nat_map_get(nd, i) == Some(d), nat_map_get_set_same(st.dist, u, d), eq);
    let dc = Option::some_inj(d, c, trans(Some(d), nat_map_get(nd, v), Some(c), sym(nat_map_get(nd, v), Some(d), get), h));
    J(|a: Nat, q: d == a| DijkOpt(g, s, v, a), J(|i: Nat, z: u == i| DijkOpt(g, s, i, d), opt, eq), dc)
},
Inr(ne) => st.known(v, c, trans(nat_map_get(st.dist, v), nat_map_get(nd, v), Some(c), sym(nat_map_get(nd, v), nat_map_get(st.dist, v), nat_map_get_set_other(st.dist, u, d, v, ne)), h)),
```

After:

```
Inl(eq) => {
    rw(-eq, nat_map_get_set_same(st.dist, u, d)) in h;      // h: Some(d) = Some(c)
    rw(-eq, -Option::some_inj(d, c, h));                    // the goal: DijkOpt(g, s, u, d)
    opt
},
Inr(ne) => {
    rw(nat_map_get_set_other(st.dist, u, d, v, ne)) in h;
    st.known(v, c, h)
},
```

**One long proof.** From `lib/std/data/bitvec/bits.hthr`. Seventeen proofs of that file have this
shape, and each writes both sides of its own statement again. Before and after:

```
theorem band_comm(n: Nat, x, y: BitVec(n)): band(x, y) = band(y, x) {
    ext_bit_at(n, band(x, y), band(y, x), λ i h => {
        let a := bit_at_band(n, x, y, i);
        …
        by rw(a, b, c)
    })
}
```
```
theorem band_comm(n: Nat, x, y: BitVec(n)): band(x, y) = band(y, x) {
    apply ext_bit_at;
    λ i h => {
        let a := bit_at_band(n, x, y, i);
        …
        by rw(a, b, c)
    }
}
```

**Goals by name.** `Patch::join`, from `integral.hthr`. `v` is below `z` or above it, and
then `u` is. The two short cases go where they are decided, and the long one comes last.
Before, the four arguments of each `Bound::of_either` had a line each:

```
apply Bound::of_either(v, z, up := λ vz => left(u, v, c, au, uv, vz, near));
λ zv => {
    apply Bound::of_either(u, z, down := λ zu => right(u, v, c, zu, uv, vb, near));
    λ uz => {
        let first := left(u, z, c, au, uz, K.le_refl(z), λ w uw wz => near(w, uw, K.le_trans(wz, zv)));
        let second := right(z, v, c, K.le_refl(z), zv, vb, λ w zw wv => near(w, K.le_trans(uz, zw), wv));
        by linarith(first, second)
    }
}
```

**Orders.** `Max::max_congr`, from `algebra/order.hthr`, for a class with only an order:

```
K.max_le(K.le_trans(K.le_of_same(h), K.le_max_left(y, z)), K.le_max_right(y, z)),    // before
K.max_le(by linarith(K.le_max_left(y, z)), K.le_max_right(y, z)),                    // after
```

## 1. What a call leaves

### The rule

A call can already leave out proofs, and the scope is searched for them
([the design](proofs-from-scope-design.md)). What the search doesn't find is a goal.

1. Goals are only proofs. A value that the call leaves out comes from the statement, or it
   is an error, as it is now.
2. A goal is called what `f` calls the parameter, and goals keep the order of `f`.
3. What you write wins. `f(h := p)` never looks in scope for `h`.
4. A named argument may skip the ones before it: `Order::le_trans(g := k)` leaves `h` to the
   scope. Until now that was an error.
5. `apply f(…); rest` is `f(…)` with `rest` for the one goal that is left. If two are left, or
   none, that is an error.

### One program through it

```
theorem last<K: Order>(x, y, z: K, h: x <= y, k: y <= z): x <= z {
    apply Order::le_trans(h);
    k
}
```

`le_trans({ x, y, z: K }, h: x <= y, g: y <= z): x <= z`. The statement gives `x` and `z`, and
`h` gives `y`. `g: y <= z` is missing, and the search finds `k`. So nothing is left:

```
error: nothing is left to prove after `Order::le_trans`. Leave out `apply`, and what follows it
```

`Order::le_trans(h)` is the whole proof. Without `k` in scope there is one goal, `y <= z`, and
`?a` in its place prints it with what is in scope.

### Refused

With two goals, `apply` doesn't choose. It says what they are and how to write them:

```
error: `Bound::of_either` leaves 2 goals, and `apply` is for one. Write the others as arguments: `Bound::of_either(up := …, down := …)`
    λ u v c au uv vb near => { apply Bound::of_either(v, z); ?rest }
                                     ^^^^^^^^^^^^^^^^^^^^^^
  up: v <= z -> Bound(…)
  down: z <= v -> Bound(…)
```

(The two statements are shortened here.) A plain call that lacks several unrelated proofs
now lists them all the same way. Before, it named the first one:

```
error: `low` needs these, and nothing in scope proves them:
  ha: 0 <= a
  hb: 0 <= b
```

### When a plain call is better

Nearly always. In `derivative.hthr` there is a call with seven proofs,
`recip_step(inv(x, dx), inv(y, dy), br.right(x, dx), …)`. Each is short, and the search finds
most of them. Taking them apart into goals would make seven lines of one.

- All proofs short: a plain call.
- Short ones and one long one: `apply`, with the short ones as arguments.
- Several long ones: a call with named arguments, one per line. Or `have` them first, when
  what they say is worth reading.

`apply` was used 0 times in `lib/std`. It read `apply f; give a; b`, which takes arguments by
position, and it needed every one of them. That is a second notation for a call, so `give`
goes. What is left is a way to end a call early, so that a long proof isn't indented and
doesn't end in `})`.

### Why no `?name` and `on ?name := e;`

I looked at what the previous library did with them: 145 lines `on ?name := …`. About 134 are
`?dec` and its relatives, the proof that a recursion gets smaller, which K1 finds by itself. The
other eleven name a premise of a call. `f(compatibility := …)` says the same, and there is one
place to look for it.

I also tried goals as arms, `apply f(x) { up => …, down => … }`. It worked, and it looked like
`match`. But it is a third way to write an argument, beside position and name, so I took it out.

One wart to know: `?goal` in a call whose type isn't known yet is treated like `_`. It should
always stop and print.

### The price

Parameter names of theorems become something that callers write, so renaming one can break a
caller. Laws that a class states with arrows have no names, and their goals print as `_`:

```
  _: x < ?2
  _: ?2 < z
```

A class can name them today, and then `K.tr(g := k)` works (checked with a small class):

```
lt_trans: ∀ { x, y, z: A }, (h: x < y) → (g: y < z) → x < z,
```

## 2. The same tactic for every goal

"Split, then close the easy ones" is a `match` with `_`:

```
theorem code_le(c: Color): code(c) <= 3 { match c { _ => by omega } }

theorem two_ors(a, b, c: Nat, h: a = 0 ∨ a = 1, g: b = 0 ∨ b = 1): a + b <= 2 {
    match (h, g) { _ => by omega }
}
```

The first works without the prototype. In each case the constructor is known, so
`Refl()` computes too. I replaced the arms of 154 theorems whose cases are all alike, such
as `match a { false => Refl(), true => Refl() }`, and all 154 check. Another 33 split two or
three values, one inside the other. For those the prototype adds that `match (a, b, c) { _ => t }`
splits all three. I checked that on small examples, not on the 33.

The hard cases keep their own arm, and `_` takes the rest: `match x { Cons(y, t) => …, _ => by omega }`.

### What it says when some fail

Before, the first case that failed. Now all of them, with the reason for each:

```
theorem wrong(a, b: Bool): Bool::and(a, b) = Bool::xor(a, b) { match (a, b) { _ => Refl() } }

error: `_` fails in 3 of 4 cases
  false, true
    `Refl()` proves an equality only when both sides compute to the same value
     goal: (false && true) == Bool::xor(false, true)
     left: false
    right: true
  true, false
    …
```

If one of twenty cases fails, that is the one to write an arm for.

### And for the goals of a call

I built `f(x, .. := by ring)`: this tactic for every goal that is left. `..` is what an update of
a record used to say, `v with { a = b, .. := t }`. It works, and it lists each goal that fails:

```
error: `.. :=` fails in 1 of 3 goals
  hb: 0 <= b
    linarith failed: no sum of these gives K.zero <= b
```

But `lib/std` has 37 calls with the same tactic twice or three times at the end, and what they
save is `by ring, by ring` for `.. := by ring`. A theorem with side goals that a tactic always
finds has a better way already, once for all calls: `h: 0 < n := by omega` in the parameters.
So I would leave `..` out until a theorem with many easy goals turns up.

## 3. `rw`

### The rule

`rw(h); p` changes the goal along `h` and proves the new goal by `p`. `rw(h) in q; …` changes a
hypothesis: `q` is the new one from there on.

- `h` proves `a = b` or `a ≈ b`, or something whose name stands for that. `-h` goes from `b` to `a`.
- **Every** `a` becomes `b`, also under a `∀` or a `λ`.
- `h: ∀ n, f(n) = n` first settles on one `n`: the first place that fits, reading from the
  outside in and from the left. Then every place with that `n` changes. `h(3)` settles it by hand.
- Several rules go one after the other: `rw(h, -g)`.
- If the goal is a name such as `Bound(x, e)` and `a` isn't in it as written, `rw` looks at what
  the name stands for.

Changing every place means there is no counting of positions, and the result can be read off the
goal. When only one place should change, say so with a step of `calc`, or with a `have` that
states the new goal. Some of the failures below have this reason.

`rw(h); p` replaces `by rw_then(h, p)`, which is used 57 times. That one changes one place for
each rule, and works out what `p` proves instead of checking it. `by rw(h, g)`, which finishes an
equation, stays: 146 uses.

### Along `≈`

Two reals can be `≈` without being equal, so `a ≈ b` says nothing about `P(a)` unless something says
that `P` can't tell them apart. Such theorems exist, about 190 of them, called `…_congr` or
`…_respects`:

```
theorem max_congr({ x, y, z: K }, h: x ≈ y): K.max(x, z) ≈ K.max(y, z)
theorem le_congr({ x, x2, y, y2: K }, h: x <= y, hx: x ≈ x2, hy: y ≈ y2): x2 <= y2
register rw Order::le_congr;
```

The first kind is about a value and the second about a statement. `register rw` is like
`register omega`, which has 26 uses, and `register sign` in the division design
(`docs/language/division-design.md`, on the branch `claude/design-division`).
Hypotheses count too: with `hf: ∀ x, y: K, x ≈ y → f(x) ≈ f(y)` in scope, `rw` goes under `f`.

I considered finding them by their shape alone, without `register`. Then a theorem could change what
a `rw` far away does, only by being imported. I also considered an instance of a class, such as
`Respects<K.max>`. It says the same with more words, and `sum_congr`, whose `i < n` belongs to it,
fits it badly.

### One program through it

```
theorem in_a_sum<K: Ring>(n: Nat, f: Nat → K, a, b, c: K, h: a ≈ b, p: c ≈ K.sum(n, λ i => f(i) * b)):
    c ≈ K.sum(n, λ i => f(i) * a)
{
    rw(h);
    p
}
```

1. The rule is `a ≈ b`. The goal is `c ≈ …`, so `rw` changes both sides and joins them with `trans`.
2. `c` has no `a`: `refl`.
3. `K.sum(n, λ i => f(i) * a)` has one. The registered theorem for `sum` is
   `sum_congr(n, h: ∀ i, i < n → f(i) ≈ g(i))`. Its left side fits, and `∀ i, i < n → f(i) * a ≈ ?` is left.
4. With `i` in scope, the theorem for `*` leaves `f(i) ≈ ?` and `a ≈ ?`: `refl`, and `h`.
5. The new goal is `c ≈ K.sum(n, λ i => f(i) * b)`, which is `p`.

The same works for a limit: with `register rw SeqConverges::congr;`, `rw(-same); h` turns the integral
`u` into `v`, where `same: u ≈ v`.

### Refused

```
theorem t<K: Order>(f: K → K, a, b, c: K, h: a ≈ b, p: f(b) <= c): f(a) <= c { rw(h); p }

error: rw can't change `a` to `b` in `f(a)`: no theorem says that this respects `≈`. One that does can be added with `register rw name;`
```

It names the part that it can't change, here `f(a)`, and not the whole goal. The others:

```
error: rw found no `a` in the goal
  b < c
error: rw takes proofs of `=` and `≈`, and this proves `a < b`
error: `rw` works on a goal, and nothing here says what to prove
```

The last one is `let q := { rw(h); p };`. Where the goal isn't known, `rw(h) in p;` is what works.

### What is for what

| You have | Use |
|---|---|
| `x ≈ y` between sums and products, from equations | `ring(h)` |
| `<`, `<=`, `≈` that follow by adding facts up | `linarith(h)` |
| several steps that a reader should see | `calc` |
| an operation or statement that isn't arithmetic: `max`, `sum`, `DijkOpt(g, s, v, c)`, `HasIntegral(…)` | `rw(h)` |

I tested the border. Of the 100 calls of `K.add_congr`, `K.le_congr` and the like in the library, `ring`
or `linarith` with the same facts replaces 10. Of the rest, 56 are in the files that `ring` itself is
built on, where it can't be used yet. So `rw` isn't a second `ring`. The style guide should say:
if `ring` or `linarith` proves it, use that.

### What the 396 `J` showed

I replaced each `J(motive, p, e)` by `{ rw(-e); p }`, and where that failed by a changed
hypothesis: 234 and 69 check. No person chose the places or the spelling. Of the other 93, 45
have `Refl()` or `λ p => p` for `p`. Some of these are about the path itself, as in
`path_trans(x, y, x, p, path_sym(x, y, p)) = Refl()`, and there `J` is right. Several of the others say
`Obs::fold(…)` where the goal says a function that unfolds to it. I didn't read all 93.

For `le_respects`, `lt_respects`, `rle_respects` and `rlt_respects`, 114 of 202 check. 31 of the
failures are in files that `Rat`'s own field instance needs, and 26 have no known goal.

## 4. Orders

`linarith` finds which facts to add. In a class that only has an `Order` there is nothing to
add, and before the prototype it answered `linarith endpoint mismatch, expected x < z, got 0 <= 0`.
Now it looks at the class. If it has a `+`, nothing changes. If not, it looks for a chain:

```
theorem chain({ a, b, c, d, e: K }, h: a <= b, g: b ≈ c, k: c < d, l: ¬(e < d)): a < e { by linarith }
```

1. The facts are arrows between values: `a <= b`, `b ≈ c` both ways, `c < d`, and `¬(e < d)` is `d <= e`.
2. From `a` it follows arrows until it reaches `e`. The goal is `<`, so one of them has to be `<`.
3. The proof is `le_trans`, `lt_of_le_of_lt`, `lt_of_lt_of_le` and `le_congr`, in that order of the chain.

`a ≈ c` is two chains, `a <= c` and `c <= a`. If no chain fits, a circle with a `<` in it proves
anything. `linarith(K.le_max_left(y, z))` gives it more facts, as before. Refused:

```
theorem t<K: Order>(x, y, z: K, h: x <= y, g: y <= z): x < z { by linarith }

error: linarith failed: no chain of these gives x < z
  x <= y
  y <= z
```

Two tactics would make people ask which class they are in. One name costs a small lie, since a chain
isn't arithmetic. Both are "the order tactic".

Honest about its worth: few theorems have only an `Order` today. 38 order steps go through a class at
all, in 7 files. Another 41 are in `lib/std/order`, `topology/locale` and `data/vec/sorting`, about a
relation in a struct: `fa.le_trans(x, y, z, …)`. The prototype doesn't reach those. It could, by
asking for an instance of `Trans`, as `calc` does. That is an idea and not tried.

Steps about `Nat`, `Int` and `Rat` are far more: 672. There `omega` and `linarith` exist, and I tried them on
a sample. `omega` proves 155 of 473 chains of `Nat` and `Int` steps, and `linarith` 28 of 170 chains
of `Rat`. Most failures lack a fact that comes from a lemma. `omega(h, g)` with facts, like
`linarith(h, g)`, would help more here than an order tactic. Today it says `omega takes no arguments`.

## 5. `induct f(x)`

It gives one goal for each branch of the function `f`, instead of repeating its tests. The previous
library used it on 81 lines. 17 of them, in 7 files, are not tests, and those are about loops and
compiled code.

In `lib/std` now, a rough search finds 157 recursive functions that test something they compute, and 82
theorems that mention one and seem to repeat a test. That is worth having. It isn't worth having now:

- With `match x { … with (ih) => … }` and `rw`, most of those proofs are short.
- It pays off for loops, and how programs are verified in K1 is being designed. `induct` should be
  built for that and not guessed at now.

One thing to fix soon: `induct f(x) { … }` is accepted today and means `match` on the *value* of
`f(x)`, without an induction. It should be refused.

## What I tried, and what I didn't

Built, with tests, on the branch:

- `apply f(…); rest`, `f(…, .. := t)`, and named arguments that skip earlier ones, also for laws of a class.
- `rw(h); p` and `rw(h) in p;` along `=` and `≈`, and `register rw`.
- Chains in `linarith`.
- `_` that reports every case, and that splits every value of `match (a, b)`.
- A message that lists all unrelated proofs that a call lacks.

Tried and taken out: goals as arms of `apply`.

Not tried: `rw` inside `∧`, `∨` and `∃` along `≈` (it is refused today: split the goal first), relations other
than `=` and `≈`, chains through `Trans`, `omega` with facts or with `∧` in the goal, and a person
converting a whole file. The counts come from scripts that replace text and check the file. They
say that a proof can be written so, and not that it reads better.

Known faults of the prototype:

- `register` doesn't take laws of a class. `K.lt_congr` has to be stated once more as a theorem. The
  division design found the same. It should take them.
- A rule under a binder can't mention the bound variable: `h: ∀ i, f(i) ≈ g(i)` doesn't change
  `λ i => f(i)`. Use `apply K.sum_congr;`.
- `rw` along `=` in `K.inv(a, ha)` gives `K.inv(b, ha)`, where `ha` is about `a`. The message then comes from
  `p`, and it should come from `rw`. Along `≈`, a theorem `inv_congr` needs a proof that `b` is
  apart from zero, and `rw` doesn't yet look for it in scope.
- `apply` leaves one more nested block when it is inside a call, since the rest of the *block* is the proof.
- The formatter keeps the new forms as written. The printer that some tests use doesn't know them.

Tests run: the parser, elaborator and module crates (477 pass), `goals`, `diagnostics` and `front_door`
of the command line. The full suite wasn't run.

`cargo run --release -q -p heather-syntax-v2 --example goal_shapes -- lib/std` prints most of the counts.

## Where this touches the other three designs

- **Division.** `register rw` and `register sign` should be one mechanism that also takes class
  laws. `x⁻¹` needs `inv_congr`, and `rw` has to find its proof the way `x⁻¹` does. `sign` stays its own
  tactic: a chain doesn't multiply.
- **Numerals, powers, sums, `|x|`.** Each operation brings its theorem for `rw`: `pow_congr`, `sum_congr`,
  `abs_congr`. `rw` sees `K.pow` and `K.sum`, so the notation doesn't matter to it. Chains don't know that `1 < 2`.
- **Method calls, functions, bundles.** `hf.add(hg := …)` should name goals like any call, so named
  arguments have to work the same after a dot. That design counts one conflict with this branch, in
  `field_call`. In a bundle the proofs are fields, and `Step { near: …, dx: … }` names them the same way.
- **Proofs from scope.** The search doesn't change. This says what happens to what it doesn't find.

## Older notes that this goes against

- `issues/goal-holes.md` made `?name` with `on` the centre, and said that filling by statement, `on _: P := e`,
  is a feature. It was used once.
- `issues/surface-proof-automation.md` wanted `apply` for programs as much as for proofs. Here it is only for
  proofs, because goals are what the search in scope leaves. No program in `lib/std` used it.
- `docs/language/named-arguments-design.md`, §4.3 "No gaps": naming an argument while an earlier explicit one is
  missing was an error. A missing *proof* now goes to the search in scope, and becomes a goal if that finds
  nothing. A missing value is still an error. §2.1 of it already says that parameter names are for callers too.
- `docs/tactics/goal-combinators.md`: `split_all` splits whatever is finite in scope. `match (a, b) { _ => t }` says
  what is split. The library used `split_all` on 49 lines and `all_goals` on 56, mostly in tests.
- `docs/tactics/functional-induction-design.md` stays the plan for `induct`, only later.
- `issues/ring-for-any-class.md` asks for a separate tactic for a plain `Order`.

## Order of work

1. **`rw(h); p` and `rw(h) in p;` along `=`.** 303 places, nothing else needed. `rw_then` goes with it.
2. **`_` that reports every case, and `match (a, b) { _ => t }`.** Small, and helps at once.
3. **`apply` for one goal, named arguments that skip, and the list of what is missing.** `give` goes.
4. **`linarith` in a plain order.** Small.
5. **`rw` along `≈`**, together with class laws in `register`, which division needs too. After it, the
   proof in `x⁻¹`.
6. **`omega(h, g)`**, and `∧` in its goal.
7. Convert the library, file by file, after the other branches have landed.
8. **`induct f(x)`**, with the design for verified programs.

Before 1 to 5 go to master, the full suite has to run, and `scripts/perf ab master` for the new
search in `rw`.

## Decided

By Minus, 2026-12-23.

1. **Named goals come back.** `?name` in a call means that the proof comes later in the block:

   ```
   Bound::of_either(v, z, ?below, ?above);
   ?below := λ vz => left(u, v, c, au, uv, vz, near);
   ?above := λ zv => { … };
   ```

   - The statement and the context of a goal, with the variables bound around it, come from
     where it is used. The statement can be repeated for the reader:
     `?below: v <= z → … := …;`.
   - As long as a goal isn't filled, the check prints it with what is in scope, as `?goal` does.
   - `apply f;` leaves goals named after the parameters of `f`, and they are filled the same way.
   - It is for proofs only. A `?name` that is never used, or is filled twice, is an error.
   - There is no `on`, and `give` goes.
   - It starts with a trial on three or four real proofs.
2. **`apply f(…); rest` for the one goal that is left**, and named arguments for short proofs.
3. **Laws in a class can name their proofs**: `(h: x < y) → (g: y < z) → x < z`.
4. **No `f(x, .. := by ring)`.**
5. **`rw(h) in p;`** makes `p` the new statement from there on.
6. **`rw` changes every place**, and `calc` is for changing one.
7. **`register rw name;`** for theorems about `≈`. It is one mechanism with
   `register positivity name;`, and both take laws of a class.
8. **One name, `linarith`, also in a plain order.**
9. **`induct f(x)` waits for the design of verified programs.** Until then, `induct f(x)` that
   only matches on the value is refused.
