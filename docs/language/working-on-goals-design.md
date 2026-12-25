# Working on goals

How a proof says what is left to prove and works on it: `apply`, goals by name, one tactic
for several goals, `rw` in any goal and along `≈`, and chains in a plain order.

Status: decided by Minus on 2026-12-23 ([what was decided](#decided)) and built on
`claude/build-notation`. The examples are in `crates/k1-cli/tests/goals.hthr`, and the refusals in
`goals.rs` beside it. The library uses `rw(h); p`. The rest of its `J`s go folder by folder.

The counts in this document come from the prototype on `claude/design-goals`, whose scripts replaced
text and checked the file. They say that a proof can be written so, and not that it reads better.

## In short

| Question | Answer |
|---|---|
| What is left after `apply f;`? | The proofs that `f` takes, that you didn't write, and that nothing in scope proves. They have the names of `f`'s parameters, in that order |
| How do I prove several of them? | Below, by name: `apply f; ?up := …; ?down := …;`. Short ones as named arguments: `f(up := …, down := …)` |
| And if one is left? | `apply f(…); rest of the block` |
| How do I put one proof of a call later? | `f(x, ?h); ?h := …;` |
| What if I leave it open? | The check prints the goal and what is in scope |
| `give`, `all_goals`, `split_all` | Don't come back. `match x { _ => t }` runs `t` in every case |
| `rw(h); p` | Changes any goal, at every place, along `=`, `≈` and `↔`. `rw(h) in p;` changes a hypothesis |
| How does `rw` know what respects `≈`? | A theorem says it, and `register rw name;` adds the theorem |
| Order tactic | It is `linarith`. Without a `+` it looks for a chain. No second name |
| `induct f(x)` | Refused for now. It comes with the work on verified programs |

What it is worth, counted in `lib/std`:

| Piece | Places today | How many the prototype could replace |
|---|---|---|
| `rw` on a goal or a hypothesis | 396 `J` with a motive written out | 303 |
| the same, for `le_respects` and its three relatives | 202 calls | 114 |
| `match x { _ => t }` | 187 theorems with one tactic in all cases | all 154 that I ran, and they work today |
| `apply f(…); rest` | 141 calls that end in a long proof | 118 |
| `f(…, .. := t)`, a tactic for all other goals of a call | 37 | 17, and it saves almost nothing |

So `rw` matters most, by a wide margin. `.. := t` was left out.

## Before and after

**Rewriting.** From Dijkstra's algorithm, as `lib/std/data/graph` had it until 2026-12-24. Setting the distance of `u` and then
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

**Goals by name.** `Patch::join`, from `integral.hthr`. `v` is below `z` or above it, and then `u`
is. Before, the four arguments of each `Bound::of_either` had a line each, and the second long proof
was inside the first. After:

```
Bound::of_either(v, z, ?below, ?above);
?below := λ vz => left(u, v, c, au, uv, vz, near);
?above := λ zv => {
    Bound::of_either(u, z, ?across, ?beyond);
    ?beyond := λ zu => right(u, v, c, zu, uv, vb, near);
    ?across := λ uz => {
        let first := left(u, z, c, au, uz, K.le_refl(z), λ w uw wz => near(w, uw, K.le_trans(wz, zv)));
        let second := right(z, v, c, K.le_refl(z), zv, vb, λ w zw wv => near(w, K.le_trans(uz, zw), wv));
        by linarith(first, second)
    };
};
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
5. `apply f(…); rest` is `f(…)` with `rest` for the one goal that is left.
6. `apply f(…); ?up := p; ?down := q;` proves each goal by its name, and then the block ends.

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

### Several goals

Without a name, `apply` doesn't choose. The same message comes when nothing follows it, so
`apply f;` is also the way to ask what `f` needs:

```
theorem t<K: OrderedField>(x, y, c: K, h: 0 < c): Bound(x, y) { apply Bound::of_either(x, y); }

error: `Bound::of_either` leaves 2 goals. Prove each of them below by its name, as in `?up := …;`
  ?up: x <= y -> |x| <= y
  ?down: y <= x -> |x| <= y
context:
  …
  h: 0 < c
```

A plain call that lacks several unrelated proofs lists them the same way. Before, it named the
first one:

```
error: `low` needs these, and nothing in scope proves them:
  ha: 0 <= a
  hb: 0 <= b
```

### Goals by name

`?name` as an argument means that its proof comes later in the block, as `?name := p;`.

- The proof stands for `?name`. So its statement, and the variables that it may use, are those of the
  place where the name is, also inside a `λ` or an arm of a `match`.
- `?name: T := p;` repeats the statement for the reader, and it is checked.
- Fills come right after the statement that has the names, in any order. A proof can have goals of its own.
- `let`, `have` and a call can have goals. When the call is the last thing in a block, the block
  ends after its last fill.
- Only proofs. A value that comes later would hide what the statement is about.

What is refused, and what it says:

| Written | Message |
|---|---|
| `K.le_trans(?low, g);` and nothing more | ``unsolved hole `?low` ``, `goal: x <= y`, and what is in scope |
| `?p := h; ?p := h;` | ``expected a goal that has no proof yet, found `p` `` |
| `?q := h;` without a `?q` above | ``expected the name of a `?goal` above in this block, found `q` `` |
| `⟨?p, ?p⟩; ?p := h;` | ``expected a name that only one goal above has, found `p` `` |
| `?p: x <= z := h;` with a wrong statement | `type mismatch`, with both |
| `⟨?n, ?p⟩; ?n := 3; …` where `n` is a number | ``only a proof can come later, and this is a `Nat`. Write the value here`` |
| `?upp := h;` after `apply f;` | `` `f` leaves no goal `?upp`. It leaves `?up` and `?down` `` |

### The trial

Nobody had written proofs this way in K1, so I first tried it on four real ones, in five versions:
`band_comm`, `Patch::join` (once with names and once with `apply` and the parameters of `of_either`),
`Deriv::mean_value` and `OrderComplete::max_exists`. All of them check. What I found:

- **It reads well when a call has two long proofs, or a long one that isn't last.** In `join` the
  short case is said first and the long one after it, and nothing ends in `})`. In `mean_value`
  the long proof is the fourth of nine arguments of `by_halves`. With the name, that call is one line.
- **For one long proof, `apply f(…); rest` is shorter.** `band_comm` with `?bits` has a name and an
  indentation that say nothing.
- **Names of one's own read better than those of the parameters.** `?below` and `?above` say which
  case it is. `?up` and `?down` say how `of_either` calls it. `apply f;` with its names is best for
  finding out what is needed.
- **The statement has to be repeated when it decides something.** In `max_exists` the set of
  `located_sup` was only found from `h: UpperBound(BelowBoth(x, y), …)`. With `?above` it is found when
  the fill says `?above: UpperBound(BelowBoth(x, y), …) := …;`. That line also helps the reader.
- **One oddity.** The proof may use names that are bound where the goal is, and not where the
  proof is: after `match h { Inl(p) => ?same, … };` the fill `?same := p;` is right. Where that is
  confusing, bind the name again: `λ p => ?same`.

A `have` says the same for a proof that is worth a statement: `have near: … := …;` and then `near`. So:
`have` when what it says is worth reading, `?name` when the call already says it.

### When a plain call is better

Nearly always. In `derivative.hthr` there is a call with seven proofs,
`recip_step(inv(x, dx), inv(y, dy), br.right(x, dx), …)`. Each is short, and the search finds
most of them. Taking them apart into goals would make seven lines of one.

- All proofs short: a plain call.
- One long one: `apply`, with the short ones as arguments.
- Several long ones: names.

### Compared with the previous toolchain

It filled goals with `on ?name := e;`, on 145 lines. About 134 of those were the proof that a recursion gets
smaller, which K1 finds by itself. The other eleven named a premise of a call. The new form has no
`on`, no filling by statement (`on _: P := e`) and no goals that are values.

I also tried goals as arms, `apply f(x) { up => …, down => … }`. It worked, and it looked like
`match` without being one.

### The price

Parameter names of theorems become something that callers write, so renaming one can break a
caller. Laws that a class states with arrows have no names. A class can give them:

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

In each case the constructor is known, so
`Refl()` computes too. I replaced the arms of 154 theorems whose cases are all alike, such
as `match a { false => Refl(), true => Refl() }`, and all 154 check. Another 33 split two or
three values, one inside the other. For those, `match (a, b, c) { _ => t }`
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

I also built `f(x, .. := by ring)`, this tactic for every goal of a call. It saved `by ring, by ring`
in 17 places and is not in the language. A theorem with side goals that a tactic always finds says so
once, for all calls: `h: 0 < n := by omega` in its parameters.

## 3. `rw`

### The rule

`rw(h); p` changes the goal along `h` and proves the new goal by `p`. `rw(h) in q; …` changes a
hypothesis: `q` is the new one from there on.

- `h` proves `a = b` or `a ≈ b`, or something whose name stands for that. `-h` goes from `b` to `a`.
- **Every** `a` becomes `b`, also under a `∀` or a `λ`.
- `h: ∀ n, f(n) = n` first settles on one `n`: the first place that is written like `f(_)`, reading from the
  outside in and from the left. Then every place with that `n` changes. `h(3)` settles it by hand. If it is written
  nowhere, the first place that is the same after a function in it is opened does.
- Several rules go one after the other: `rw(h, -g)`.
- If `a` isn't in the goal as written, `rw` looks at what the names in it stand for: first the whole
  goal, such as `Convex(d)`, and then each side of it. `rw(-len_map(xs, f))` changes `card(a) <= n`, where
  `card(a)` is `len(a.elems)`.

Changing every place means there is no counting of positions, and the result can be read off the
goal. When only one place should change, say so with a step of `calc`, or with a `have` that
states the new goal. Some of the failures below have this reason.

`rw(h); p` replaced `by rw_then(h, p)`, `by rewrite(h, p)` and `rewrite h;`. They changed one place for
each rule, and worked out what `p` proves instead of checking it. `by rw(h, g)`, which finishes an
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

The first kind is about a value and the second about a statement. The theorem can be a law of a
class, as in `register rw Order::lt_congr;`. A theorem that `rw` could never use is refused:

```
error: `Order::le_trans` can't be a rule of `rw`. One says `f(x) ≈ f(y)`, or takes a statement and proves it about other values
```

The library registers `+`, `*`, `-`, `^`, `∑`, `<`, `<=`, `|x| <= e`, `SeqConverges`, `HasIntegral` and `IsSup`,
each beside its theorem.
Hypotheses count too: with `hf: ∀ x, y: K, x ≈ y → f(x) ≈ f(y)` in scope, `rw` goes under `f`.

A function can go between types. Each part then changes along the `≈` of its own type, which the theorem says:

```
theorem Row::join_congr({ A, A': Row<m, K> }, { B, B': Row<n, K> }, h: A ≈ A', g: B ≈ B'): A.join(B) ≈ A'.join(B')
```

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

The same works for a limit: `rw(-same); h` turns the integral `u` into `v`, where `same: u ≈ v`.

### Along `↔`

`P ↔ Q` is `≈` for statements: `std::core::relation::setoid` has the `Setoid`, and names the theorems for `∧`, `∨`, `¬`, `∃` and `↔`.
What is around the place is then a value like any other, and the new goal goes back to the old one by `.mpr`.

```text
theorem either<A>(xs, ys: List<A>, P: A → Sort, h: ∀ x: A, x ∈ xs ∨ x ∈ ys → P(x)): ∀ x ∈ xs ++ ys, P(x) {
    rw(Mem::append);
    h
}
```

- `→`, `∀` and `∥…∥` have no name that a theorem could be registered for, so `rw` knows theirs.
- If the rule fits nothing outside of the binders, it is read again below each of them, and there its first place says what it is about.
  Along `=` that doesn't work, since a function that is changed at every argument isn't the same function.
- A step along `a ≈ b` goes into `a <= c ∧ c < d` by the same way: the theorem about `<=` proves the new part from the old one, and,
  with `b ≈ a`, the old part from the new one.

### Refused

```
theorem t<K: Order>(f: K → K, a, b, c: K, h: a ≈ b, p: f(b) <= c): f(a) <= c { rw(h); p }

error: rw can't change `a` to `b` in `f(a)`: no theorem says that this respects `≈`. One that does can be added with `register rw name;`
```

It names the part that it can't change, here `f(a)`, and not the whole goal. The others:

```
error: rw found no `a` in the goal
  b < c
error: rw takes proofs of `=`, `≈` and `↔`, and this proves `a < b`
error: `rw` works on a goal, and nothing here says what to prove
```

A rule about every `i` can't change what is under a binder, and the message says what does:

```
theorem t<K: Ring>(n: Nat, f, g: Nat → K, c: K, h: ∀ i: Nat, f(i) ≈ g(i), p: c ≈ ∑ i < n, g(i)): c ≈ ∑ i < n, f(i) { rw(h); p }

error: rw found no `f(_)` in the goal
  c ≈ (∑ i < n, f(i))
One is there about the variable of a binder, as in `∑ i < n, f(i)`, and `rw` can't change that. Use the theorem about what binds it, as in `apply K.sum_congr;`
```

The one about what to prove is `let q := { rw(h); p };`. Where the goal isn't known, `rw(h) in p;` is what works.

### What is for what

| You have | Use |
|---|---|
| `x ≈ y` between sums and products, from equations | `ring(h)` |
| `<`, `<=`, `≈` that follow by adding facts up | `linarith(h)` |
| several steps that a reader should see | `calc` |
| an operation or statement that isn't arithmetic: `max`, `sum`, `DijkOpt(g, s, v, c)`, `HasIntegral(…)` | `rw(h)` |

I tested the border. Of the 100 calls of `K.add_congr`, `K.le_congr` and the like in the library, `ring`
or `linarith` with the same facts replaces 10. Of the rest, 56 are in the files that `ring` itself is
built on, where it can't be used yet. So `rw` isn't a second `ring`. The style guide says:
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
add, and it used to answer `linarith endpoint mismatch, expected x < z, got 0 <= 0`.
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
relation in a struct: `fa.le_trans(x, y, z, …)`. `linarith` doesn't reach those. It could, by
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

`induct f(x) { … }` used to be accepted and meant `match` on the *value* of `f(x)`, without an
induction. It is refused now, and the message says to write `match f(x) { … }`.

## Known limits

- `rw` along `≈` doesn't go inside `∧`, `∨`, `→` and `∃`. Split the goal first. Along `=` it goes anywhere.
- `rw` along `=` in `K.inv(a, ha)` gives `K.inv(b, ha)`, where `ha` is still about `a`. The error then
  comes from `ha`. The division step changes this.
- `apply` leaves one more nested block when it is inside a call, since the rest of the *block* is the proof.
- After `match … { … }` a fill needs a `;` before it, because `}?` is the operator for errors.
- Not tried: relations other than `=` and `≈`, chains through `Trans`, `omega` with facts or with `∧` in the goal.

## Where this touches the other three designs

- **Division.** `register rw` and `register positivity` should be one mechanism that also takes class
  laws. `x⁻¹` needs `inv_congr`, and `rw` has to find its proof the way `x⁻¹` does. `positivity` stays its own
  tactic: a chain doesn't multiply.
- **Numerals, powers, sums, `|x|`.** Each operation brings its theorem for `rw`: `pow_congr`, `sum_congr`,
  `abs_congr`. `rw` sees `K.pow` and `K.sum`, so the notation doesn't matter to it. Chains don't know that `1 < 2`.
- **Method calls, functions, bundles.** `hf.add(hg := …)` should name goals like any call, so named
  arguments have to work the same after a dot. That design counts one conflict with this branch, in
  `field_call`. In a bundle the proofs are fields, and `Step { near: …, dx: … }` names them the same way.
- **Proofs from scope.** The search doesn't change. This says what happens to what it doesn't find.

## Older notes that this goes against

- `issues/goal-holes.md` filled `?name` with `on`, and also by statement, `on _: P := e`. The second was used once.
- `issues/surface-proof-automation.md` wanted `apply` for programs as much as for proofs. Here it is only for
  proofs, because goals are what the search in scope leaves. No program in `lib/std` used it.
- `docs/language/named-arguments-design.md`, §4.3 "No gaps": naming an argument while an earlier explicit one is
  missing was an error. A missing *proof* now goes to the search in scope, and becomes a goal if that finds
  nothing. A missing value is still an error. §2.1 of it already says that parameter names are for callers too.
- `docs/tactics/goal-combinators.md`: `split_all` splits whatever is finite in scope. `match (a, b) { _ => t }` says
  what is split. The library used `split_all` on 49 lines and `all_goals` on 56, mostly in tests.
- `docs/tactics/functional-induction-design.md` stays the plan for `induct`, only later.
- `issues/ring-for-any-class.md` asked for a separate tactic for a plain `Order`.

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
   - It starts with [a trial](#the-trial) on three or four real proofs.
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
