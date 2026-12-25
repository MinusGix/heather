# Heather proof guide: syntax and tactics

## K1 authoring

Start with [Getting started](../book/src/getting-started.md) and the files in
[examples/first-steps](../examples/first-steps). Put `import std::num;` in a
file for arithmetic and check it from the repository root:

```sh
target/release/heather check --deny-axioms examples/first-steps/sums.hthr
```

- `test gcd(1071, 462) = 21;` is a theorem without a name, for a value that a definition should have. Nobody can use or import it, and a change to it makes no other file check again.
  Heather computes both sides, and both parts of an `∧`. Anything else, as `3 < 4` or `x ∈ xs`, is `by decide`. If it fails, the message has both values and the place where they differ.
  It can have variables and a proof, `test (x: u8): x ⊕ x = 0 { by bv_decide }`, and statements in braces that lead up to the claim, `test { let mut p := start(); p.move(3); p.x = 3 }`
  ([examples](../crates/k1-cli/tests/tests.hthr)).
- `Refl()` proves an equality whose sides compute to the same value, such as
  `3 * 5 = 15`, also for large numbers. `mul(a, b)` is the same as `a * b`.
  `a * b = b * a` doesn't compute. Use `by ring`. `by compute` proves the same as `Refl()`, and
  can be the default of a parameter: `h: n % 2 = 0 := by compute`.
- `by omega` proves linear Nat arithmetic from the hypotheses in scope, and `P ∧ Q` if it proves both.
  If the numbers in scope can't be, it proves any goal: `_ + 3 => by omega` in a case that can't happen.
- `by ring` proves polynomial identities on `Nat` and in any `CommRing`, with numbers of any
  size and powers such as `(a + b) ^ 3`. `f(n)` can be an unknown, and `by ring(h, g)` uses
  the equations `h` and `g`: from `h: a * x ≈ 1` it proves `b * a * x ≈ b`, and
  `sums.hthr` uses the claim for `k`. If it fails, it says by how much
  the sides differ. The rings and ordered fields in `std::algebra::field` are such classes.
  An instance of `RingExpr::Reads` (`NatExpr::Reads` for ℕ) teaches it an operation of your own,
  as in `crates/k1-cli/tests/ring.hthr`. `linarith` and `positivity` read terms the same way.
- `by abel` proves that two sums are the same up to order and brackets, for types that only
  have a commutative `+`, such as multisets and matrices (an `AddCommMonoid`).
- `by name` works for any theorem or hypothesis: `by Law::comm`, `by swap(h)`, `by swap::<Nat>`. It means
  what `name` means without `by`: what is left out is found in the goal, in scope or by the default of the
  parameter. So a tactic can be a theorem that needs the answer of a function.
  [`by_name.hthr`](../crates/k1-cli/tests/by_name.hthr) has a small one for `++` and one for rings:

  ```heather
  theorem lists<A>({ xs: List<List<A>> }, { x, y: List<A> }, inst a: Reads<A>(xs, x), inst b: Reads<A>(xs, y),
      h: OrSay(pieces(a.e) = pieces(b.e), differ(xs, pieces(a.e), pieces(b.e))) := by compute): x = y
  ```

  `Reads` is a class of that file, with data `e` and a proof that `e` means `x`. One instance says how `x ++ y`
  is read, and `reads_piece` makes the unknowns: whatever no instance reads goes into the list `xs`.
  A theorem about `x ≈ y` in any ring also proves `a = b` in `Int`: the ring is found from the type of `a`.
- `OrSay(P, why)` in `std::tactic::say` is `P`. If a call lacks a proof of it, the message is `why`, worked out for
  that call. With `h: OrSay(n % 2 = 0, (n, " has to be even")) := by compute`, `half(7)` says
  "`half` refuses this: 7 has to be even".
- `by linarith` proves `<`, `<=`, `≈` or a contradiction in any `OrderedRing`, such as
  the fields above, when it follows by adding up what is known. It takes whole
  multiples, and it uses every hypothesis and `have` in scope, also through `∧`,
  `¬(x < y)` and names such as `Bound(x, e)`, which it also proves. It doesn't multiply facts, so give it
  the products: `by linarith(K.square_nonneg(x - y))` proves
  `x * y + x * y <= x * x + y * y`. If it fails, it lists the facts it had.
  In a class with only an `Order` it looks for a chain of facts, as in `a <= b`, `b ≈ c`, `c < d`.
- `by positivity` proves `0 < x`, `0 <= x`, `x < 0`, `x <= 0` and `x < 0 ∨ 0 < x` from how `x` is
  made, such as `0 < e / (c + 1)` from `0 < e` and `0 <= c`. `linarith` sees a product as one unknown,
  and `positivity` never adds two facts. `register positivity name;` teaches it a theorem about
  your own function.
- `2 * x`, `x ^ 2`, `∑ i < n, f(i)`, `∏ i <= n, f(i)` and `|x| <= e` work in every class that has them.
  In the body of `∑ i < n` and `∏ i < n`, `i < n` is known, so `∑ i < len(xs), xs[i]` and `∑ k < n, A[i, k] * B[k, j]` find the proofs that they need. For that, the sum takes
  its terms as `(i: ℕ) → i < n → K`, and `∑ i < n, f(i)` is `K.sum(n, λ i _ => f(i))`. In a theorem such as `K.sum_congr(n, λ i low => …)`, `low` proves `i < n`.
  `A * B` for two types, `Aᵀ` and `A[i, j]` are there for a library that declares them, as
  `fn Matrix::mul as *<…>(…)` (`crates/k1-cli/tests/matrices.hthr`).
  A numeral takes its type from the other operand or from what is expected, and an exponent is always
  a `Nat`. Where only numbers are written and a class is in scope, say which: `(0: K) < 2`.
  `|x| <= e` means `-e <= x ∧ x <= e`, and `|x|` alone has no meaning. Exclusive or is `⊕`.
  See [the design](language/class-notation-design.md).
- `x⁻¹` and `x / y` work in an `OrderedField`. The proof that the number isn't zero is found by
  `positivity`, from what is in scope: `d / (1 - c)` with `h: c < 1`. Where that fails, the message
  says which part it knows too little about. A hypothesis has to come before the `⁻¹` that needs it.
  `K.inv(x, h)` takes a proof of your own. See [the design](language/division-design.md).
- `m + 1` is a pattern for `Succ(m)`, and `m + 2` for `Succ(Succ(m))`. As an expression, `m + 1` is still
  a sum, and the goal in that arm shows `Succ(m)`. `ℕ` can be written for `Nat`,
  `ℤ` for `Int`, `ℚ` for `Rat` and `ℝ` for `CReal`. The last three are declared with the types, as `struct Rat as ℚ { … }`.
- `h.symm` turns `h: a = b` into `b = a`, and `h.trans(g)` joins two proofs, where the second begins as the
  first ends. Both work for `=`, `≈` and `↔`, `h.symm` for `≠`, and otherwise for the relations that a `calc` can
  turn or join: from `h: a < b` and `g: b <= c`, `h.trans(g)` proves `a < c`. For more than two steps write a `calc`.
  Like other theorems that take nothing more, `h.symm` has no `()`.
- Where `b = a` is expected, `h: a = b` is enough, if both sides are known at that point. Only a whole equation
  is turned, and not one inside of what is expected. `rw(h)` keeps its direction, and `rw(-h)` goes backwards.
  In `same_sound(_, _, h)` the expected equation says first what each `_` is, so there write `same_sound(_, _, h).symm`.
- After `have h: P := …;` the name `h` stands for some proof of `P`, and nothing sees
  which one. The proof is checked once, however often `h` is used. That matters most where
  a value contains it, as in `K.inv(c + 1, Inr(pos))`. `let` keeps the value, and each use
  is a copy of it, so take `let` for numbers and functions and `have` for proofs.
  `have h := lemma(…);` needs no type, since the lemma says it, and `have ⟨x, h⟩ := lemma(…);`
  is the same for an `∃`. With `let ⟨x, h⟩`, the whole call is there once for each part, and
  again in their types. An arm of a `match` changes what a `have` says and not what a `let` says.
- `let (a, b) := f(x);` in a proof names the parts of a pair or another record: `a` is `f(x).fst`, so what is
  proved about one is proved about the other. If the goal should say `(a, b)` where it says `f(x)`, take
  `match f(x) { (a, b) => … }`.
- The parts of a tuple can have names: `(out: a, errors: b)` has the type `(out: Text, errors: Text)`, and `t.out` takes
  a part. `let (out: o, errors: e) := t`, `let (errors: e, ..) := t` and `let (o, e) := t` take it apart. A result type is
  written the same way: `fn split(xs: List<A>) → (left: List<A>, right: List<A>)`. Underneath it is the pair `(a, b)`, so a
  tuple without names can stand for it, `t.fst` works, and nothing is declared. Two types with the same parts under
  different names don't fit. In a theorem about something that changes,
  `let was := (out: out.text, errors: errors.text);` keeps what was there before
  ([named.hthr](../crates/k1-cli/tests/named.hthr)). One gap: `(x: A, y: B) → C` is a function with two arguments, so one
  that takes such a tuple is `((x: A, y: B)) → C`.
- `namespace Bound<K: OrderedRing>({ d: K → Sort }) { … }` puts these parameters in
  front of every `fn` and `theorem` inside. `section<…>(…) { … }` does it without a name.
- `f(_, _, h)` finds each `_` from `h`, from left to right. If the result then doesn't fit the goal, the goal says what
  they are, and `h` is checked against that. So with `h: x = y`, `le_of_eq(_, _, h)` proves `x <= y` and `y <= x`.
- A theorem's name can stand where a `∀` is expected, also when calls leave out some
  of its arguments: `instance Trans<K>(K.lt, K.le, K.lt) { rel_chain := K.lt_of_lt_of_le }`.
- `⟨a, b, c⟩` builds a value of the one constructor its type has, such as `∃` or
  `∧`, and `let ⟨x, hx, hy⟩ := h;` takes one apart. What is left over for the last
  field builds that field, so `∃ x: Nat, P(x) ∧ Q(x)` takes three values. `(a, b)`
  is for plain pairs.
- A `λ` can take its parameters apart in the same way: `λ ⟨x, hx, hy⟩ => ⟨x, hy, hx⟩` proves
  `(∃ x: Nat, P(x) ∧ Q(x)) → ∃ x: Nat, Q(x) ∧ P(x)`, and `map(ps, λ (a, b) => a + b)` adds up pairs.
  The pattern has to fit every value. What has several cases needs a `match`, and the message
  names a case that is left. `λ n (a, b) => …` has two parameters, and `λ Some(x) => …` one.
- `∀ x, y: Nat, P(x, y)` and `∃ x, y: Nat, P(x, y)` bind several names of one type.
- `by decide` computes the answer of a question without variables, such as `7 < 100 ∧ ¬([1, 2] = [1, 3])`. It
  uses the test that `if` uses, and says whether the claim is false or has no test.
- `by bv_decide` proves claims about words of a known size and about single bits:
  arithmetic, masks, shifts, slices, carries, signed and unsigned comparisons. It uses
  the hypotheses in scope and shows values for a false claim. Put
  `import std::tactic::bv_decide;` in the file. It multiplies only by constants. See
  [what it reads and what it costs](tactics/bv-decide-design.md).
- `by ground(facts, functions, …)` evaluates, rewrites with the facts, splits on what
  computations wait for, and leaves numbers to `omega`. List the functions that it may
  unfold and the lemmas that it needs, also `P(x) ↔ Q(x)` to say `Q` for each `P`. A function with `decreases` is
  replaced by what its equation `f_eq` says, in each call that is written, and the calls inside of that stay. It finds what
  an `∃` in the goal speaks of, if the facts say it, so don't take `∃` and `∧` apart to put them together in another
  order. If it fails, it shows the case that is left. Put
  `import std::tactic::ground;` in the file. See
  [how it works and what it can't do](tactics/ground-design.md).
- `by read` proves `Native(f)`: it finds code for an ordinary function `f`, with the proof that the code computes
  it. Import `native::native` and `native::forms`. Their helpers are under `Native::`, so your own
  names stay free. See
  [what it reads and what it refuses](native/compiler-design.md#7-reading-a-function).
- `rule theorem name(…): left == right { … }` is a theorem that the compiler also uses: it may compute `right` in place of `left`.
  Import `native::native`, `native::forms` and `native::optimize::rules`. See [examples](../lib/native/examples/rules.hthr) and
  [which theorems can be rules](native/compiler-design.md#rules).
- `rw(h); p` changes `a` to `b` everywhere in the goal, where `h: a = b` or `h: a ≈ b`, and `p`
  proves what is left. `rw(-h)` goes from `b` to `a`, and `rw(h, g)` does one after the other.
  A rule with variables, as `h: ∀ n: ℕ, f(n) = n`, takes the first place that is written like that, and changes all with the same `n`.
  `rw(h) in p;` changes the hypothesis `p`. Along `≈` it goes through whatever a theorem says
  respects `≈`: `+`, `*`, `-`, `^`, `∑`, `<`, `<=`, `|x| <= e`, `SeqConverges` and others. Add your own with
  `register rw name;`. The parts can have other types than the whole, each with its own `≈`, as in `f(a, c)` with
  `f: A → B → A`. If `ring` or `linarith` proves the goal, use that.
- `rw(h)` also goes along `h: P ↔ Q`, at any place inside of `∧`, `∨`, `¬`, `→`, `↔`, `∀`, `∃` and `∥…∥`. So
  `rw(Mem::append);` turns `x ∈ xs ++ ys` into `x ∈ xs ∨ x ∈ ys`, also in `∀ x ∈ xs ++ ys, P(x)`: along `↔` a place can be about
  the variable of a `∀` or `∃`. A file that imports little needs `import std::core::relation::setoid;`.
- `rw(f); p` with the name of a function puts what `f` does in the place of its calls, and
  `rw(f, Condition::taken(h))` then takes the branch that `h` decides. If `f` calls itself, a call
  changes only when the value it goes down on has a known form, as in `f(Succ(n))`, and the calls
  inside stay calls of `f`. A function with `decreases` changes by its equation `f_eq`.
- `by rw(h, k)` proves an equation with equations, and `x ≈ y` if both sides are the same after the
  steps, as `(A * B) * C ≈ A * (B * C)` by `rw(Matrix::mul_assoc)`. Proofs in bars go along, so
  `entry(i, p) = entry(j, q)` is `by rw(h)` with `h: i = j`. What a type is called doesn't
  matter: a fact about `Byte` also rewrites `Bits(8)`.
- `apply f(…); rest` ends the call early, and `rest` proves the one thing it still needs. If it needs
  more, prove them by name: `apply f; ?up := …; ?down := …;`. The names are those of the parameters.
  `apply f;` alone prints what `f` needs. A proof that you write counts, also if `f` has a default for it.
  A value is left in the same way if neither the goal nor a proof says what it is. So `apply Some; rest` is
  `Some(rest)`, in functions too, and `e?` and `return` in `rest` leave the whole function. That is for a `rest` with
  several ends. For one line, `Some(n + 1)` reads better.
- `if h: _ { … } else { … }` is about the next test that the goal takes, so a proof doesn't repeat a test of the program.
  In each branch, `h` says it, and the goal has taken its step. If the test is inside of a function, `rw(f);` first.
- If `f` ends in `Q(t)` for a `Q` that it takes, as an induction does, `apply` finds `t` in the goal, and `Q` is the
  goal for any value in its place. So `t` can be a term, as in `apply Nat::rule(n = len(xs) / 2);`. If the goal says
  nothing about `t`, or has several, the message says so.
- `f(x, ?long); ?long := …;` puts a proof after the call that uses it. The proof sees what is in scope
  at the call. `?long: T := …;` also says what it proves.
- `match x { _ => by omega }` runs the same proof in every case, and `match (a, b) { _ => … }` in every
  combination. If some fail, the message lists them.
- `calc { a = b := p, <= c := by omega, }` chains statements. A step takes any
  proof, and the next one continues from its right end. `=`, `≈`, `<=` and `<`
  mix, and so does your own relation, `Prefix(_, c) := q`, once it has an
  instance of `Trans` from `std::core::relation::laws`. Along `>=` and `>` a
  chain goes down. See [what it joins and what it refuses](tactics/calc-design.md).
- `?goal` prints what is left to prove and the hypotheses in scope. A proof can have
  several, `⟨?one, ?two⟩`, and each is printed, next to every other error. Goals and
  errors show terms the way you write them (`s.a`, `if`, `match`, `s with { … }`,
  `"Hi"`), and nothing is computed first, so a goal can be pasted into a `have`.
  Four things you may meet there:
  - `…` stands for a part that was left out because the term is long.
  - `n✝` is a variable whose name a later `n` hides. You can't write it. Rename one.
  - `Nil<Nat>` or `@f(…)` shows an argument you normally leave out, because the
    text around it doesn't say what it is.
  - `?3` is something the elaborator still has to find.
- `match` on an argument is induction. Call the theorem on the smaller value. A part
  of a part is smaller too: `[a, b, ..rest]` may recurse on `rest`.
- In an arm of `match x { … }`, `x` is what the arm says it is, in the goal and in everything in scope
  that mentions it. With `h: 0 < n`, the first arm of `match n { 0 => …, k + 1 => … }` has `h: 0 < 0`.
  `match f(n) { true => …, false => … }` does the same for `f(n)`, as far as it is written that way. Four
  rules go with it:
  - `match h: f(n) { … }` gives each arm `h: f(n) = true` or `h: f(n) = false`. Use it for a lemma that
    asks for the equation. A fact in scope says `true` already, and takes `h` too. `if let h: Some(x) = o { … } else { … }`
    has `h: o = None` in the `else`.
  - A call in the goal that computes by the value takes its step: in the `true` arm of `match p(k)`,
    `count(Succ(k), p)` is `count(k, p) + 1`. The same goes for `if`, so
    `theorem le_max(a, b: ℕ): a <= max(a, b) { if h: a <= b { h } else { by omega } }` needs no lemma about
    `max`. A lemma that says what the call does finds nothing to rewrite afterwards. Leave it out.
  - What an arm knows holds for every type in it: if two types don't fit, both take these steps and are
    compared again. So a fact that comes later fits as well. With `fn place(s, b: ℕ) → ℕ { if b = s { 0 } else { b + 1 } }`,
    `h(first): a < place(s, b)` proves the goal `a < b + 1` in the `else` of `if first: b = s { … }`, and the other way round.
  - With `k + 1 with (ih)`, `ih` takes the facts about `n` as arguments: `ih(by omega)`. A call of the
    theorem itself, `t(k, by omega)`, reads better.
- `generalizing (acc)` after the value is only for `with (ih)`, and for something that doesn't mention the
  value, so that `ih` holds for any `acc`. For a fact about the value it does nothing.
- In a function, an arm of `match t` that uses `with (ih)` can't name `t`: `ih` was made with the `t` from outside, so
  `_ => t` wouldn't mean the value at this point. Call the function itself, `one(u) => f(u)`, or write `let whole := t;`
  before the `match` if you mean the outer one. With `generalizing` or a fact about `t` in scope, `t` is the value at this point.
- `P ∧ Q`, `P ∨ Q` and `P ↔ Q` are `And<P, Q>`, `Or<P, Q>` and `Iff<P, Q>`. With
  `h: P ↔ Q`, `h.mp` goes from left to right and `h.mpr` back. `&&` and `||` are
  for `Bool`.
- Arms that the type rules out aren't needed, such as a constructor for 8-bit registers
  when the value is a 16-bit one.
- `match (a, b) { (red, y) => …, (_, blue) => …, other => … }` tests several
  values, first match first. A last arm may name what is left. The first value
  that an arm tests is the one recursion goes down on.
- `C(size := s, ..)` matches fields by name, in any order. `..` stands for all fields that
  aren't written. Patterns without a name come first.
- In braces the name of a field is also its variable: `C { size, .. }` is `C(size := size, ..)`. For a
  structure `P`, write `P { a, b := x }` in a `match`, or `let { a, .. } := p;`.
- Two types may share a constructor name. Then write `Size::b8`, or plain `b8`
  where the expected type says which one is meant, as in patterns.
- `let x <- action; …` uses the `bind` of the action's own type, such as
  `Parser::bind`, unless the enclosing namespace declares one.
- `f((<- a), (<- b))` runs the actions `a` and `b`, in that order, before the
  statement, match arm or lambda body around it, and passes their results.
  `<- a;` runs an action for its effect only.
- `map(|x| x.name, people)` needs no annotation: a lambda waits for the other
  arguments and the expected type to say what `x` is. `_` as an argument is
  filled in the same way, as in `VCons(_, 7, rest)`.
- `record Regs extends User as user { … }` keeps a `user` field. `r.rip`,
  `r with { rip = v }` and `Regs { rip: v, … }` reach through it. An instance of a
  class gives the fields of its parents the same way. If a parent has an instance already,
  leave all of its fields out: `Field { inv: …, mul_inv: …, one_ne_zero: … }` finds the ring.
- With `<K: OrderedField>`, `K.le_of_close(h)` is the theorem `OrderedField::le_of_close`,
  written like the laws of the class.
- With `hf: Deriv(d, f, p)`, `hf.add(hg)` is `Deriv::add(hf, hg)`, also when `Deriv` only stands
  for a `∀` or an `∧`. The value before the dot fills the first parameter that is about `Deriv`.
  Leave `()` out when there is nothing in it: `hf.neg`.
- A function that is called has its `()`, `xs.len()`, and a proof or a field has none. `heather check` refuses it where it is
  otherwise: "`len` is a function: write `xs.len()`". `fn origin → Point` has no `()` in its declaration, so `origin` is
  how to use it.
- `∀ i < n, P(i)` is `∀ i: ℕ, i < n → P(i)`, and `∃ i < n, P(i)` is `∃ i: ℕ, i < n ∧ P(i)`, or `∃ i: ℕ, ∃ inside: i < n, P(i)` if `P(i)` uses the proof: the same terms, so a proof is `λ i inside => …` or `⟨i, inside, h⟩`. `<=` and
  `∈` work too, as in `∀ x ∈ xs, P(x)`. The variable has the type of its bound, or of what is in the set. `P(i)` knows that `i` is inside, so `∀ i < len(xs), xs[i] = 0` and
  `∃ i < len(xs), xs[i] = 0` find the proof for `xs[i]`. Where the proof is an argument, `_` finds it: `∀ i < n, f(i, _) = g(i, _)`. Goals show all of this as it is written.
- Where a proposition is expected, a test says that it is true: `h: g.edge(a, b)` is `h: g.edge(a, b) = true`, the same term, so `rw(h)` and `ground` work as before. Goals show it
  without `= true` too. The signs there are `∧`, `∨` and `¬`. `&&`, `||` and `!` are for tests, and refused in a statement.
- `A × B` is the type of the pair `(a, b)`, and `A × B × C` is `A × (B × C)`, as `(a, b, c)` is `(a, (b, c))`. It binds more tightly than `→` and `=`. `Pair<A, B>` is the same type, and
  goals show `A × B`.
- A parameter can have a symbol: with `op as ⋄: A → A → A`, `x ⋄ y` is `op(x, y)` in this declaration, and goals print it so. `⋄` binds
  like `+`. A parameter can also have an operator that classes have, for the type of its values: `rel as ≈: A → A → Sort` or `add as +: A → A → A`.
  It works for a theorem, a function, a class, a type and a namespace. In an editor, type `\op`.
- `↑x` is the same number in a larger type: `i + ↑n` for `i: ℤ` and `n: ℕ`. The place says which type, and where none does one writes it:
  `(↑n: ℚ)`. It goes from ℕ to every type with numerals of any size, so also to `Mod(n)`, and to `K` in a class, where it is `K.of_nat(n)`. It also goes from ℤ to
  ℚ, ℝ, `Dyadic` and every ring, from ℚ to ℝ, and from a word to a longer word. It never loses anything, except that `Mod(n)` counts in a circle. So for
  `ℕ → u64` one writes the function that one means. A number needs none: `2 * i`. `↑` binds more tightly than `^`: `↑a ^ k = ↑(a ^ k)`. A function to a larger type declares itself a
  step, as `fn ofInt as ↑(n: ℤ) → ℚ` does. In an editor, type `\up`.
- `a ∈ s`, `a ∉ s`, `s ∪ t`, `s ∩ t`, `s ∖ t` and `s ⊆ t` are calls of the functions that the type of `s` declares for them, such as
  `fn has as ∈(s: FinSet<A>, a: A) → Bool`. So `a ∈ s` is `s.has(a)`: a test in a program, and in a statement that it is true. `rw`, `ground` and theorems see the call. `∩` and `∖`
  bind tighter than `∪`. For a list, `x ∈ xs` is `Mem(x, xs)` from `std::data::list::annotate`. In an editor that uses `heather lsp`, type `\in`, `\cup`, `\cap`, `\setminus` or `\subseteq`.
- `∑ x ∈ s, f(x)` is `s.sum(λ x => f(x))`, for every type that has a `sum`, and `∏ x ∈ s, f(x)` is `s.prod(…)`.
- `f(a = b)` gives the parameter `a` the value `b`. For the statement that they are equal, write `f((a = b))`. After more than a name it can only be an equation, as in `f(a + 1 = b)`.
- `[1, 2]` is a list, and a set where a set is expected: in `let s: Set<ℕ> := [1, 2];`, as an argument, in `Some([1, 2])`, in an arm of a `match`,
  and beside another set, as in `s ∪ [1, 2]` and `[1] + m`. An
  instance of `Operator::FromList<Set<A>, A>` says how the type is made from a list. Goals show `[1, 2]`, or `([1, 2]: Set<ℕ>)` where nothing else says the type. Where nothing says which is meant, as in
  `[1, 2] ⊆ [1]`, write `([1, 2]: Set<ℕ>)`.
- In the same way `[1, 2, 3]` is an array `[Int; 3]` or a `Vector<Int, 3>`, and `[[1, 2], [3, 4]]` a `Matrix<Int, 2, 2>`, where one is expected. The length has to fit: `[1, 2]` for an `[Int; 3]` is refused, with
  both numbers. For `[0, ..xs]` or an unknown `n`, `omega` proves it from what is in scope. A type of your own says with `fits` in its instance of `Operator::FromList` what it asks of the list.
  Beside a matrix, write the type: `A * ([5, 6]: Vector<Int, 2>)`.
- `d ∣ n` says that `d` divides `n`, on `ℕ`, `Int` and any type with an instance of `Divisibility`. The sign is
  U+2223, not the `|` of the keyboard. In an editor that uses `heather lsp`, type `\dvd`. It binds like `=` and `<`:
  `d ∣ a + b` is `d ∣ (a + b)`. On `ℕ` it computes, so `7 ∣ 1001 { Refl() }` checks and
  `if d ∣ n { … }` works. `omega` reads it for a known `d`, and proves `2 ∣ n → 3 ∣ n → 6 ∣ n`
  if the file imports `std::num::facts`.
- `λ => e` is a function whose argument is `Unit`, short for `λ(_: Unit) => e`. For another argument that isn't used,
  write `λ _ => e`.
- `f * g`, `c * f`, `-f`, `f ^ 2` and `g ∘ f` are functions if `f` and `g` are: `f * g` is
  `λ x => f(x) * g(x)`, the same term. Goals show such a function as `f * g`.
- A proof that is in scope can be left out: `K.sub_pos` instead of `K.sub_pos(h)`, or
  `_` for one argument. If two hypotheses say different things and the choice shows later, it is
  an error that names both. A function takes the oldest proof of a statement, and wants the
  proof of an `∃` written. Data is never searched for.
- `∥P∥` is `P` with its proof hidden: any two proofs of it are the same. A function that needs a proof takes it in
  this form, as in `entry(k: ℕ, inside: ∥k < n∥)`. Then `entry(k, p)` and `entry(k, q)` are one term, for a
  statement and for every tactic, and `rw` with `i = j` takes the proof along. A proof `h: k < n` can be given as it
  is. `omega` and `ground` read `∥k < n∥` and prove it, and it does where `k < n` is wanted, since that can be tested.
  `h.left` works on `h: ∥P ∧ Q∥` as well, and is a proof of `∥P∥`. Goals show such a proof as `_`. Take it in bars
  in a theorem about `entry(k, h)` too: then `_` finds it at each use.
- `theorem f(n, d: Nat, pos: 0 < d := by omega)` runs `omega` at each call that leaves
  `pos` out, if nothing in scope proves it.
- `class Order<A: Setoid> { … }` is a class that needs another one. `<K: Order>`
  brings the `Setoid` along, and `class OrderedRing<A> extends CommRing<A>, Order<A>`
  gives `Order` the one from the ring. A law about only numbers needs a type,
  `(0: A) < 1`, or it is about `Nat`.
- With `instance Has<U>`, `U.get(u)` and `u.get` are the operation of the class, and `U.same(u)` its law,
  as with `A.get(a)` for `<A: Has>`. A theorem `Has::twice<A: Has>` is `U.twice(u)`. After the dot of a value, what `U` has
  itself comes first. If two classes with an instance at `U` have a `get`, it is an error that names both. Goals
  show the operation in the same way.
- `match h {}` proves anything from `h: Empty`.
- State lemmas about words for any size `n`, and use them at 64, unless
  `by bv_decide` proves them there. With `n` left open,
  terms are compared as written. At 64, two words that differ are unfolded bit by
  bit, and `by rw(…)` can run out of steps.
- `"Hi"` is a `String` and `'é'` a `Char`, with `import std::text::string;`. `b"Hi\n"` is a list of
  bytes, `List<BitVec(8)>`, and `b'H'` one byte, with `import std::data::bitvec::core;`.
- `f"cat: {name}: {why}\n"` is a text with values in it, with `import std::text::show;` (`std::world` has it too).
  In braces stands any expression on one line, and `{{` is a brace. It means its parts joined,
  `b"cat: " ++ name ++ b": " ++ why.text ++ b"\n"`, so `Refl()` and `by ground` see through it, and goals print it
  like this again. Two of them one after the other are one text `by ground(append_assoc)`.
  `{n.hex(8)}` is a number with a width: such things are ordinary functions. What a value looks like says
  `instance Show<Color> { shown := λ c => … }`, or `generate show(Color);`, which writes it as in a program:
  `Circle(3)`, `Point { x: 1, y: 2 }` ([examples](../crates/k1-cli/tests/format.hthr)).
- `generate decidable_eq(Color);` after a type of your own makes `a == b`, `if a = b` and `by decide` work for its
  values ([examples](../crates/k1-cli/tests/equality.hthr)). A field can have any type that is compared like this. If the type has parameters, a function that compares its values asks for `<A: DecEq>`.
- `out: &mut impl Write` takes anything that can be written to. It means the same as `<W: Write>(out: &mut W)`, and each `impl` is a type of its own. Write the name where you need it: for two parameters of one type, for the result, or for `W.write(w, t)`.
  It stands in the types of the parameters of a `fn` or `theorem`, also inside of another type, as in `List<impl Show>` ([examples](../crates/k1-cli/tests/opaque.hthr)).
- A function that tests `x < y` on a type that can be any says so: `fn larger<A: Order + Decidable(<)>(x, y: A) → A { if x < y { y } else { x } }`.
  `Decidable(R)` says that `R(x, y)` can be tested for all `x` and `y`. It works for every relation: `Decidable(<=)`, `Decidable(=)`, `Decidable(≈)`, `Decidable(∣)`, or one of your own, and is there for a type
  as soon as it has an `inst fn T::test({ x, y: T }) → Decide<R(x, y)>`. `Compare` is short for an order with all its tests. Without the bound the message says what to add, and the editor adds it.
  An operator in parentheses is a function: `foldr(xs, (+), 0)`. As the only argument it needs no more of them, `Decidable(<)` ([examples](../crates/k1-cli/tests/decidable.hthr)).
- `designation & := Class::method;` lets an operator work on your own types. It
  accepts `+ - * / % & | ^ << >> < <= ! && ||` and a few more.

### Lending with `&mut`

```heather
struct App { log: Nat, out: Nat }

fn bump(x: &mut Nat) { x = x + 1; }
fn next(x: &mut Nat) → Nat { let old = x; x = x + 1; old }

fn both(app: &mut App) → Nat {
    bump(&mut app.log);
    next(&mut app.out)
}

theorem both_bumps(app: App): let was = app.log; let _ = both(&mut app); app.log == was + 1 { Refl() }
```

- A function with `x: &mut A` is an ordinary function that takes an `A`. It returns its answer, and then the new value of each
  lent parameter: `next : Nat → Nat × Nat`. With two of them it is `B × A1 × A2`. If the result is `Unit` or left out, only the new
  values come back: `bump : Nat → Nat`. `Pair` needs `import std::core;`.
- `f(&mut x)` puts the new value into `x`, and stands for the answer. One can lend a `let mut`, a `&mut` or `mut` parameter, a field of one, or
  a field of a field. Several places in one call must not overlap.
- A call without any `&mut` is the plain function: `next(3) == (3, 4)`. Goals show calls this way, and you can write them back like that.
- A method with `self: &mut T` lends what stands before the dot: `app.note()`. `T::note(x)` is the plain function.
- A class field can lend too: `class Write<W> { write: &mut W → Text → Unit }`. Its type is `W → Text → W`, so an instance is still
  `Write { write := λ w t => … }`, which gives back the new `w`. With `W: Write`, one calls `w.write(t)`, and with
  `instance Write<Text>` also `text.write(b"Hello")` for `text: &mut Text`.
- It works in `if`, `match`, `while` and `for`, and with recursion of both kinds. A value from a branch that lends needs its type:
  `let r: Nat = if b { next(&mut x) } else { 0 };`.
- **Theorems use the same step.** Statements can stand before the claim, as above. They may change the theorem's parameters, and the claim is about the values at the
  end. Name an old value first. The goal has only the claim, with everything put in. An assignment needs braces:
  `theorem t(n: Nat): { n = n + 1; … } { proof }`.
- The calls in a statement run before the rest of it, from left to right. So `x + next(&mut x)` is refused. Name `x` first.
- A lambda can't take or change what is lent. Pass the value, and return the new one.
- `xs[i]` can't be lent. Copy the element, lend the copy, and put it back.

[lending.hthr](../crates/k1-cli/tests/lending.hthr) has each of these with what it computes.

### Leaving early

`import std::core;` is enough for all of these. [leave.hthr](../crates/k1-cli/tests/leave.hthr) has each with what it computes.

- `e?` takes the value out of an `Option` or a `Result`, or leaves the function with the `None` or the `Err`:

  ```heather
  fn one(disk: &mut Disk, name: ℕ, out: &mut List<ℕ>) → Result<ℕ, ℕ> {
      let mut file := disk.open(name)?;
      let copied := copy(&mut file, &mut out);
      disk.close(file);
      copied
  }
  ```

  The success is written out, `Ok(x)`. A missing value becomes an error with `o.ok_or(e)?`, and an error another one with `r.map_err(f)?`.
- `return e;` leaves the function, also as an arm: `None => return Err(e),`. In a loop, `break;` ends it and `continue;` goes on with the next round.
- What was changed through `&mut` stays changed.
- `e?` has to run whenever its statement does. In the right side of `&&`, in one branch of a value or in a `λ`, name the value first.
- `if let Err(why) := f(x) { … }` looks at an error without leaving.
- `let x <- o; …` is `Option::bind(o, λ x => …)`, and the same for `Result` and each type with a `bind`. It is for a block that is one expression:
  no `&mut` and no loop can stand after it. For `Option` and `Result`, write `?`.
- **In proofs,** a function without a loop is the `match` that one would write by hand, so `Refl()`, `rw(f)` and `match` see through it.

### Recursion with a measure, and loops

[recursion.hthr](../examples/first-steps/recursion.hthr) and
[loops.hthr](../examples/first-steps/loops.hthr) have each of these as a checked proof.

- `fn f(…) → T decreases m { … }` may call itself wherever `m` goes down. `omega` finds
  that from the hypotheses in scope, and each arm of an `if`, `&&`, `||`, `!` or `match`
  knows how its test came out. `decreases m` is needed only if no simple number goes down.
  These are tried: a part of a parameter, a parameter that is a number, the length of a
  list, the size of a value, the distance of two numbers, their sum, and two numbers compared
  from left to right. The message for a recursion that isn't accepted names what was tried.
  A theorem can call itself in the same way.
- `decreases (a, b)` compares from left to right: `a` gets smaller, or it stays the same and
  `b` does. More than two parts work too. This needs `import std::core;`, and so does the next one.
- `decreases x` takes a value of any type with an instance of `Descent`
  (`lib/std/core/relation/descent.hthr`), which has an order and the proof that nothing gets
  smaller forever. `WellFounded::via(ends, f)` is that proof for "`f(x)` gets smaller", and
  `Or<A, B>` goes from every `Inr` to any `Inl`. For a work list, where one entry leaves any number
  of smaller ones, write `decreases Work::mk(todo)` with `import std::data::list::work;`.
  Where `omega` can't show that a call goes down, put the proof before it with
  `have h := Work::next(…);`. [descent.hthr](../crates/k1-cli/tests/descent.hthr) has one of each.
- The name of a function never means another one in its own body: `BitVec::mul` calls the one
  for numbers as `std::num::nat::mul`.
- Functions that call each other stand next to each other, and so do theorems that use each
  other. No word says so. Each function has its own equation. If the functions are on types of
  one `mutual` block, a `match` has the arms of its own type:

  ```heather
  fn even(n: Nat) → Bool { match n { Zero => true, Succ(k) => odd(k) } }
  fn odd(n: Nat) → Bool { match n { Zero => false, Succ(k) => even(k) } }
  theorem next(n: Nat): even(Succ(n)) = odd(n) { Refl() }
  ```

  `Refl()` proves `next` because every call is on a part of the parameter, or on a part of a
  part. Functions that go by a number, or that write `decreases`, compute only for known
  values such as `even(4)`. For the others, `even_eq(Succ(n))` is the step.
  [together_parts.hthr](../crates/k1-cli/tests/together_parts.hthr) has an example of each
  form, and [together.hthr](../crates/k1-cli/tests/together.hthr) a small parser.
- `f_eq(args)` proves that a call equals the body. After it, `Condition::taken(h)` and
  `Condition::skipped(h)` pick the side of an `if` whose test holds or fails:
  `chain(f_eq(i, s), Condition::taken(h))`. `Refl()` can take a step only while the measure
  is a known number.
- `while` and `for` need `import std::core;`. The first loop in `f` is the
  definition `f::loop`, the next is `f::loop2`, counted from the top of the source. If a
  loop uses parameters of `f` or other locals from outside, it takes them as arguments:
  `f::loop(n)`. So does its equation, before the variables.
- The state of a loop is a tuple of the variables that its body assigns, in the order of
  their declarations, and the parts have their names: `now.total`, and in a type `(i: u64, total: ℕ)`. Of two variables with
  the same name the later one has it. One variable is the state by itself. A `for` puts the round's number, or the rest of
  the list, in front: `(i, state)`. An `if` or a `match` that assigns several variables gives the same tuple.
- **What the program needs, a loop finds.** In `while lo < hi { let m := (lo + hi) / 2; … xs[m] … }` each round keeps `hi <= len(xs)`,
  and nobody has to write that. If `omega` can't show something in a function with a loop, Heather compares the variables with their start values
  and with what the tests in the loop compare, and keeps the claims that the program needs. A `?goal` in the loop shows them. `omega` knows them
  after the loop, and in `?round` and `?end` of a proof. A message says `It would follow if each round of the loop kept …` if a round breaks one.
  What your theorem needs, say in its own claim: the program could stop needing it. Only `<=` and `<` between a variable and something that stays the same
  is found, also `i <= max(from, n)` for a loop that starts at any `from`. For the length of a list that you write to, use `Buffer(A, n)`.
- `f::loop_eq(i, total)` says what one round does, for any values of the variables:
  `Loop::run(f::loop, (i, total))` is a choice between the next round and the result.
  Use it as you use `f_eq`, usually in an induction.
- A proof about a loop often needs no induction. `Loop::keeps` ([loop.hthr](../lib/std/loop.hthr)) takes the loop and
  a claim that every round keeps. `import std::word;` brings it, or `import std::loop;`:

  ```heather
  theorem move_all(n: Nat): move(n) == n {
      rw(move);                                                     // now the loop is in the goal
      apply Loop::keeps(move::loop, λ now => now.fst + now.snd == n);
      ?round := λ now more same => by omega;
      ?end := λ now stop same => by omega;
  }
  ```

  | Loop | The claim is about | `round` gets, before the claim |
  |---|---|---|
  | `for x in xs` | `λ done now`: the elements that are done, and the variables | `done x now` |
  | `for i in n` | `λ i now`: the number of the round, and the variables | `i now h`, with `h: i < n` |
  | `for i in w`, with a word `w` | `λ i now`: the same, with a number `i` | `i now h`, with a word `i` |
  | `while` | `λ now`: the variables | `now h`, where `h` is the test |

  `start` says that the claim holds before the first round, and `end` that it gives the goal, with the result of the loop
  as a variable. For an `if` in the round, `if less: _ { … } else { … }` takes the test from the goal
  ([plain_search](../examples/loops-sketch/plain_search.hthr)). For a `while`, `end` gets the state, that the test fails, and the claim. `by ground` tries both if you
  leave them out. With two loops, `?end` of the first is where the second is proved, in the order of the program
  ([checksum](../examples/loops-sketch/checksum.hthr)). `_` for the loop takes the first one that runs.

  As a term it also needs the variables before the first round, and what you want of the result:
  `Loop::keeps(move::loop, λ now => …, (n, 0), Q = λ now => now.snd == n, round = …, end = …)`.
- `Loop::reads` is for a list whose elements stand for something that changes on the way, as the names of files do. Its
  claim is about what was read. `Loop::each_same` says that a value that no round changes is the same at the end, and
  `Loop::each_rule` is about the rest of the list in place of the elements that are done.
- For a loop that adds up `value(k)`, `Loop::sum_rule` in `std::linear::program` takes the terms of the sum. For two loops that write a matrix with
  `out[i, j] := …`, `Matrix::fill_rule` there takes the matrix, and that each value is its entry.
- A loop with `return` or `e?` in it gives `Stay(state)` or `Leave(result)`, and the function matches on that. With `break` alone it gives the state.
  In `f::loop_eq` the round stands in `Leaving::then(round, λ next => …)`, which computes once the round is known, so
  `if h: x = c { … } else { … }` or a `match` takes the step. The rules have `until` in their names, `Loop::repeat_until_rule`,
  `Loop::count_until_rule`, `Loop::count_by_until_rule` and `Loop::each_until_rule`. They take one more thing, `Q`: what is true of the result, however the loop ends.
- In a loop without `decreases`, the elaborator takes the distance from the test: `i < n`, `i <= n`,
  `i != n`, or one of the parts of an `&&` or `||`. If it doesn't go down, write
  `while test decreases m { … }`. `m` can be a word, and so can the `m` of a function.
- `Loop::repeat_unique` proves from `f_eq` that a function whose recursive calls all come
  last equals a loop.

### Machine words

`import std::word;` brings what a program on words needs. [words.hthr](../crates/k1-cli/tests/words.hthr)
has each of these with what it computes, and [lib/native/examples](../lib/native/examples) has programs that
`by read` turns into code.

```heather
fn memchr(xs: List<u8>, c: u8, n: u64, fits: n.toNat() <= len(xs)) → u64 {
    let mut i = 0;
    while i < n && xs[i] != c { i := i + 1; }
    i
}
```

- `u8`, `u16`, `u32` and `u64` are names for `BitVec(8)` and so on. `x.toNat()` is the number that a word holds.
- `+ - * / %`, `-x`, `& | ⊕`, `<<`, `>>` and the comparisons work on words, without signs. `x + y` *is*
  `BitVec::add(x, y)`, so theorems about one are about the other. Arithmetic wraps, `x / 0` is the largest word, and
  `x % 0` is `x`. The count of a shift can be a number or a word.
- **A number takes the type that is expected**, also inside `Some(0)`, `[1, ..xs]` or `[1, 2]`. In `x + 1` it is the
  type of `x`. After `let mut i = 0`, the first use of `i` that needs another type decides. With nothing to tell, it
  is a `Nat`. A number that doesn't fit is an error, and never cut off. In a call inside another generic call, write the
  type, as in `f(g((1: u8)))` ([issue](../issues/number-in-a-nested-generic-call-k1.md)).
- Nothing is converted silently. `x + n` with a word and a `Nat` is a type error. Write `x.toNat() + n`.
- **`xs[i]`** takes a number or a word, reads, and with `xs[i] := v;` writes. `omega` finds that `i` is in range from
  the tests around it and the hypotheses. If it can't, the error shows values for which it isn't: `counterexample to
  i.toNat() < len(xs)`. In `a && xs[i] == 0`, the second part knows that `a` holds.
  Which proof it finds makes no difference: `xs[i]` in a program and `xs[i]` in a theorem about it are one term. Any
  function has this if it takes its proof in bars, as `at(xs, i, h: ∥i < len(xs)∥)` does.
- `omega` knows how words count: that `i < n` keeps `i + 1` from wrapping, what `/`, `%`, `&` and shifts bound, and that
  words with the same number are equal. It also uses what you proved before with `have h: i.toNat() < len(xs) := …;`.
- `for i in n` counts from 0 to a number or a word. In the body it knows `i < n`. `for x in xs` goes over a list,
  and `for x in &mut from` over what something still gives, such as the lines of a file
  ([std::core::source](../lib/std/core/source.hthr)).
- `Buffer(A, n)` is a list with room for `n` elements. Use it for a list that a loop writes to: the bound of `out[i]` is
  `i < n` in every round, whatever was stored before.
- `[A; n]`, short for `Array<A, n>`, is a list of exactly `n` items ([array.hthr](../lib/std/data/vec/array.hthr)).
  `Array::of([2, 3, 5])` makes one. It has `v[i]`, `v[i] := x`, `v.put(i, x)`, `v.push(x)` and `v.rev()`, and `v.value`
  is the list. No call takes the length, since the type says it. `v.cast()` turns a `[A; n + 2]` into a `[A; 2 + n]`.

**Your own type** gets these from an instance of a class in [operators.hthr](../lib/std/num/operators.hthr), such as
`Operator::Add`, `Operator::Literal`, `Operator::Index`, `Operator::Position` for a type that counts something, and
`Operator::Count` for `for`. The term is what the instance says, with no sign of the class. An operator without one is
an error that names the class.

A file uses its own instances and those of the modules that it imports, directly or through others, unless they are `priv`.
If instances of two modules fit and don't compute to the same, it is an error that names both, and
[one that the file declares itself](../crates/k1-modules/README.md#names) settles it.

An instance can need others, also one for each value: `inst rest: ∀ n: ℕ, Costs(next(n), b)`. The search sees through names, and it
finds what an instance tells, such as `b`. So a class can work something out about a program from its parts, and prove it at the same time.
[instances.hthr](../crates/k1-cli/tests/instances.hthr) counts the steps of a machine like this, and
[reader.hthr](../lib/std/parse/reader.hthr) finds which texts a parser reads.

**To teach `omega` a fact** about a function of yours, prove a theorem and write `register omega name;`. If its conclusion is
about `f(x)`, `omega` uses it wherever `f(…)` occurs in the goal or a hypothesis. A last assumption between numbers can also say when. It is
proved first, and the theorem is left out if it doesn't hold. [facts.hthr](../lib/std/data/bitvec/facts.hthr)
has those for words, and [sresize.hthr](../lib/std/data/bitvec/sresize.hthr) those for their signs.

[num.hthr](../lib/std/num.hthr) has more small proofs. See the
[CLI guide](../crates/k1-cli/README.md) for the commands and
[Names](../crates/k1-modules/README.md#names) for imports that share names.
