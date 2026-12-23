# Heather proof guide: syntax and tactics

## K1 authoring

Start with [Getting started](../book/src/getting-started.md) and the files in
[examples/first-steps](../examples/first-steps). Put `import std::num;` in a
file for arithmetic and check it from the repository root:

```sh
target/release/heather check --deny-axioms examples/first-steps/sums.hthr
```

- `Refl()` proves an equality whose sides compute to the same value. Nat `*`
  does not compute this way. Use `by ring`.
- `by omega` proves linear Nat arithmetic from the hypotheses in scope.
- `by ring` proves polynomial identities. For `=` it takes no arguments and does
  not accept function applications such as `f(n)` as unknowns. State the identity
  for a variable and apply it, as `sums.hthr` does.
- `by ring` also proves `a ≈ b` in any `CommRing`. There
  `f(n)` can be an unknown, and `by ring(h, g)` uses the equations `h` and `g`:
  from `h: a * x ≈ 1` it proves `b * a * x ≈ b`. If it fails, it says by how much
  the sides differ. The rings and ordered fields in `std::algebra::field` are such classes.
- `by linarith` proves `<`, `<=`, `≈` or a contradiction in any `OrderedRing`, such as
  the fields above, when it follows by adding up what is known. It takes whole
  multiples, and it uses every hypothesis and `have` in scope, also through `∧`,
  `¬(x < y)` and names such as `Bound(x, e)`, which it also proves. It doesn't multiply facts, so give it
  the products: `by linarith(K.square_nonneg(x - y))` proves
  `x * y + x * y <= x * x + y * y`. If it fails, it lists the facts it had.
  In a class with only an `Order` it looks for a chain of facts, as in `a <= b`, `b ≈ c`, `c < d`.
- `2 * x`, `x ^ 2`, `∑ i < n, f(i)`, `∏ i <= n, f(i)` and `|x| <= e` work in every class that has them.
  A numeral takes its type from the other operand or from what is expected, and an exponent is always
  a `Nat`. Where only numbers are written and a class is in scope, say which: `(0: K) < 2`.
  `|x| <= e` means `-e <= x ∧ x <= e`, and `|x|` alone has no meaning. Exclusive or is `⊕`.
  See [the design](language/class-notation-design.md).
- `m + 1` is a pattern for `Succ(m)`, and `m + 2` for `Succ(Succ(m))`. As an expression, `m + 1` is still
  a sum, and the goal in that arm shows `Succ(m)`. `ℕ` can be written for `Nat`.
- After `have h: P := …;` the name `h` stands for some proof of `P`, and nothing sees
  which one. The proof is checked once, however often `h` is used. That matters most where
  a value contains it, as in `K.inv(c + 1, Inr(pos))`. `let` keeps the value, and each use
  is a copy of it, so take `let` for numbers and functions and `have` for proofs.
  `have ⟨x, h⟩ := lemma(…);` does this for an `∃`. With
  `let ⟨x, h⟩`, the whole call is there once for each part, and again in their types.
- `namespace Bound<K: OrderedRing>({ d: K → Sort }) { … }` puts these parameters in
  front of every `fn` and `theorem` inside. `section<…>(…) { … }` does it without a name.
- A theorem's name can stand where a `∀` is expected, also when calls leave out some
  of its arguments: `instance Trans<K>(K.lt, K.le, K.lt) { rel_chain := K.lt_of_lt_of_le }`.
- `⟨a, b, c⟩` builds a value of the one constructor its type has, such as `∃` or
  `∧`, and `let ⟨x, hx, hy⟩ := h;` takes one apart. What is left over for the last
  field builds that field, so `∃ x: Nat, P(x) ∧ Q(x)` takes three values. `(a, b)`
  is for plain pairs.
- `∀ x, y: Nat, P(x, y)` and `∃ x, y: Nat, P(x, y)` bind several names of one type.
- `by bv_decide` proves claims about words of a known size and about single bits:
  arithmetic, masks, shifts, slices, carries, signed and unsigned comparisons. It uses
  the hypotheses in scope and shows values for a false claim. Put
  `import std::tactic::bv_decide;` in the file. It multiplies only by constants. See
  [what it reads and what it costs](tactics/bv-decide-design.md).
- `by ground(facts, functions, …)` evaluates, rewrites with the facts, splits on what
  computations wait for, and leaves numbers to `omega`. List the functions that it may
  unfold and the lemmas that it needs. If it fails, it shows the case that is left. Put
  `import std::tactic::ground;` in the file. See
  [how it works and what it can't do](tactics/ground-design.md).
- `by read` proves `Native(f)`: it finds code for an ordinary function `f`, with the proof that the code computes
  it. Import `native::native` and `native::forms`. Their helpers are under `Native::`, so your own
  names stay free. See
  [what it reads and what it refuses](native/compiler-design.md#7-reading-a-function).
- `rw(h); p` changes `a` to `b` everywhere in the goal, where `h: a = b` or `h: a ≈ b`, and `p`
  proves what is left. `rw(-h)` goes from `b` to `a`, and `rw(h, g)` does one after the other.
  `rw(h) in p;` changes the hypothesis `p`. Along `≈` it goes through whatever a theorem says
  respects `≈`: `+`, `*`, `-`, `^`, `∑`, `<`, `<=`, `|x| <= e`, `SeqConverges` and others. Add your own with
  `register rw name;`. If `ring` or `linarith` proves the goal, use that.
- `by rw(h, k)` proves an equation with equations. What a type is called doesn't matter: a fact
  about `Byte` also rewrites `Bits(8)`.
- `apply f(…); rest` ends the call early, and `rest` proves the one thing it still needs. If it needs
  more, prove them by name: `apply f; ?up := …; ?down := …;`. The names are those of the parameters.
  `apply f;` alone prints what `f` needs.
- `f(x, ?long); ?long := …;` puts a proof after the call that uses it. The proof sees what is in scope
  at the call. `?long: T := …;` also says what it proves.
- `match x { _ => by omega }` runs the same proof in every case, and `match (a, b) { _ => … }` in every
  combination. If some fail, the message lists them.
- `calc { a = b := p, <= c := by omega, }` chains statements. A step takes any
  proof, and the next one continues from its right end. `=`, `≈`, `<=` and `<`
  mix, and so does your own relation, `Prefix(_, c) := q`, once it has an
  instance of `Trans` from `std::core::relation::laws`. Along `>=` and `>` a
  chain goes down. See [what it joins and what it refuses](tactics/calc-design.md).
- `?goal` prints what is left to prove and the hypotheses in scope. Goals and
  errors show terms the way you write them (`s.a`, `if`, `match`, `s with { … }`,
  `"Hi"`), and nothing is computed first, so a goal can be pasted into a `have`.
  Four things you may meet there:
  - `…` stands for a part that was left out because the term is long.
  - `n✝` is a variable whose name a later `n` hides. You can't write it. Rename one.
  - `Nil<Nat>` or `@f(…)` shows an argument you normally leave out, because the
    text around it doesn't say what it is.
  - `?3` is something the elaborator still has to find.
- `match` on an argument is induction. Call the theorem on the smaller value. A part
  of a part is smaller too: `Cons(a, Cons(b, rest))` may recurse on `rest`.
- `P ∧ Q`, `P ∨ Q` and `P ↔ Q` are `And<P, Q>`, `Or<P, Q>` and `Iff<P, Q>`. With
  `h: P ↔ Q`, `h.mp` goes from left to right and `h.mpr` back. `&&` and `||` are
  for `Bool`.
- Arms that the type rules out aren't needed, such as a constructor for 8-bit registers
  when the value is a 16-bit one.
- `match (a, b) { (red, y) => …, (_, blue) => …, other => … }` tests several
  values, first match first. A last arm may name what is left. The first value
  that an arm tests is the one recursion goes down on.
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
  class gives the fields of its parents the same way.
- With `<K: OrderedField>`, `K.half_pos(h)` is the theorem `OrderedField::half_pos`,
  written like the laws of the class.
- A proof that is in scope can be left out: `K.half_pos` instead of `K.half_pos(h)`, or
  `_` for one argument. If two hypotheses fit and the choice shows later, it is an error
  that names both. Data is never searched for.
- `theorem f(n, d: Nat, pos: 0 < d := by omega)` runs `omega` at each call that leaves
  `pos` out, if nothing in scope proves it.
- `class Order<A: Setoid> { … }` is a class that needs another one. `<K: Order>`
  brings the `Setoid` along, and `class OrderedRing<A> extends CommRing<A>, Order<A>`
  gives `Order` the one from the ring. A law about only numbers needs a type,
  `(0: A) < 1`, or it is about `Nat`.
- `match h {}` proves anything from `h: Empty`.
- State lemmas about words for any size `n`, and use them at 64, unless
  `by bv_decide` proves them there. With `n` left open,
  terms are compared as written. At 64, two words that differ are unfolded bit by
  bit, and `by rw(…)` can run out of steps.
- `"Hi"` is a `String` and `'é'` a `Char`, with `import std::text::string;`. `b"Hi\n"` is a list of
  bytes, `List<BitVec(8)>`, and `b'H'` one byte, with `import std::data::bitvec::core;`.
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
  lent parameter: `next : Nat → Pair<Nat, Nat>`. With two of them it is `Pair<B, Pair<A1, A2>>`. If the result is `Unit` or left out, only the new
  values come back: `bump : Nat → Nat`. `Pair` needs `import std::core;`.
- `f(&mut x)` puts the new value into `x`, and stands for the answer. One can lend a `let mut`, a `&mut` or `mut` parameter, a field of one, or
  a field of a field. Several places in one call must not overlap.
- A call without any `&mut` is the plain function: `next(3) == (3, 4)`. Goals show calls this way, and you can write them back like that.
- A method with `self: &mut T` lends what stands before the dot: `app.note()`. `T::note(x)` is the plain function.
- A class field can lend too: `class Write<W> { write: &mut W → Text → Unit }`. Its type is `W → Text → W`, so an instance is still
  `Write::mk(|w, t| …)`. With `W: Write`, one calls `w.write(t)`.
- It works in `if`, `match`, `while` and `for`, and with recursion of both kinds. A value from a branch that lends needs its type:
  `let r: Nat = if b { next(&mut x) } else { 0 };`.
- **Theorems use the same step.** Statements can stand before the claim, as above. They may change the theorem's parameters, and the claim is about the values at the
  end. Name an old value first. The goal has only the claim, with everything put in. An assignment needs braces:
  `theorem t(n: Nat): { n = n + 1; … } { proof }`.
- The calls in a statement run before the rest of it, from left to right. So `x + next(&mut x)` is refused. Name `x` first.
- A lambda can't take or change what is lent. Pass the value, and return the new one.
- `xs[i]` can't be lent. Copy the element, lend the copy, and put it back.

[lending.hthr](../crates/k1-cli/tests/lending.hthr) has each of these with what it computes.

### Recursion with a measure, and loops

[recursion.hthr](../examples/first-steps/recursion.hthr) and
[loops.hthr](../examples/first-steps/loops.hthr) have each of these as a checked proof.

- `fn f(…) → T decreases m { … }` may call itself wherever `m` goes down. `omega` finds
  that from the hypotheses in scope, and each arm of an `if`, `&&`, `||`, `!` or `match`
  knows how its test came out.
- `f_eq(args)` proves that a call equals the body. After it, `Condition::taken(h)` and
  `Condition::skipped(h)` pick the side of an `if` whose test holds or fails:
  `chain(f_eq(i, s), Condition::taken(h))`. `Refl()` can take a step only while the measure
  is a known number.
- `while` and `for` need `import std::core;`. The first loop in `f` is the
  definition `f::loop`, the next is `f::loop2`, counted from the top of the source. If a
  loop uses parameters of `f` or other locals from outside, it takes them as arguments:
  `f::loop(n)`. So does its equation, before the variables.
- The state of a loop is a tuple of the variables that its body assigns, in the order of
  their declarations. One variable is the state by itself. A `for` puts the round's
  number, or the rest of the list, in front: `(i, state)`.
- `f::loop_eq(i, total)` says what one round does, for any values of the variables:
  `Loop::run(f::loop, (i, total))` is a choice between the next round and the result.
  Use it as you use `f_eq`, usually in an induction.
- An invariant often needs no induction. The rules take the loop and `Refl()`, then what holds
  before each round, with proofs that a round keeps it and that it holds at the start:

  | Loop | Rule | The invariant is about |
  |---|---|---|
  | `while` | `Loop::repeat_rule` | the state. It also takes what to conclude, and why it follows once the test fails |
  | `for i in n` | `Loop::count_rule` | the number of the round and the state. It holds for `n` at the end |
  | `for i in w`, with a word `w` | `Loop::count_by_rule` | the same: a number, which the word holds |
  | `for x in xs` | `Loop::each_rule` | the rest of the list and the state. It holds for `Nil` at the end |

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
- `+ - * / %`, `-x`, `& | ^`, `<<`, `>>` and the comparisons work on words, without signs. `x + y` *is*
  `BitVec::add(x, y)`, so theorems about one are about the other. Arithmetic wraps, `x / 0` is the largest word, and
  `x % 0` is `x`. The count of a shift can be a number or a word.
- **A number takes the type that is expected**, also inside `Some(0)`, `Cons(1, xs)` or `[1, 2]`. In `x + 1` it is the
  type of `x`. After `let mut i = 0`, the first use of `i` that needs another type decides. With nothing to tell, it
  is a `Nat`. A number that doesn't fit is an error, and never cut off. In a call inside another generic call, write the
  type, as in `f(g((1: u8)))` ([issue](../issues/number-in-a-nested-generic-call-k1.md)).
- Nothing is converted silently. `x + n` with a word and a `Nat` is a type error. Write `x.toNat() + n`.
- **`xs[i]`** takes a number or a word, reads, and with `xs[i] := v;` writes. `omega` finds that `i` is in range from
  the tests around it and the hypotheses. If it can't, the error shows values for which it isn't: `counterexample to
  i.toNat() < len(xs)`. In `a && xs[i] == 0`, the second part knows that `a` holds.
- `omega` knows how words count: that `i < n` keeps `i + 1` from wrapping, what `/`, `%`, `&` and shifts bound, and that
  words with the same number are equal. It also uses what you proved before with `have h: i.toNat() < len(xs) := …;`.
- `for i in n` counts from 0 to a number or a word. In the body it knows `i < n`. `for x in xs` goes over a list.
- `Buffer(A, n)` is a list with room for `n` elements. Use it for a list that a loop writes to: the bound of `out[i]` is
  `i < n` in every round, whatever was stored before.

**Your own type** gets these from an instance of a class in [operators.hthr](../lib/std/num/operators.hthr), such as
`Operator::Add`, `Operator::Literal`, `Operator::Index`, `Operator::Position` for a type that counts something, and
`Operator::Count` for `for`. The term is what the instance says, with no sign of the class. An operator without one is
an error that names the class.

**To teach `omega` a fact** about a function of yours, prove a theorem and write `register omega name;`. If its conclusion is
about `f(x)`, `omega` uses it wherever `f(…)` occurs in the goal or a hypothesis. A last assumption between numbers can also say when. It is
proved first, and the theorem is left out if it doesn't hold. [facts.hthr](../lib/std/data/bitvec/facts.hthr) has those for words.

[num.hthr](../lib/std/num.hthr) has more small proofs. See the
[CLI guide](../crates/k1-cli/README.md) for the commands and
[Names](../crates/k1-modules/README.md#names) for imports that share names.

## Legacy reference (legacy-final-2026-12)

Everything below describes the previous toolchain. Commands such as
`heather axioms` and options such as `--limits` do not exist in K1, and many
tactics and forms are missing or spelled differently.

Concise reference of Heather's proof syntax and tactics. Assumes familiarity
with Lean/Rocq/Rust and highlights Heather's spellings and non-obvious features.

- Cost heuristics & current workarounds: `docs/proof-patterns.md`
- Idiomatic style: `docs/library/program-and-proof-style.md`
- Hit a missing tactic feature, syntax wart, or forced workaround? **File an
  issue** (`scripts/issue`) rather than silently normalizing the friction
  (`docs/agent-policy.md`).

---

## 1. Setup & CLI

- **All tactics in one import:** `import tactics;` brings `omega`, `bv_omega`,
  `bv_decide`, `bool_taut`, `ring`, `linarith`, `simp`, `grind`, `mono`, `norm_num`,
  `intervals`, `sets`, `wlog`, `derive`, `cast` into scope bare.
- **Tactics without the closure:** `import grind for tactics;` makes grind's
  names visible inside `by …` only and keeps it out of the module's and its
  clients' worlds; the proof it returns must cite only ordinary imports
  (`docs/language/modules-design.md` §3.10). Prefer it in a library module
  whose declarations do not themselves name the tactic library.
- **Check:** `target/release/heather check --limits dev --cache --review <file>`
- **Zero-axiom check:** `target/release/heather axioms <decl> --limits dev --deny-axioms <file>`
- **Single-item timing:** `--cache --only mod::Owner::name --timings f.tsv` (read with `scripts/timings`).

---

## 2. Bindings & proof structure

- **Destructuring:** `let ⟨a, b, c⟩ = h;` works on `And`, `Exists`, `Pair`,
  `Iff`, and records, **flattening right-nested `∧`/`∃`** (e.g. `∃ n, P(n) ∧ Q(n)`).
  Named/renamed form works in `let` and patterns: `let { witness := x, proof := hx } = h;`, `Cons(head := h, tail := t)`.
- **Return tuples:** `fn f(…) → (lo: u64, hi: u64, f: &{line[lo..hi]} List<u8>)`
  (later components may mention earlier ones; `→ (A, B)` is the unnamed form)
  returns a record generated beside `f`: read `f(x).lo`, build `(a, b, c)`,
  destructure `let (lo, hi, v) = f(x);`. What a `fn` with `&mut` returns is
  described under [Lending](#lending-with-mut).
- **Record update & η:** `s with { f = v, g = w }` updates non-depended-on fields,
  and at another instance of an indexed invariant (`st with { j4 = …, steps = … }`
  where `Inv(…, jn, ln)` is expected) frames every field you do not write,
  and a last `.. := omega(h…)` closes the ones whose type moved (each with
  its old value bound under the field's name; docs/language/surface-records.md §6.5);
  record η is definitional (`R(r.a, r.b) = r` is `refl` for neutral `r`—never write `T::eta`).
- **Record composition:** `record Inv(p: Prog) extends Shape(p), Frame { … }`
  flattens the parents' fields into `Inv` (read `inv.f` directly, no chains);
  `inv.Frame()` is the parent rebuilt, so a lemma about `Frame` applies to it
  and `inv.Frame().f` is `inv.f` by `refl`. `extends Frame as fr` keeps a
  nested field instead (docs/language/surface-records.md §6.4).
- **Specification-only helpers:** mark a view, ghost helper or reference
  implementation `spec fn` (or `spec def`; a class field `spec fn view(a: A) → V`).
  It checks, computes and unfolds like any `fn` and may appear anywhere in
  types, theorems and `∥…∥` arguments — including those of a `runtime fn`/`owned fn`,
  at zero cost — but a compiled body that computes with it is refused, naming
  the spec (docs/language/spec-functions-design.md).
- **Context factoring & evidence params:** `section<A>(ctx: Ctx) { … }` splices
  leading binders into every `fn`/`theorem` inside; `h: P := infer` discharges
  proposition params via locals, computation, and `evidence theorem` rules;
  `lt: i < xs.len() := omega` (or `:= positivity`, `:= by t`) runs the tactic
  at each call in the caller's hypotheses, so callers omit routine bounds
  (override by name: `f(xs, i, lt := h)`). A `:= infer` goal that no
  instance or local answers and that is `Nat`/word linear arithmetic
  falls back to `omega` then `bv_omega`, as `decreases` does.
- **Proof-taking calls:** `xs.at(i)` (`List::at(i, h: i < xs.len() := infer)`)
  finds its bound under `if i < xs.len()`, in `for i in 0..xs.len()` (the
  range's test is a fact in the body), and from `i < n` with `n <= xs.len()`;
  `xs[i]` with a `Nat` index is the same read. At a word index `i: u64`,
  `xs[i]` is `xs.at(i.toNat())` and `xs[i] := v` the proven write
  `xs.put_at(i.toNat(), v)` (`import list_words;`), each refused without the
  bound; `i < xs.len_u64()` (the length as a word) gives it, to every read
  and write under it (a write keeps the length, `List::len_eq_put_at`, which
  `omega` states). An `owned fn`
  compiles these to unchecked loads and stores
  (`xs.nth(i).unwrap_or(d)`, total, to a compare and a load).
  Without a proof write the **checked call** `xs.at?(i)` / `f?(args)`: the
  `?` tight between callee and `(` decides the proof the call leaves out (a
  solver default, or a trailing `h: P`) at run time,
  `if h: P { Some(f(args, h)) } else { None }` (`Option::checked`). It
  composes with postfix `?`, which in a function returning an `Option`
  propagates `None` (`let v = xs.at?(i)?;`), and in one returning a `Result`
  goes through `.ok_or(e)?` (`import option_result`). `f(args, ?)` is not this: `?` in an argument
  is a goal hole.
- **Opaque local (`have`):** `have h: T = e;` lowers to a β-redex so `e` is not
  duplicated into every use. Use for reused proofs instead of `let`.
- **Subgoals & holes:** `suffices [h:] P by justify;` (block statement); `?hole`
  discharged at block end with `on ?hole := e;` (used for `decreases` and `calc` steps).
- **Termination measures are inferred** when the structural lowering refuses a
  self-call: a `Nat` parameter, a `List`'s `len()`, a word's `toNat()`, the
  distance or sum of two are tried (with `omega` imported), so `gcd`, `merge`
  and count-up loops need no `decreases`. Write `decreases` for anything else,
  or to skip the search (docs/language/recursion/termination-measures-design.md §8).
- **Lexicographic measures:** `decreases (m, n)` (any number of `Nat`s) for
  Ackermann-shaped recursion; each call owes `m' < m ∨ (m' <= m ∧ n' < n)`,
  closed automatically or by hand with `Inl(…)`/`Inr(And(…, …))`. It has
  its `f_unfold` like any `decreases` function, and inference finds `(m, n)`
  for Ackermann-shaped recursion (design §9).
- **`calc` chains:** work over `=`, `<=`, and setoid `≈` (`:= refl` bridges
  definitional steps; `cong(p)` synthesizes its context inside a step):
  ```heather
  calc { a + 0 = a := refl, = b := h, }
  ```
- **Derived congruences:** `generate congruences(T);` (`import derive;`) emits `T::cong_Ctor`.
- **Derived constructor and record laws** (`import derive;`):
  `generate injections(T);` emits `T::C_inj_f(e)` (`C(…) = C(…)` gives the
  field `f`'s equation), `generate disjointness(T);` emits `T::C_ne_D()`
  (`C` declared before `D`), and `generate ext(R);` emits `R::ext(a, b,
  f_eq, …)` over a record's relevant fields (squashed and `IsTrue`-witness
  fields are skipped) and `R::cong_f(p)`.
- **Derived `Decide` for a proposition definition:** `generate decidable(F);`
  (`import derive;`) for `fn F(…) → Type { body }` built from decidable parts
  emits `F::decision` and `instance Decide<F(…)>`, so `decide` and `if F(x)`
  reach `F` by name. Prefer it to a hand-written `F_dec`.
- **Derived decidable equality:** `generate decidable_eq(T);` (`import derive;`)
  emits `T::same`, `same_self`, `same_sound`, `same_reflects`, `ne_of_same`,
  `eq_dec` and the `DecEq<T>`/`Decide<a = b>` instances (fields need their own
  `same`, as `Nat`, `Int`, `Bool` or another derived type have, or a `DecEq`
  instance, as `Char`, `String` and `List<A>` have). A type with parameters is
  written as its type former, `generate decidable_eq(λ (A: Type) => Tree<A>);`,
  and derives at `Tree<A>` given `A: DecEq`. Never hand-write that group.
- **Bool ↔ Prop (`Reflects(P, b)`):** build a guard's reflection from its parts
  with `reflects_and`/`reflects_or`/`reflects_not`/`reflects_imp`,
  `T::same_reflects`, `xs.all_bit_reflects(p, r)` (`∀ Mem`),
  `xs.any_bit_reflects(p, r)` (`∃ Mem`), `xs.member_reflects(a, T::same, T::same_reflects)`;
  read it with `reflects_elim` (guard ⇒ prop) / `reflects_intro` (prop ⇒ guard), retarget with `reflects_iff`.
- **`by reflect(h)`** (`import reflect;`): proves the goal from `h` when the two
  read as one statement through the registered reflections, either way round
  (`xs.all_bit(λ a => a.same(k)) && b.same(c) = True` ⇔
  `(∀ a, Mem(a, xs) → a = k) ∧ b = c`). Covers `&&`/`||`/`!`/`IsTrue`,
  `all_bit`/`any_bit`, `member`, `Nat`/`Int`/`Bool` `same`, `Nat::leb`, the word
  tests `unsigned_lt_bit`/`unsigned_le_bit`/`eq_bit` (under `import tactics`), and every
  `generate decidable_eq(T)` (which registers `T::same_reflects`). Register a
  test of your own with `register def …: Reflection = ReflectsBy(name_of(f),
  name_of(P), arity, name_of(f_reflects));`. The iff laws it uses
  (`Bool::and_true_iff`, `List::all_bit_true_iff`, `reflects_eq_true_iff(T::same,
  T::same_reflects)`, …) also work in `simp_only`.

---

## 3. Rewriting, congruence, & simplification

Prefer these over hand-written `j` motives:

- **`rewrite(h₁, …, hₙ, e)`** (built-in, checking position): LHS→RHS in goal
  (use `sym(h)` for RHS→LHS); `at := 2` or `at := [1, 3]` picks 1-indexed
  occurrences; `rewrite(h, in := hyp)` rewrites a hypothesis. Also rewrites
  along **setoid relations `≈`** (including under binders and constructors).
- **`rewrite h₁, h₂;`** (block statement): the same rewrite, the rest of the
  block proving what is left; as a block's last statement it closes by
  `refl` (`{ rewrite p, q; }` is congruence). Prefer it to nested
  `rewrite(h₁, rewrite(h₂, refl))` towers.
- **`subst(eq, e)` / `known`:** `subst` injects constructors (`Some(x) = Some(y)`,
  `Cons(a, xs) = Cons(b, ys)`), substitutes locals, and refutes clashes; `known`
  closes `True` or any goal with a constructor clash in context.
- **`cong(p)`:** anti-unifies context from expected equation (`cong_fn(λ x => …, p)` if needed).
- **`by grind()`:** congruence closure + E-matching up to defeq (also reads
  conjunctions/records of equations, constructor injectivity/disjointness,
  disequalities, and `False` goals).
  Variants: `by grind_with([lem(x)])`, `by grind_using(["List::append_assoc"], [])`.
  `by grind_by(names, hints, t)` runs tactic `t` at a lemma premise nothing
  else proves (e.g. `apply(…, assumption())`); wrap alternatives in
  `complete(t)` so a proof that still has an unsolved hole is not taken.
  List index goals: `by grind_by(["List::nth_append_lt", "List::nth_update_other"], [], arith())`
  — `arith()` proves the laws' side conditions (`k ≠ i`, `i < xs.len()`) by
  `omega` over the locals; put a composed list's length equation in a `let`.
  A read after a write (`xs.put(i, v).nth(k)`, `xs.put_at(i, v).at(k)`, a
  structure's `slot_at(slots.put(i, s), k)` registered with
  `read_write_frame(name_of(slot_at), name_of(List::put), [same, other])`)
  is one `by cs_grind()`, an undecided `k = i` split for you; so is a write's
  delta to a count `xs.sum_map(f)` (`List::sum_map_put`, `count_eq_sum_map`).
  `by grind_split(names, hints)`: `grind_using`, then `omega`, and where both
  fail, a case split on the `match` the goal is stuck on (up to three deep);
  its failure is the decision tree, one line per case. `grind()` itself
  does not split (grind-design §16).
  Where `omega` is loaded, every grind variant uses it as a theory: the
  graph's `Nat`/`Int` equations reach `omega` (for the goal and for a
  lemma's order premise), and `omega`-proved equalities between arguments
  come back for congruence (`f(a) = f(b)` from `a <= b`, `b <= a`;
  grind-design §17). Where `ring` is loaded too, an argument pair with a
  product that `omega` does not prove is asked of `ring`
  (`f((a + b) * c) = f(a * c + b * c)`; grind-design §17.1).
- **Disjunctions of equalities** can use `import cdcl_grind for tactics;`
  and `by cdcl_cc()`. For example, `a = b ∨ a = c` and `a ≠ b` suffice for
  `f(c) = f(a)` even over an abstract type. See the
  [supported fragment](tactics/grind-design.md#18-disjunctions-of-equalities).
- **Omit repeated preservation proofs** with an ordinary
  `import solver_transition::{preserve};` in the library defining the
  default. Write `valid: Inv(next) := by preserve()` on a record field
  or proof parameter. The caller supplies an old invariant and read
  laws in scope, or overrides the default with `valid := proof`. Failure
  names the first field that could not be rebuilt. Use `:= known` for
  unchanged facts. See the [worked example](tactics/compositional-automation.md#proof-defaults).
- **Construct an existential witness** with `by witness()` from
  `solver_witness`. One indexed record or equation must determine the
  whole tuple. A prior membership proof can supply coordinates across
  a registered write. The new record still needs proofs for all its
  fields. Use `witness_with(t)` for a custom field tactic or give the
  witnesses explicitly with `Exists(i, proof)`. See the
  [SwissTable example](tactics/compositional-automation.md#automatic-witness-construction).
- **Derive a fact about a write** with `by write_fact()`. Import
  `solver_write::{WriteRule, write_fact}` for a public default. The
  existing frame lemmas in `owned_laws` handle a same-index read with
  a local bound. For nested writes, register a read equation with
  `WriteRule(name_of(List::put), [name_of(keep)])`. Put write parameters
  and their premises before the read index. The preservation tactics
  specialize it automatically. Use `facts := [...]` for direct results
  such as count changes. See the [examples](tactics/compositional-automation.md#deriving-write-facts).
- **Share evidence across defaults** by registering the record containing
  it with `register def shared: EvidenceRule = EvidenceRule(name_of(Reads));`
  from `solver_write`. Direct fields can provide equations for transport,
  premises of write theorems and inputs to observation guards. Keep one
  proof of the record in scope. See the [worked example](tactics/compositional-automation.md#compositional-evidence-discovery).
- **Preserve a record invariant** with `by push_inv()` from
  `import solver_push_inv for tactics;` or `import tactics;`. Keep a
  single prior instance in scope. Bind the operation's read equations,
  hit proofs and any one-way implications as ordinary typed locals.
  Local names are immaterial. A decision like `(i: Nat) → i = a ∨ i ≠ a`
  is inferred from a read condition `i ≠ a`. A local decision takes
  priority. For two coordinates register the decision function with
  `DecisionRule(name_of(dec_slot_pair), 2)` from `solver_transition`.
  The tactic also consults registered write laws, including length
  preservation. See the defaults used by `swiss_update_valid`, `swiss_insert_fresh_valid` and
  `swiss_remove_present_valid` in [SwissTable](../lib/std/data/swiss_table.hthr).
  The local strategy has a 4,096-request budget before the ordinary solver
  takes over. To diagnose just this strategy, use `by frame_auto()` from
  `import solver_transition for tactics;`. For multiple prior instances or
  different decisions, use the explicit forms below.
  [Design and worked example](tactics/compositional-automation.md).
- **Preserve uniqueness when writing a fresh key** with the same
  `by push_inv()`. For a list, keep `fresh: ¬(∃ j: Nat, xs.nth(j) = Some(key))`
  in scope and bind `xs.nth_put_same(at, key, inside)`
  and `xs.nth_put_other(at, key)` locally.
  When exactly one read hits the write, the other index would witness
  membership in the old list. For a packed index, the tactic supplies
  both coordinates and proves the required bounds and occupancy from
  the field's premises and the read laws. See `replace_fresh` in
  [transition tests](../lib/_tests/std/tactic/solver_transition_tests.hthr) and
  [the four cases](tactics/compositional-automation.md#deriving-uniqueness-from-freshness).
- **Write a local tactic rule** with `import tactic; import quotation;`.
  Match a handle with `match_pat(h, quote_pat(Cons($x, $tail)))`.
  In the `Some(m)` branch, `quote_term(m, List::len_cons($x, $tail))`
  builds an expression from the captures. Use `exact` to check it against
  the goal. Use `_` for an ignored position and repeat `$x` to require
  the same scoped term. [More examples and snapshot matching](tactics/compositional-automation.md#scoped-tactic-quotation).
- **Plan before emitting a proof** with `import snapshot_query;`. Prepare
  a pattern `p` once. Use `let s <- snapshot_for(g, 2, 128).or_fail("read: ");`
  with the current goal `g`, then `p.query().first_local(s)`. A hit gives
  a local reference and captures. `Accepted(None)` means a miss and
  `Refused(why)` reports an incomplete read. For a live retry in the same
  priority order use `p.scan_locals(g.locals, 2, 128)`.
  [Query operations and examples](tactics/compositional-automation.md#planning-from-one-snapshot).
- **Reuse a proof after an update** with `import solver_frame for tactics;`
  or the usual `import tactics;`. Use `by frame_from(old, [len_eq, key_same])`
  when the new statement follows from the old one by the supplied equations.
  A law can be pointwise, such as `key_same: (i: Nat) → new_key(i) = old_key(i)`.
  The tactic instantiates it at the reads that changed, in either direction.
  It carries witnesses across existential goals and transports function
  arguments backwards before transporting results forwards.
  For an equivalence, `by frame_iff([key_same, keep])` does this both ways.
  Conditional laws can use local assumptions, previously copied fields and
  one level of their projections. A missing equation reports the field path.
  For a padded list read, `xs.project_put(i, v, pad, project, lt, same)`
  from `owned_laws` gives a pointwise equation when the projected value
  agrees at the written index. See `swiss_update_valid` in
  [swiss_table.hthr](../lib/std/data/swiss_table.hthr) and
  [frame_from_tests.hthr](../lib/_tests/std/tactic/frame_from_tests.hthr).
- **Preserve observations at other keys** with `by preserve_iff()` or
  a result field default `:= by preserve_iff()`. Import
  `solver_observation::{preserve_iff}` for a public default. Keep
  pointwise read laws in scope or register them against the write with
  `FrameRule`. Where a distinct key implies a distinct index, register
  that implication with `ObservationRule` on the observed predicate.
  [Worked example and guard order](tactics/compositional-automation.md#automatic-observation-preservation).
- **Prove a read is outside the write** with
  `by frame_iff([keep], via := [other])`. For example, if `keep` requires
  `i ≠ at`, supply a rule `other: (i: Nat) → key(i) = k → i ≠ at`.
  The tactic matches the rule at the actual index and can use the source
  record's key evidence even when it comes after the value. It tries one
  rule per premise, without chaining rules. Both `frame_iff` and
  `frame_from` also use `via` for function arguments. Given
  `back: (i: Nat) → after(i) → before(i)`, the proof
  `by frame_from(old, [], via := [back])` carries
  `old: (i: Nat) → ¬before(i)` to `(i: Nat) → ¬after(i)`. If the
  index also changes, a read equation can transport the argument of
  `back`. The tactic disables `via` while doing that transport.
- **Split on the changed index** when the law requires a miss and the
  written value needs its own proof. For a goal `g(i) < 8`, given
  `old: f(i) < 8`, `here: g(at) < 8` and
  `keep: (j: Nat) → j ≠ at → g(j) = f(j)`, write
  `by frame_cases(old, [FrameCase(i.eq_dec(at), here)], [keep])`.
  Each decision has two branches. On a hit the tactic substitutes the
  equality (or a record of coordinate equalities) from left to right in
  the whole goal, then applies the supplied proof using local assumptions.
  Only a miss continues to the next decision. After all misses the tactic
  uses their evidence with `frame_from`. A uniqueness lemma such as
  `unique: (j: Nat) → g(j) = g(at) → j = at` works for either read.
  The tactic can reverse an equality premise and an equality result
  (including both coordinates of a pair). It preserves the direction
  of other relations. See `flipped` and `flipped_pair` in
  [frame_from_tests.hthr](../lib/_tests/std/tactic/frame_from_tests.hthr).
- **Rebuild an invariant with changed fields** using
  `by frame_rebuild(old, [new_count, new_bound], [keep], via := [away])`.
  For each top-level field in constructor order, the first supplied
  proof whose type matches wins. Remaining fields use the corresponding
  old projection and the read laws. Use an explicit record update if
  fields of the same type need different values. See `new_count` and
  `new_witness` in [frame_from_tests.hthr](../lib/_tests/std/tactic/frame_from_tests.hthr).
- **Share a write decision across invariant fields** with
  `by frame_rebuild(old, [count], [keep], decision := changed, hits := [small, unique])`.
  Here `changed` is a function such as `λ (i: Nat) => i.eq_dec(at)`.
  The tactic copies unchanged fields and takes the first arguments of
  each remaining indexed field as the coordinates for `changed`.
  A conclusion of the form `i = j` or `g = g2 ∧ l = l2` comparing
  two consecutive indices triggers a second split. Other parameters
  specialize the hit proofs in order. Misses use the old field, earlier
  record facts, the supplied equations and optional `via` rules.
  For a different argument order, supply a replacement field using
  `frame_cases` directly. See `keys_updated` and `grid_updated` in
  [frame_from_tests.hthr](../lib/_tests/std/tactic/frame_from_tests.hthr).
- **`by cs_grind()` first-order** (blackboard-solvers-design §3.4–3.5):
  unfolds transparent predicate aliases (`fn Has(…) → Type { ∃ g, … }`),
  rebuilds nested `∃` goals from the witnesses a hypothesis carries (across
  a local `∀`-equation such as `key_same: (i) → f(ys, i).key = f(xs, i).key`),
  splits `↔`, and uses an invariant record's `∀`-implications backwards
  (`v.no_dup`), so `v with { moved_field = …, .. := by cs_grind() }` closes
  fields that follow by first-order reasoning. When the needed equalities
  are already in scope, prefer `frame_from` to bound the search.
- **Reading a failure:** a refused `omega` / `bv_omega` / `by` tactic that
  fails its declaration ends with `counterexample: x = …` when small values
  or an integer model falsify the goal: each hypothesis instance that holds,
  the false goal instance (LHS/RHS values for data), and an `overflow:` line
  when `BitVec` arithmetic wraps. It is evaluated, so it names a missing
  premise; no line means none was found, not that the goal holds
  (`HEATHER_COUNTEREXAMPLE_TRACE=1` says why).
- **`simp_only(l₁, …, lₙ)` / `by simp()`:** normalizes both sides along `=`,
  `≈`, or `↔` (reaching under `∧`/`∨`/`¬`/`→`/`∀`/`∃` and pointwise HOFs like
  `map`/`filter`). Naming a `fn` unfolds it; options: `extra := [h]`,
  `then := e`, `using := h`, `discharge := e`. Inspect routes with `simp_show(…)`.
  In `lib/`, prefer `simp_only` so proofs stay pinned.

---

## 4. Case splits, inversion, & induction

- **Convoy `match h: expr { … }` & `if let`:** automatically abstracts `expr`
  in goal and hypotheses, binding `h : expr = pat`. Single-pattern form:
  `if let hy : Some(x) = y { … } else { … }`. Only write `as λ x => …` if motive synthesis fails.
- **`cases h;` / `cases h as e1(a), e2(b);`:** inverts a stuck call equation
  (`f(x) = Some(y)`, `p(x) = True`) along `f`'s tests, refuting impossible arms
  and naming surviving equations/values. Giving `k` names stops after `k` splits.
- **`invert h;` / `invert h as x, hx, …;`:** takes apart a checker's verdict or
  pipeline result (`&&`/`||`/`!` verdicts, `and_then`/`map`/`Bool::then` results,
  `all_bit`/`any_bit`, `Result::and_then`, constructor equations) into
  propositions, reading guards through the `Reflection` registry `reflect` uses
  (or `f_reflects` by name), under `all_bit`'s λ too (`a.same(b) = True` →
  `a = b`); names go to witnesses and leftover parts in order
  (docs/tactics/goal-combinators.md, `invert h`).
- **Keep inputs alongside checked outputs.** Import `list_annotate` and
  use `xs.annotate(read)` for a reader `A → Option<B>`. For a successful
  pass, `xs.annotate_success(read, ys, h)` gives the input list back in
  order and proves the read at any member of `ys`. In the other direction,
  use `ys.annotate_complete(read, all)`. One refusal suffices for
  `xs.annotate_refused(read, x, bad, member)`. See the
  [whole-source lexer](../lib/lang/lexer/lexer_payload.hthr).
- **`split_all; all_goals { tactic }`:** splits nested `if`/`match` blockers in
  both goal **and** hypotheses, closing contradictory arms.
- **`by verify_loop()`** (with `import solver_loop for tactics;` or
  `import tactics;`). State the invariant as separate premises or
  [one record](tactics/algorithm-proofs.md#carrying-an-invariant-record)
  in a theorem about one recursive call, including a lifted `f::run`.
  Use distinct locals for varying arguments. The tactic follows the program's branches,
  reuses unchanged premises and proves the changed ones from the tests,
  registered facts and arithmetic. Simple bounds need no registration.
  For [machine-word binary search](tactics/algorithm-proofs.md#binary-search-on-machine-words)
  it can use a monotonicity premise directly.
  Import `loop` for visited prefixes and `solver_laws` to register a
  `LoopRule` for domain lemmas. Pass `rules := [...]` or `contracts := [...]`
  to restrict discovery. See [the examples and limits](tactics/algorithm-proofs.md#verifying-a-loop).
- **`induct f(x̄)`:** functional induction along any structural or `decreases`
  function's own recursion (auto-reverts relevant hypotheses; supplies branch
  tests, equations, and `ih`):
  - Uniform: `induct up(i, n, acc); all_goals { omega }`
  - Named arms: `induct f(x) { True::False => …, … }` (`runtime fn` arms see source test names).
  - With `import solver_transition for tactics;`, use
    `by advance(ih, hints := [proof])` to supply a missing reason in one
    recursive arm and infer the other premises.
  - Automatic: `by induct_grind()` tries `induct f(x̄)` at such calls in the goal
    (a lifted loop's `f::run(…)` included), closing each arm with `cs_grind`
    and discharging the reverted invariants' premises on its `ih`.
  - When an input stays constant across recursive calls, use
    `by auto_induct(fixed := [bit])` or
    `by auto_induct_with(names, hints, fixed := [bit])`. Each entry must be
    a local. Induction skips it as a candidate and leaves it out of automatic
    generalization. For example, [BitSet](../lib/std/data/bitset.hthr) varies
    the word index while keeping the position within each word fixed.
- **Auto-generated function equations** (usable directly or in `simp_only`):
  `f::True`, `f::False`, `f::False::True`, `f::Ctor(x̄, ȳ, h)`, `f::step`, `f::done`, `f::induct`.
- **Loops:** `BitVec::loop_up` + `BitVec::run_up_invariant` for bounded word
  loops; `List::foldl_invariant` / `List::foldl_induct` for `for` loops.
- **Call contracts.** With `import solver_contract;`, register a theorem
  with `register def rule: ContractRule = ContractRule(name_of(f), name_of(f_spec));`.
  A local test on `f(…)` lets `let s = by contract();` infer the whole
  result of `f_spec`. Use `by outcome()` for the field that consumes the
  test, or `by contract_at(h)` to select a particular guard. See the
  [worked example](tactics/algorithm-proofs.md#discovering-a-contract-from-a-guard).
- **Several elementary conclusions.** With `import solver_elementary::{elementary};`,
  use `by elementary()` for a conjunction or record of nondependent fields.
  For example, `(if b { 2 } else { 3 }) < 4 ∧ 1 < (if b { 2 } else { 3 })`
  takes one split. Interleave fields freely. The tactic groups by the
  Boolean test and reconstructs the original order. It can also use a
  local `P ∨ Q` and `(P → A) ∧ (Q → B)` when `P` and `Q` unfold to equations
  on the same operand in the goal. Supply missing bounds with
  `by elementary(hints := [v.empties_pos])`. The default budget is 3,000
  requests. See the [examples and limits](tactics/algorithm-proofs.md#scheduling-elementary-proofs).
- **Infer what a lemma needs.** With `import solver_elementary::{premises, discharge};`,
  pass a list of partially applied lemmas. For `f(x)` of type
  `P → Q → R`, use `let ⟨p, q⟩ = by premises([f(x)]);` to keep the
  inputs or `let r = by discharge([f(x)]);` to get the result. Both
  schedule all the inputs together. Supply data arguments up front.
  Inference stops at a dependent parameter, leaving the rest callable.
  Use `using := [eq]` for an initial rewrite and `hints := [bound]` for
  branch facts. See the [worked examples](tactics/algorithm-proofs.md#inferring-premises).
- **Share a write decision.** List the lemmas that need the write in
  `prepare := [name_of(lemma)]` on its `WriteRule`. Import `write_inputs`
  from `solver_elementary`. Use
  `have effects = by write_inputs(after, targets := [step], hints := [prior]);`
  to prove the missing premises and a related equation together.
  Destructure the result in registration and argument order, followed by
  the targets. Exact local and hint matches are omitted. Use `have` to keep
  the shared proof opaque. See [SwissTable removal](tactics/algorithm-proofs.md#sharing-a-write-decision).
- **Counter fields.** Import `balances` from `solver_elementary` and
  `preserve` from `solver_transition`. Use
  `by preserve(derive_fields := balances())` when a record relates a stored
  value to a natural-number observation and a local equation gives
  `after + lost = before + gained`. This also proves lower bounds on
  the updated value. For contributions such as `weight(x)`, supply
  `balances(laws := [name_of(unit_weight)])` and the law's premises
  in the context. See [counter updates](tactics/algorithm-proofs.md#inferring-counter-updates).
- **Known paths.** With `import solver_auto_path;`, use
  `rewrite by auto_path(call);` after exposing the relevant contract facts.
  For `a.unsigned_lt_bit(b)` supply `a < b`, `b <= a` or `a = b`. For
  `a.eq_bit(b)` supply `a = b` or `a ≠ b`. Either comparison can use
  `b = a` if there is no direct evidence. The selector follows `!`,
  `&&` and `||` left to right. It stops when the left operand decides
  the guard. Other tests need a Boolean equation. The tactic orders
  coordinate equations, including pairs in a conjunction. To expose a
  record's immediate fields, use
  `register def src: PathSource = PathSource(name_of(MyRecord));`.
  If several facts match, pick one explicitly with `import solver_path;`
  and `rewrite by follow_path(call, [hit, index]);`.
  See [insertion and removal](tactics/algorithm-proofs.md#automatic-path-evidence).
- **All possible returns.** With `import solver_returns;`, use
  `by all_returns()` for `safe(choose(x, y)) = True`, where `safe`
  is a unary Boolean function. Local guard equations and word bounds
  can select a branch as in `auto_path`. For an unknown Boolean test,
  both results must satisfy `safe` independently. A leaf can compute to
  true or use a local proof such as `safe(x) = True`. The default opens
  one function body. Use `by all_returns(depth := 2)` to follow a call
  inside it. The default request budget is 2048. See the
  [examples](../lib/_tests/std/tactic/solver_returns_tests.hthr) and
  [scanner transitions](../lib/lang/lexer/lexer_slot_states.hthr).
- **Guard evidence for returned values.** With `import solver_return_chain;`,
  use `by return_chain([λ h => …, λ h => …])` for a type-valued
  `P(args, call)`. Supply a function for each relevant `if` or `else if`
  in source order. Its argument proves that guard equals `True`. Constant
  decisions and results where the postcondition reduces to `True` consume
  no handler. A remaining final result takes an ordinary proof. The
  [numeral example](tactics/algorithm-proofs.md#building-spellings-from-guards)
  builds a grammar witness in each handler.
- **Derived coordinates.** With `import solver_coordinate;`, add
  `register def split_rule: CoordinateRule = CoordinateRule(name_of(split_spec));`.
  Write `split_spec` so its first equation premise determines all earlier
  parameters and its result is a conjunction of two equations. `auto_path`
  checks which outputs occur before looking for any further premises
  in locals, conjunctions or records registered with `EvidenceRule`.
  Use `rules := []` to disable derivation for a call. See
  [the SwissTable example](tactics/algorithm-proofs.md#deriving-coordinates).
- **Visited prefixes.** With `import loop;`, use `extend_prefix(inc, prev, here)`
  for `(i: Nat) → i < next → P(i)` given `inc: next = n + 1`,
  `prev: (i: Nat) → i < n → P(i)` and `here: P(n)`. The
  [SwissTable loops](tactics/algorithm-proofs.md#lookup-as-a-worked-example)
  use one exact word increment for several predicates.

---

## 5. Domain solvers

Checking-position tactics need an expected type (e.g. `let h: T = omega;`).

| Domain | Tool | Heather-specific notes |
|---|---|---|
| Closed verdicts | `refl`, `trivial`, `decide` | Same kernel cost (`b = True` or `b.IsTrue()`) |
| `Bool` identities over atoms | `by bool_taut()` | Reflected truth table (zero-axiom `BExpr::sound`) over `&&`/`||`/`!`/`xor`/`same`; any other `Bool` subterm is an atom; a non-identity fails with the falsifying valuation; ≤ 12 atoms |
| Large closed arithmetic | `by norm_num()`, `by intervals()` | Fast past unary `Nat` (`Nat`/`Int`/`Rat`/`Dyadic`/`Finite`); `intervals(p := 4, tries := 3)` for `Rat`/`CReal` bounds |
| `Nat`/`Int` linear + Bool guards | `omega` / `omega(h₁, …)` | Reads truncated `-`, closed calls, `&&`/`||`/`!`/`leb` guards, and named `Exists.proof`; goals and facts may be `∨`/`∧`/`¬`/`→`/`↔` of relations (`a2 < a ∨ (a2 <= a ∧ b2 < b)`, `x < y ∨ y <= x`) |
| Bitvectors | `bv_omega`, `by bv_decide()` | `bv_omega` handles low masks `(x & (2^k - 1))` and `toNat < 2^n`, constant shifts `x << k` / `x >> k`, packed fields `(g << 3) \| lane` under `lane < 8`, `xs.len_u64()`, `x ≠ 0`, and bounds stated as `n.fits(64)` or against `U64::MOD` (so `cs_grind` closes these too, through `bv_mod`; no hand-written `.toNat()` glue), word guard goals (`(x.unsigned_lt_bit(q) && q.unsigned_lt_bit(n)) = True` from `x < q`, `q < n`), and reads `if e:` binders and record fields (`v.len`); `bv_decide` handles bitwise/shifts/slices/Bool+BV |
| Polynomials | `ring` / `ring(h₁, …)` | Works on `Nat`, `Int`, `BitVec`, and up to `≈` on `Rat`/`CReal`; `ring(h)` substitutes/cross-multiplies |
| Ordered fields (`Rat`/`CReal`) | `linarith`, `nlinarith`, `positivity`, `by mono()` | `linarith` clears positive denominators (`0 < d`); `by mono_with([…])` adds facts for monotonicity leaves |
| Sets & list membership | `by sets()` | Truth-table solver over `DecSet` (`Mem`, `.has`, `++`, `filter`, `SpanSet`, `within`, `disjoint`, inclusions) |
| Symmetry | `by wlog(a, b, sym, main, over := […])` | Also `by wlog_sign(x, …)` and `by wlog_within(…)` for `CReal` |

---

## 6. Scoped proof worlds (`within`)

Internal logics translated back to plain constructive Heather at block exit (zero axioms):

- `within Dne { … }`: constructive classical reasoning (`if h: P`, `Dne::em(P)`) when the goal has `Stable<G>` (`False`, `¬P`, `And`, `Decide<G>`, `CReal::Le`).
- `within Eventually for n { let u <- e; … }`: auto-combines directed thresholds (`Nat::max`, `Rat::min`, …).
- `within Squash { let x <- q; … }`: opens propositional truncations `∥A∥` when exiting to `False`, `∥G∥`, or `Decide<G>`.

---

## 7. Standard library quick index

Key generic abstractions and reusable lemma modules under `lib/std/`:

| Module | What it provides |
|---|---|
| `bounded` (`lib/std/num/bounded.hthr`) | Unsigned integer-subobject & index-carrier classes: `ToNat<A>`, `SubNat<N>` (`Fits`, `of_nat`, `to_nat`), `NatArith<N>` (`add_fit`, `sub_fit`, `mul_fit`, `Cmp`, `DecEq`, plus bounded loop-step helpers `inc_below`, `inc_if_lt`, `inc_if_lt_dec_or_done`), `Pow2Index<N>` (`rem_pow2`, `mul_pow2`, `div_pow2`, `wrap_inc`). Instantiated at `Nat`, `BitVec(w)`, and `Fin(n + 1)`. |
| `bounded_int` (`lib/std/num/bounded_int.hthr`) | Signed & unsigned-middle classes: `ToInt<A>`, `SubInt<Z>`, `IntArith<Z>` (all 5 carriers: `Int`, `SInt(k + 1)`, `Nat`, `BitVec(w)`, `Fin(n + 1)`), and `SignedArith<Z>` (`neg_int`). |
| `algebra`, `algebra_rel`, `semiring`, `order`, `lattice` (`lib/std/algebra/`) | Algebraic & order classes: `Semigroup`, `Monoid`, `CommMonoid`, `Group`, `Default`, `Numeral`, `Cmp`, `Semiring`, `Ring`, `CommRing`, `Preorder`, `PartialOrder`, `LinearOrder`, `Lattice`, `Cast`. |
| `word_repr`, `word_repr_find` (`lib/std/machine/`) | Single-word storage representations for `owned fn` & `laid record`: total `WordRepr<T>(w)` (`SInt(8..64)`, bit-packed records) and refinement/niche `PackedRepr<T>(w)` (`NonZero`, niche `Option<T>`, custom-tag enums), registered via `register def …: WordReprEntry / PackedReprEntry`. |
| `layout`, `stored`, `part`, `laid` (`lib/std/machine/`) | Proved multi-word byte layouts (`Layout`, `Stored<A>`, `Part<A, B>`, `laid record`). |
| `bitvec`, `bitvec_bits`, `bitvec_nat`, `bitvec_ring`, `bitvec_bounds`, `bitvec_shift_nat`, `sint` (`lib/std/bitvec/`) | Fixed-width unsigned (`BitVec(w)` / `u8`..`u64`) and two's-complement signed (`SInt(w)` / `i8`..`i64`) words: `BitVec::umin`, canonical `Default` (`bitvec`, `sint`) and `CommMonoid` (`BitVec::add`, `BitVec::umin` in `bitvec_ring`; `SInt::add` in `sint`), shared bit/mask/shift lemmas (`bitvec_bits`), and `toNat`/modulus bounds. |
| `collection_api`, `list_words` (`lib/std/data/`) | Shared container API conventions (`has`/`get`/`set`/`len`) and `u64`-indexed `List` helpers (`len_u64`, `xs[i]`, `xs[i] := v`). |

---

## 8. Current rough edges (mostly tracked open issues)

1. **Equality annotations in `let`/`have` need parens:** `let p: (a = b) = …;` (`<=` and `<` parse bare).
2. **`[x] ++ ys` lacks a carrier** (`[[list-literal-left-of-append]]`): write `Cons(x, ys)` or `List::append([x], ys)`.
3. **All-numeral relations default to `Nat`** (`[[all-numeral-relations-default-to-nat]]`): write `Rat::Lt(0, 1)`; `BitVec` numerals need `import algebra;`.
4. **Perf pitfalls in large proofs** (`docs/proof-patterns.md`): `omega(h)` currently still scans ambient context (`[[omega-listed-facts-only]]`)—hoist tiny `Nat` steps out of huge proofs; `let` duplicates reused subterms (`[[elaborated-let-sharing-lost]]`)—use `have`; nested `Exists` matches cost what projections do (`[[nested-exists-match-cost]]`, fixed), but a long chain of `∃` choices that each feed the next still doubles per level either way (`[[exists-chain-projection-types-copied]]`): pass the `∃` value on rather than rebuilding `Exists(w, p)` at a call (`[[instantiation-code-drops-id-at-inferred-type-arg]]`).
5. **Opaque `theorem` witnesses** (`[[theorem-witness-unfolding]]`): `theorem` bodies never unfold, so callers needing definitional equality on a returned field/witness must either expose an equality in the return type or use `fn`.
