# Tactics written in Heather

Status: **agreed, 2026-12-24, and the first four steps of [section 9](#9-recommendation-and-the-order-of-work) are built:** a library can write a tactic like `ring`, with its own message. Minus chose design 6 after a comparison of several ways, and said yes to 280 to 284.
[What building it showed](#what-building-it-showed) corrects the plan in four places.
[Section 10](#10-what-minus-said-and-what-follows) has the answers and what they add, and [section 11](#11-the-count) counts what 30 long proofs need. Question 285 stays open.

Code marked *checked* is in [`examples/tactics-sketch`](../../examples/tactics-sketch), without axioms, and `scripts/test` checks it. Code marked *sketch* has never run.

## 1. In short

**A tactic is an ordinary function that solves a problem, and its type says that the answer is right.**

```heather
fn solve(e: Equation) → Answer(e)
```

`Equation` is plain data. `Answer(e)` is either a proof that `e` always holds, or a counterexample with a proof that it is one. So there is no wrong answer of this type, and no third answer.
That is the theorem "it decides every instance of its kind".

Then the elaborator has two jobs, and neither has to be trusted:

1. **Read.** Find a value `e` whose meaning is the goal. The meaning is a function, so the kernel can test that the reading is right.
2. **Use.** Let the kernel evaluate `solve(e)`. For yes, the proof is there. For no, print the counterexample. If something is left to prove, show it as goals.

What follows from that:

- **No proof text, and mostly no proof terms.** The proof of a goal is one use of a theorem, however long the search was.
- **No proof mode.** `solve` can be called in a program, tested, and compiled later. A proof about it is a proof about a function.
- **A library teaches a tactic new things with one instance.** No Rust.
- **Generators are the same idea.** The elaborator writes down what a type looks like, as data. "All cases differ" and "equality can be tested" are then one theorem and one function for all types.
- **It isn't for everything.** Some tactics build terms that no small language describes. For these there are requests to the elaborator with typed answers (design 2). They come second, when a tactic needs them.

It costs little to start: a tactic for commutative monoids and one for membership in lists work **today**, with nothing new in the elaborator (§3, and design 6 in §4). What is missing is comfort and speed:
the user still lists the unknowns by hand, a refusal says only `false`, and reading the goal costs 5 to 17 times as much as deciding it (§6).

## 2. The problems

| | Problem | Example | Why it is here |
| --- | --- | --- | --- |
| **A** | decide a kind of problem | `a * (1 * b) = b * a` in every commutative monoid | the simplest honest tactic |
| **B** | a search that may fail, or leaves goals | from `p ∧ q` prove `q ∧ s`. `s` is left | failure, and more than one goal |
| **C** | a generator | the cases of `Color { red, green, blue }` differ, and equality can be tested | the input is a type |
| D | `omega` | `a < b → 2 * a + 1 < 2 * b` | finding is hard, and checking is easy |
| E | `ground` | facts about `Mem`, `filter` and `append` | uses theorems of the library |
| F | rewriting under a binder | `Σ i < n, (f(i) + 0)` is `Σ i < n, f(i)` | `i` exists only inside |
| G | something else than a proof | a counterexample, a bound, a program, a suggestion | a proof isn't always what one wants |

A, B and C are written out in each design of §4. D to G are in §5.

## 3. One program, step by step

*Checked:* [`monoid.hthr`](../../examples/tactics-sketch/monoid.hthr).

```heather
theorem moved<M: CommMonoid>(a, b: M): a * (1 * b) = b * a { monoid([a, b], Refl()) }
```

**The language of the problem.** Products as data, and what they mean:

```heather
inductive Word { unit, letter(i: Nat), times(a, b: Word) }

fn value<M: CommMonoid>(env: Nat → M, w: Word) → M {
    match w { unit => 1, letter(i) => env(i), times(a, b) => value(env, a) * value(env, b) }
}
```

**The function.** Two products are equal in every commutative monoid if each letter occurs equally often on both sides. How does one count? The meaning can do it:
in the numbers with `+`, where letter `i` is 1 and the others are 0, the value *is* the count.

```heather
inductive Answer(e: Equation) {
    always(proof: Balanced(e)),                          // each letter occurs equally often
    fails(letter: Nat, proof: ¬holds(only(letter), e))   // with this letter as 1, the sides differ
}

fn solve(e: Equation) → Answer(e)
```

`solve` and what it calls are about 25 lines: it compares the counts, letter by letter. The one real theorem is that `Balanced(e)` makes the equation true in every monoid. It has about 100 lines, and it is proved once.

**The theorem about it.** It follows from the type in four lines:

```heather
theorem decides(e: Equation): solve(e).yes() = true ↔ (∀ env: Nat → Nat, holds(env, e))
```

So `solve` answers every question, and "no" is never "I don't know". It also says something about mathematics: what holds for the numbers with `+` holds in every commutative monoid.

Now the use, one step at a time:

| Step | Who | What happens |
| --- | --- | --- |
| 1 | you | write `monoid([a, b], …)`: the unknowns are `a` and `b` |
| 2 | elaborator | reads the left side: `times(letter(0), times(unit, letter(1)))`, and the right: `times(letter(1), letter(0))` |
| 3 | kernel | checks that the value of these words is what the goal says |
| 4 | kernel | evaluates `solve`: `true` |
| 5 | kernel | uses `by_solving`, which was proved once |

**Step 2 is instance search,** which exists. One instance for each operation says how to read it:

```heather
class Reads<M: CommMonoid>(xs: List<M>, x: M) { word: Word, means: value(letters(xs), word) = x }

inst fn reads_mul<…>(…, inst a: Reads<M>(xs, x), inst b: Reads<M>(xs, y)) → Reads<M>(xs, x * y) {
    Reads::mk(times(a.word, b.word), cong_args(M.mul, a.means, b.means))
}
```

The field `means` is why nobody has to trust the reading. If an instance read `x * y` as `times(y, x)`, its proof would be refused. That is the difference from tactics that read terms with a program: there a mistake shows up when somebody uses the tactic.

### One that is refused

`a * (a * b) = (a * b) * b` is false. Today one sees:

```
error: `Refl()` proves an equality only when both sides compute to the same value
  goal: Answer::yes(solve(Equation::mk(reads_mul::<M, …>.word, …))) == true
  left: false
 right: true
```

That is right, and no help. But `solve` knows more: its answer is `fails(1, …)`. This function turns it into a message, and the kernel has computed it (*checked*, the theorem `message`):

```
b occurs 1 times on the left and 2 times on the right
```

So the elaborator needs no idea of monoids to give a good error. It prints what the function says.

## 4. Six designs

Each has the same three problems. *What is hard* is something that it does badly.

### Design 1: a program that builds a term without types, as today

`Tac<Expr>` is a tree of requests. The function asks ("what is on top of this term?"), the elaborator answers, and at the end there is an `Expr`. *Checked:* [`today.hthr`](../../examples/tactics-sketch/today.hthr).
The elaborator can run B. It can't run A, since a tactic can't look up the number of a name yet.

```heather
// A. `read` turns a term into an expression for a word. It is 25 lines, and this is its middle:
HGlobal(name, args) => choose(same(name, k.one), Pure(Read::mk(Global(k.unit), letters)),
    choose(same(name, k.mul), match args {
        Cons(_, Cons(_, Cons(a, Cons(b, Nil)))) => bind(next(a, letters), λ x => bind(next(b, x.letters), λ y =>
            Pure(Read::mk(App(App(Global(k.times), x.word), y.word), y.letters)))),
        _ => fail<Read>(InvalidType),
    }, Pure(read_letter(k, h, letters)))),

fn monoid(k: Names, left, right: Nat) → Tac<Expr> {
    bind(read(k, 100, left, []), λ x => bind(read(k, 100, right, x.letters), λ y =>
        Pure(App(App(App(App(Global(k.by_solving), Blank), x.word), y.word), Blank))))
}

// B. What it can't prove fails. A goal can't be left with the requests that the library declares.
fn split(facts: List<Nat>, fuel, target: Nat) → Tac<Expr> {
    match fuel generalizing (target) {
        Zero => fail<Expr>(BinderLimit),
        Succ(_) with (next) => from_facts(facts, target,
            bind(record_ctor(target), λ made => supply_fields(made.fields, made.term, Nil, λ part => next(part.target)))),
    }
}

// C. Sketch. `generate` knows two names, both in Rust. The old toolchain had this, and it returned source text.
fn cases_differ(type: Nat) → Tac<List<Declaration>> {
    bind(constructors(type), λ cs => for_pairs(cs, λ c d => Pure(Declaration::theorem(join(c.name, "_is_not_", d.name),
        App(Global(not), Equation(Hd(c.term), Hd(d.term))), LamExpr(0, no_confusion(type, c.index, d.index))))))
}
```

- **What is hard:** everything about the result. That `args` has four entries, with `a` third, is a guess. A wrong one is found when somebody uses the tactic. `(p ∧ q) ∧ r` works today, and
  `r ∧ (r ∧ r)` ends with `live tactic: Fuel`. Every `fail` prints `expected natural number`, whatever its reason.
- **Theorems:** about the tree, not about the proof. To say "this `Expr` proves the goal" one needs the rules of the kernel in Heather. We will have them one day ([the kernel model](../../issues/kernel-model.md)), and it will never be the easy way.
- **Good at:** everything can be written, because nothing is ruled out.

### Design 2: the same requests, with typed answers

`Ask<P>` is a tree of requests that ends in a *proof of P*. The elaborator answers with evidence and not with numbers. "What does `x` look like?" gets "`mul(a, b)`, and here is the proof that it equals `x`".
Mtac2 for Rocq is built this way. *Checked:* [`asks.hthr`](../../examples/tactics-sketch/asks.hthr). Nothing runs it, since the elaborator can't answer these requests yet.

```heather
// A. No instances: `read` asks for the shape of x. The two sides are then given to `solve`.
fn read<M: CommMonoid>(xs: List<M>, fuel: Nat, x: M) → Ask<Reads<M>(xs, x)> {
    match fuel generalizing (x) {
        Zero => fail("too deep"),
        Succ(_) with (next) => factors(M, 1, M.mul, x, λ shape => match shape {
            nothing(e) => done(Reads::mk(unit, e)),
            product(a, b, e) => then(next(a), λ p => then(next(b), λ q =>
                done(Reads::mk(times(p.word, q.word), chain(cong_args(M.mul, p.means, q.means), e))))),
            single => letter_of(xs, x, len(xs)),
        }),
    }
}

// B. `leave(P, …)` gives P to the caller as a goal.
fn split(fuel: Nat, P: Sort) → Ask<P> {
    match fuel generalizing (P) {
        Zero => fail("too deep"),
        Succ(_) with (next) => known(P, λ found => match found {
            Some(p) => done(p),
            None => look(P, λ shape => match shape {
                both(A, B, back) => then(next(A), λ a => then(next(B), λ b => done(back(⟨a, b⟩)))),
                _ => leave(P, λ p => done(p)),
            }),
        }),
    }
}

// C. `case_number(X, …)` asks for the function that says which constructor a value was made with.
fn differ<X>(x, y: X) → Ask<¬(x = y)> {
    case_number(X, λ number => match eq_dec(number(x), number(y)) {
        Inr(no) => done(λ e => no(cong_fn(number, e))),
        Inl(_) => fail("both were made with the same constructor"),
    })
}
```

- **What is hard:** saying that it *succeeds*. `Ask<P>` rules out wrong proofs, but `fail` always has the right type. A theorem "it decides every equation" would have to speak about what the elaborator answers.
- **Also:** each request is a constructor with a type that has to be got right once in Rust. `factors` is about products only. A request for any term ("which function, and which arguments?") needs types that depend on the answer.
- **Good at:** goals that no small language covers, and the proof is still typed. Reading a product takes about half as many lines as in design 1.

### Design 3: one language for all terms

Instead of one small language for each kind of problem there is one for all typed terms, with a function to their meaning. Rtac and MirrorCore for Rocq, and in another way ACL2, work like this. The language is *checked* ([`typed.hthr`](../../examples/tactics-sketch/typed.hthr)), the tactics are *sketch*:

```heather
inductive Kind { base(i: Nat), to(a, b: Kind) }
fn Kind::means(k: Kind, ts: Nat → Type) → Type { match k { base(i) => ts(i), to(a, b) with (x, y) => x → y } }

// The constants are given as a table: their kinds, and their values.
inductive Term(kinds: Nat → Kind): Kind → Sort {
    use(i: Nat): Term(kinds, kinds(i)),
    call(a, b: Kind, f: Term(kinds, to(a, b)), x: Term(kinds, a)): Term(kinds, b)
}
fn value(…, t: Term(kinds, k)) → k.means(ts)

// A. Rules are data as well. One theorem for every list of rules that hold.
fn simplify(rules: List<Rule>, fuel: Nat, t: Term(kinds, k)) → Term(kinds, k)
theorem simplify_same(rules, vals, t, ok: ∀ r ∈ rules, r.holds(vals)): value(vals, simplify(rules, 9, t)) = value(vals, t)
fn monoid(x, y: Term(kinds, base(0))) → Bool { same_term(simplify(monoid_rules, 99, x), simplify(monoid_rules, 99, y)) }

// B. A goal is a list of terms and a term. A tactic gives back goals that are enough.
fn split(g: Goal) → Step(g) {       // the goals that are left, and why they are enough
    match g.goal { call(call(use(and_), p), q) => split(g with { goal = p }) ++ split(g with { goal = q }), _ => first_of([assumption, leave])(g) }
}

// C. The constructors are constants of the table, and a rule says which number each has.
fn differ(c, d: Term(kinds, base(color))) → Bool { number_of(c) != number_of(d) }
```

- **What is hard:** Heather's own types. `Kind` has no `List<A>` for a variable `A`, no type that depends on a value, and no theorem "for all types". A language with all of these is Heather's kernel in Heather. A function that gives every one of its terms a meaning would prove that the kernel is right, and by Gödel's theorem Heather can't do that for itself.
- **Also:** `simplify` has to test at each step whether two terms are the same. With commutativity as a rule it doesn't end, so it needs an order on terms.
- **Theorems:** the best after design 6. "Every tactic built from these pieces is right" is proved once.
- **Good at:** one simplifier for all of the library's equations. That may be worth it later, *as a tactic in design 6* whose problem is "a term and rules".

### Design 4: a small language for each kind, and a test

This is proof by computation as most systems have it: `decide(p) = true → meaning(p)`. Our SAT solver and [`bool_taut`](../../lib/std/tactic/sat/bool_taut.hthr) work this way.

```heather
// A.
fn balanced(e: Equation) → Bool { all_below(size(e), λ i => count(i, e.left) == count(i, e.right)) }
theorem balanced_sound<M: CommMonoid>(env: Nat → M, e: Equation): balanced(e) = true → holds(env, e)

// B. Only for goals that are proved completely.
fn provable(fuel: Nat, facts: List<Form>, goal: Form) → Bool { match goal { both(a, b) => provable(…, a) && provable(…, b), _ => elem(goal, facts) || … } }
theorem provable_sound(env, fuel, facts, goal): provable(fuel, facts, goal) = true → All(env, facts) → means(env, goal)

// C.
fn same_color(x, y: Color) → Bool { number(x) == number(y) }
theorem same_color_sound(x, y: Color): same_color(x, y) = false → ¬(x = y)
```

- **What is hard:** everything but yes. `false` says neither why nor what is left. The function and its proof are written twice, with the same cases, and the theorem that `false` means "really not" is a third time.
- **Good at:** speed. The kernel evaluates numbers and `Bool`, and no proofs are carried along. It also compiles first.

### Design 5: a language for tactics, compiled to terms

This is Ltac, Ltac2, Eisbach or Elpi: words for goals, patterns and choice, which the elaborator runs. All *sketch*:

```heather
// A.
tactic monoid {
    repeat first { rw(M.mul_assoc), rw(M.one_mul), rw(mul_one) };
    repeat { match goal { ?x * (?y * ?z) = _ if y < x => rw(swap_first(x, y, z)) } };     // needs an order on terms
    refl
}

// B.
tactic split {
    match goal {
        ?p ∧ ?q => { constructor; all_goals { split } },
        _ => first { assumption, match facts { h: ?p ∧ ?q => { cases h; split } }, leave },
    }
}

// C.
generator cases_differ(T) {
    for c in constructors(T), d in constructors(T) if c != d {
        theorem `{c}_is_not_{d}`: ¬($c = $d) { λ e => $(no_confusion(e)) }
    }
}
```

- **What is hard:** knowing anything about a tactic. What `monoid` can prove depends on the order of its lines. A changed theorem in the library changes what `rw` finds. Failure is normal, so a mistake looks like "can't".
- **Also:** it is a second language, with its own variables, choice and errors. That is the wall between proofs and programs that this design should avoid.
- **Its proofs are long.** Sorting n letters by swapping neighbours takes up to n² steps, and each step is a proof about the whole term.
- **Good at:** short tactics for one proof, written in a minute. Quotations like `$c = $d` and patterns like `?p ∧ ?q` are the good part, and they can be had without the rest.

### Design 6: read, solve, use

The one of §1. A is in §3. B is in [`sets.hthr`](../../examples/tactics-sketch/sets.hthr) and C in [`shapes.hthr`](../../examples/tactics-sketch/shapes.hthr), all *checked*.

**B. What a tactic gives back is what is left, and why that is enough:**

```heather
struct Step(env: Nat → Sort, P: Sort) { left: List<Goal>, finish: Each(env, left) → P }

fn search(env: Nat → Sort, fuel: Nat, todo, seen: List<Form>, goal: Form) → Step(env, From(env, todo, seen, goal)) {
    match fuel generalizing (todo, seen, goal) {
        Zero => …,                                       // everything is left
        Succ(_) with (next) => match goal {
            both(a, b) => two(…, λ p q t s => ⟨p(t)(s), q(t)(s)⟩, next(todo, seen, a), next(todo, seen, b)),
            implies(a, b) => later(…, λ p t s x => p(⟨x, t⟩)(s), next(Cons(a, todo), seen, b)),
            _ => …                                       // the facts, one by one
        },
    }
}
```

- `two` is ordinary code: append the two lists of goals, and put the two proofs together. Proof and search are one function. The part `λ p q t s => …` is the proof for `and`, right where `and` is treated.
- *Nothing fails.* A search that finds nothing returns its goal in `left`. "Try this, else that" is `if none_left(s.left) { s } else { … }`.
- Its type is the theorem that it is right. There is no separate one to prove.

```heather
theorem kept<A>(x: A, a, b: List<A>, p: A → Bool): Mem(x, filter(append(a, b), p)) → Mem(x, append(b, filter(a, p))) {
    sets([Mem(x, a), Mem(x, b), p(x) = true], Refl())
}
```

The search knows `∧`, `∨` and `→`. It learned `append` and `filter` from two instances of three lines each, which could be in any file. `by ground` can't prove this one, also not when it is given the four theorems about `append` and `filter`.

**C. A type as data, and one theorem for all types:**

```heather
instance Described(Tree) {                               // the elaborator would write this
    cases := [[], [itself, other(Nat, eq_dec), itself]], // `leaf` has no fields, `node` has three
    open := λ t => match t { leaf => Inl(()), node(l, v, r) => Inr(Inl((l, (v, (r, ()))))) },
    …
}

fn same<X>(x, y: X, inst d: Described(X)) → Decided(x, y)                                            // equality can be tested
theorem cases_differ<X>({ x, y: X }, inst d: Described(X), h: ¬(case_of(x) = case_of(y))): ¬(x = y)  // the cases differ

theorem no_node_is_a_leaf(l, r: Tree, v: Nat): ¬(node(l, v, r) = leaf) { cases_differ(by omega) }
```

No code is generated, so there is nothing to look at when it goes wrong, no names to invent, and no order in which generators run. A new "generator" is a function that anybody writes, with a theorem.
Only the instance is written by the elaborator, once for each type.

- **What is hard:** a goal that needs a new language. For "this function is continuous" somebody must first say what the problems are. For a goal that comes up twice, design 5 is quicker to write.
- **Also hard:** *programs* made from a type. `same(x, y)` walks through the description each time. For a parser or a printer that has to be fast, the compiler must first work out the function for that one type. I haven't tried that.

## 5. The other problems, in design 6

**D. `omega`: finding may be anything.** The problem is a list of linear facts. The certificate says which ones to add up.

```heather
fn check(p: Facts, c: Certificate) → Bool
theorem check_sound(env, p, c): check(p, c) = true → ¬All(env, p)
```

The finder needs no theorem. It can be Rust as today, or compiled Heather. The checker is proved, and the kernel runs it. A theorem "omega finds a certificate whenever one exists" is about the finder, and one can add it years later.

**E. `ground`: theorems of the library as instances.** `sets.hthr` shows it for membership. That is right for theorems of the form "`Mem(x, append(a, b))` says the same as…", which take a goal apart.
For theorems that have to be *found* ("which `x` should I try?") the finder has to know terms, and that needs design 2. So `ground` stays as it is, and `sets` moves out of it.

**F. Under a binder.** *Checked:* [`binders.hthr`](../../examples/tactics-sketch/binders.hthr). A sum is data with its body. Inside, letter 0 is the index:

```heather
inductive Sum { number(n: Nat), letter(i: Nat), plus(a, b: Sum), sum(n, body: Sum) }
fn value(xs: List<Nat>, s: Sum) → Nat { match s … { …, sum(n, body) with (count, each) => total(count(xs), λ i => each(Cons(i, xs))) } }

theorem tidy_same(xs: List<Nat>, s: Sum): value(xs, tidy(s)) = value(xs, s)      // `tidy` drops `+ 0`, at any depth
```

Because `tidy_same` is about all `xs`, it holds under the binder without any trick. No equality of functions is needed: `total` brings a theorem that it only looks at the values (`total_same`). Each binder needs such a theorem, and an instance that reads it.
*What is missing:* instance search doesn't go under a binder yet, so the example gives `s` by hand.

**G. Something else than a proof.** In Heather a proof is a value like others, so this is nothing special:

| Result | Type | Exists |
| --- | --- | --- |
| a counterexample | `Answer(e)`, with `fails(…)` | §3 |
| what is left | `Step(env, P)` | `sets.hthr` |
| a bound | `fn bound(p: Program) → ∃ n: Nat, cost(p) <= n` | no |
| a program | `fn mix::native → Native(mix) { by read }` gives machine code with its proof | yes, in `lib/native` |
| a suggestion | `List<Part>`, text with terms in it | `explain` in `monoid.hthr` |

## 6. Side by side

| | 1 today | 2 typed answers | 3 one language | 4 a test | 5 tactic language | **6 read, solve, use** |
| --- | --- | --- | --- | --- | --- | --- |
| Runs when | elaborating | elaborating | in the kernel | in the kernel | elaborating | in the kernel. A finder may run before |
| The kernel checks, for each use | the whole proof | the whole proof | the reading, and one evaluation | the reading, and one evaluation | the whole proof | the reading, and one evaluation |
| Size of the proof | grows with the search | grows with the search | the size of the problem | the size of the problem | grows with the search | the size of the problem |
| A mistake in the tactic is found | when it is used | mostly when it is written | when it is written | when it is written | when it is used | when it is written |
| An error can say | one of nine reasons, and they aren't printed yet | text | what the function says | `false` | which line failed | what the function says, with a proof |
| Provable: a proof is never wrong | needs the kernel's rules | by its type | yes | yes | no | by its type |
| Provable: it always finds one | no | only with a model of the elaborator | for some kinds | second theorem | no | by its type, as in §3 |
| Goals can be left | not yet | yes | yes | no | yes | yes |
| Any goal of Heather | yes | yes | no | no | yes | no |
| Our compiler | trees and `Expr`: not yet | not yet | trees: not yet | **parts of it today** | no | the function yes, once trees compile. The reading no |

**What it costs.** Measured on `monoid`, with 4 to 64 factors:

- *Deciding* is a small part. From 8 factors on, reading through instances costs 5 to 17 times as much, and with 4 factors nearly everything is reading. It grows with the number of factors. Deciding grows roughly with the square.
- With the reading done by hand, `monoid` costs about as much as `by omega` on the same goal with numbers.
- So the first thing to make fast is the reader. It is the same work for every tactic: one walk over the term, with one step for each instance.
- Equality of trees through a description grows with the size of the trees. The one from `generate decidable_eq` is faster on small trees and grows faster. At about 500 nodes the description is some 15 times cheaper.

**Compiling.** The compiler reads functions on words, `Bool`, buffers and structs. Trees, and lists that are taken apart, come later. So the inner loop of A compiles today, on letters in a buffer:

```heather
fn balanced(a, b: List<u8>) → Bool {
    let mut ok = true;
    for c in (32: u8) { if occurs(a, c) != occurs(b, c) { ok := false; } }
    ok
}
fn balanced::native → Native(balanced) { by read }
```

This was checked by hand on 2026-12-24 and isn't in the examples, because it needs `lib/native`. A compiled solver would be a fast *finder*. Whether its answer may also count as a proof is question 285.

## 7. How others do it

| System | Tactics are | Makes easy | Hurts |
| --- | --- | --- | --- |
| **Lean 4** | programs in a monad, `MetaM`, that build `Expr` | everything in one language, and fast, since it is compiled | terms have no types. A `partial` function is [opaque to the kernel](https://lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions/), so nothing can be proved about it. `native_decide` [trusts the compiler](https://lean-lang.org/doc/reference/latest/Axioms/), with an axiom for each use |
| **Rocq, Ltac2** | an ML-like language with goals and backtracking | short proofs, patterns, quotations | its types say nothing about the terms: ["there is no way to statically guarantee"](https://rocq-prover.org/doc/master/refman/proof-engine/ltac2.html) that a result is well typed |
| **Rocq, Mtac2** | typed requests, our design 2 | [rules out classes of errors](https://plv.mpi-sws.org/mtac/) when a tactic is written | types of requests are hard to read. Success can't be stated |
| **Rocq, MetaRocq** | functions on the syntax of Rocq, in Rocq | [a checked checker](https://github.com/Template-Coq/template-coq), and theorems about the syntax | one works with raw terms. The checker needs the assumption that evaluation ends |
| **Rocq, Elpi** | rules in a logic language with binders | [equality tests with their proofs](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2019.29), made from a type | another language to learn |
| **Rocq, Rtac** | functions on typed terms, our design 3 | [tactics from pieces, and the theorem comes with them](https://coqpl.cs.washington.edu/wp-content/uploads/2014/12/rtac.pdf) | terms of simple types. The proofs about binders were "more subtle than initially anticipated" |
| **Agda** | [macros](https://agda.readthedocs.io/en/latest/language/reflection.html) in a monad `TC`, on terms without types | small macros, in the language itself | our design 1, with the same trouble |
| **Idris** | [the same](https://docs.idris-lang.org/en/v1.3.2/reference/elaborator-reflection.html), and it makes types and functions too | generators in the language | the same |
| **F\*** | [an effect](https://arxiv.org/abs/1803.06547) `Tac`, with goals as state | tactics are programs of the language, can be compiled, and have specifications | "ensuring a tactic will correctly solve a goal" can't be stated (§3.4). The basic steps are trusted |
| **Isabelle** | ML functions on proved theorems. Eisbach for short ones | a wrong proof isn't possible, by ML's types | tactics are outside of the logic. Evaluating with compiled code is [an oracle](https://isabelle.in.tum.de/repos/isabelle/file/47335/doc-src/Codegen/Thy/document/Evaluation.tex) |
| **ACL2** | [functions with a theorem](https://www.cs.utexas.edu/~moore/acl2/current/combined-manual/index-seo.php?xkey=ACL2____META) | **the closest to design 6.** Programs and logic are one language. A function is proved once, and then runs as compiled code | no types, so the theorem speaks of an evaluator that lists the functions that it knows |

What I take from them:

- **Reading is the slow part elsewhere too.** Gross, Erbsen and Chlipala write that with popular methods ["the majority of proof-execution time is spent in reification"](http://adam.chlipala.net/papers/ReificationITP18/), and compared 18 ways to do it.
  Type classes were among them, and only a plugin in OCaml was faster than their own. So: instances *say* how to read, and the elaborator has a fast loop that follows them.
- **Reading backwards from the meaning has been tried.** Rocq's `quote` did it for any function, and the manual warned ["don't expect miracles"](https://www.fing.edu.uy/inco/grupos/mf/man/Coq/node.1.3.5.html). It was [removed in 8.10](https://rocq-prover.org/doc/V8.10.0/refman/changes.html). Instances avoid the guessing: each says which operation it reads.
- **A search that isn't complete should say so.** Braibant and Pous proved their tactic for [associative and commutative operations](https://arxiv.org/abs/1106.4448) right, but not complete, because the reading was in OCaml. In §3 the reading is outside of `solve`, and the theorem covers all that `solve` does.

The pages were read on 2026-12-24. For Mtac2 I had the project's page and not the paper, so what I say about its weak side is my own judgement from writing `asks.hthr`.

## 8. Where proofs and programs differ

If a tactic is a function, is anything special left?

| | In a proof mode | Here |
| --- | --- | --- |
| **Goal** | state of the machine | the type of what is missing. A tactic gets it as an argument |
| **Hole** | a variable that somebody fills later, from anywhere | an argument of `finish`. Whoever has the hole is given the value, and nobody else can fill it |
| **State** | which goals are open, what is known about the unknowns | none in `solve`. The elaborator has some while it reads, and that ends before `solve` starts |
| **Failure** | an exception. The state is put back | a value: `fails(…)`, `None`, or goals that are left. Nothing has to be put back |
| **Choice** | the machine goes back and tries again | `if none_left(s.left) { s } else { … }` |
| **Speed** | no matter | it matters more than for proofs, since the kernel evaluates it. The compiler will help one day |

One real difference stays. **A function can't look at how its argument was written.** `f(x)` can't ask whether `x` was `2 + 2` or `4`, since these are equal. A tactic must be able to. In design 6 that is exactly the step *read*, and only that step is outside of the language.
A second one is a consequence: when a hole's *value* decides another goal's *statement* ("some `n` with `n * n = 49`"), `Step` has to carry the value along. For `∃` that is a pair. For unknowns shared by many goals it gets ugly, and design 2 is better.

## 9. Recommendation, and the order of work

**Design 6, with design 2 for what no small language covers.** From design 5 take the quotations and patterns, as notation for design 2. No tactic language, and no proof text.
Design 1 stays until something in design 2 replaces it, and gets nothing new.

Each step is useful if the next one never comes.

| | Step | Then one can write | Touches |
| --- | --- | --- | --- |
| 1, built | **`by compute`** evaluates a goal `f(x) = true`. As a default of a parameter it already runs at each call (`h: … := by decide` does, but `decide` gives up too early here) | `monoid([a, b])` | a small tactic |
| 2, built | **The answer is printed.** The theorem says with `OrSay(P, why)` what a refusal shows. The plan was a class `Explain` | the message of §3 | errors |
| 3, built | **`by name` for a theorem,** where the unknowns are collected and not listed: `monoid({ xs: List<M> }, …)` | `by monoid` | reader, instance search |
| 4, built but for binders | **A fast reader,** that also goes under binders | `by sets`, sums | instance search |
| 5 | **What is left becomes goals:** an argument `rest: Each(…)` is evaluated and then shown as goals. The facts in scope are read too | `by sets { … }` for the rest | goals |
| 6 | **`Described` for each type,** written by the elaborator. `decidable_eq` and `ext` move from Rust to the library. | generators without generated code | `crates/k1-derive` |
| 7 | **`Ask<P>`** with patterns and quotations, when a tactic needs it | tactics for any goal | the requests of today are replaced |
| 8 | **Compiled finders** | large problems | needs trees in the compiler |

Steps 1 and 2 are small, and show on `monoid` whether this is pleasant to use. The first tactic for real use is `sets` after step 4: [it was used 116 times](../../issues/sets-tactic.md) in the old library.

### What would change my mind

- **The reader stays slow.** If a fast loop over instances isn't at least five times faster than instance search now, small goals are better served by Rust. *Done: it takes 430 steps for `x + y`, and the search 18,800.*
- **Few goals fit a small language.** I'd take 30 proofs from `lib/` that have more than ten lines and look what they need. If fewer than half are of a kind that somebody can write down, start with step 7. *Done: [it is fewer than half](#11-the-count).*
- **Types with awkward descriptions.** If fields that depend on others, or families like `Vec(n)`, make `Described` hard to use, then functions that return declarations are needed as well.
- **Proofs inside `solve` slow the kernel down.** In `sets.hthr` they are never evaluated, only carried along. If that changes for large problems, use design 4 for the inner loop, with design 6 around it.

### Questions

280 to 284 have the answer that was recommended:

- **280.** A tactic is a function whose type says what it proves. Requests with typed answers come in only where that doesn't fit.
- **281.** Every theorem may stand after `by`, without `register tactic`. The price is that a tactic and a theorem can't have the same name in one file.
- **282.** Generators are descriptions of the type first, and functions that return declarations only when something needs a name or a fast program.
- **283.** Today's `Tac<Expr>` goes away once `Ask<P>` exists. Until then nothing is added to it.
- **284.** The type says whether "no" means no: `Answer` if a tactic always decides, `Step` if it has a limit.

**285** is open: when a solver is compiled one day, does its answer count as a proof? See [below](#compiled-answers-question-285).

## 10. What Minus said, and what follows

On the designs, 2026-12-24: 1 is worth having for some cases, "but its fundamentally ugly and obscenely intricate". 2 is better, but one has to get the constructors right. 3 is interesting and hard. 4 "might be fine for some things".
5 is out: "We do not want a separate language for tactics. We want to be able to use Heather and compile tactics for extreme performance." 6: "I do like it." The ideal:

> we can ignore a lot of details of the language and pass to proven correct `ring` solver with a wrapper of transforming equations or whatnot, with it proven correct in a deep way

And a way to look at it:

> goals are just ~return types that you're heading towards on possibly multiple execution ~branches. `apply` for example can put something before that return (wrapping it, vaguely defer like) which changes the type you need ahead of time.
> Something like `ring` idk if it has a meaningful function sense beyond that it fills goals. […] if we think of it more as solving and computation, but they are somewhat distinct.

I think that is right, and that it names two kinds of tactic.

### Steps change what the rest has to return

```heather
theorem le_of_mul_le({ c, x, y: K }, hc: 0 < c, h: c * x <= c * y): x <= y {
    apply K.le_of_not_lt;                                  // from here on the block returns ¬(y < x)
    λ back => by linarith(K.mul_pos(hc, K.sub_pos(back)))
}
```

| | is | in a program |
| --- | --- | --- |
| `apply f; rest` | `f(rest)` | put `Some` around whatever the rest returns |
| `λ x => rest` | itself | the same |
| `match x { a => …, b => … }` | itself: one branch for each case, and each has its own type to return | the same |
| `rw(h); rest` | `rest`, moved along `h` | a list of length `n + 0` as one of length `n` |
| `apply f; ?up := …; ?down := …;` | `f(up, down)` | a call whose arguments are written below it |

These are control flow. Nothing is searched, each one is an ordinary expression, and there is no theorem to prove about them: the type of the rest says it all. They are the "metafunctions", since they look at the type that is wanted. They belong to the *language*
and exist today in proofs. Whether each also works in the body of a function, with the same words, was tried later: `rw` did, and `apply` does [since 2026-12-24](#what-building-it-showed).

### Solvers compute a result

`ring` does have a meaning without a goal. It multiplies out and sorts, and that is a function from a polynomial to a polynomial. It is in the library already ([`ring.hthr`](../../lib/std/tactic/arith/ring.hthr)):

```heather
fn RingExpr::norm(e: RingExpr) → RingPoly
theorem value_norm(e: RingExpr): RingPoly::value(norm(e), xs) ≈ value(e, xs)
theorem same_of_norm(a, b: RingExpr, h: norm(a) = norm(b)): value(a, xs) ≈ value(b, xs)      // `by ring` is this one
```

Proving an equation is only *one* use of `norm`. The others are there for nothing: write `(a + b) * (a - b)` multiplied out, say by how much two sides differ, simplify inside of a goal, or shorten a formula before it is compiled.

So the general form of a solver isn't "prove `P`" but **"find a result that has this property"**:

```heather
fn solve(e: Equation) → Answer(e)                          // yes or a counterexample
fn search(…) → Step(env, P)                                // what is left, and why that is enough
fn mix::native → Native(mix) { by read }                    // machine code that computes `mix`: this is so today
fn derive(f: Formula) → (p: Formula, right: Deriv(all, value(f), value(p)))         // sketch
```

The last one shows what one gains. Today a theorem states the derivative, and the proof confirms it, with one rule for each part of the formula. With `derive` nobody writes the derivative at all: it is computed, and its proof comes along.
"Prove `P`" is the case in which there is nothing to find. **When somebody writes a new tactic, the first question should be what it computes,** and the second how a goal uses it.

### Where the two meet

`Step(env, P)` is both. It has the goals that are left, and a function from their proofs to `P`:

- `apply f` is a `Step` whose goals are the arguments of `f`.
- A solver that is done is a `Step` with no goals.
- To put one tactic after another is to put functions into each other (`later` and `two` in [`sets.hthr`](../../examples/tactics-sketch/sets.hthr)). So whatever is built from right pieces is right by its type, and nobody proves it.

One thing stays outside of all functions: *reading*, that is, how the argument was written. That is the wrapper in Minus's sentence. The kernel checks its result each time, so it needs no proof and no trust.

### What this changes in the order of work

- **`ring` is the first test, and not `monoid`.** Its function and theorem are in the library. Only the reading is Rust ([`relation.rs`](../../crates/elab-v2-arena/src/tactics/relation.rs)). If reading by instances is about as fast there, that Rust goes away, and every other solver gets the same reader.
  If it is much slower, we know it before anything is built on it.
- **Before that, the count:** 30 proofs of `lib/` with more than ten lines. Which need a step, which a solver, and which solver doesn't exist? [Section 11](#11-the-count) has the answer.
- **Spelling.** The examples here and in `examples/tactics-sketch` write `a * b` and `1`: the class gives its operations these signs (`mul as *: A → A → A`), as the rings in the library do. A test finds `M.mul(a, b)` in the library, the examples and the documents that one reads first, and shows the line with the sign.

### What building it showed

`ring` was the test (2026-12-24). How it reads `+` or `^` now stands in `ring.hthr`, one instance for each operation, and a general loop in the elaborator follows them. It is faster than the Rust it replaces: over the whole library 0.94 s and not 1.19 s.
[`by_name.hthr`](../../crates/k1-cli/tests/by_name.hthr) has two tactics that no Rust knows about. One is for `++`. The other does what `by ring` does, in about the same time.

So the plan holds. Four things in it were wrong or missing:

**1. `apply` didn't work in programs, and now it does** (question 430). `apply Some; n + 1` was an error, in a `fn` and in a theorem. `apply` looked for proofs that a call leaves out, and a value was only ever *found*, from the goal or from what is in scope. In `apply le_trans` that is what one
wants, since nobody wants to be asked for the number in the middle if the goal says it. In a program the value is the point. So there is one rule for both:

- What a call leaves out is left for what stands below, proof or value.
- A value is left only if nothing else determines it: not the goal, not what is in scope, and not a proof given below.
- Several are given by name: `apply over; ?a := n; ?b := 1;`. A value given by name goes first, so a proof can be about it.
- `e?` and `return` leave the whole function, also below an `apply`.

It pays where the rest has several ends. `Some` stands there once, and each branch says only its number:

```heather
fn price(kind: Kind, n: ℕ) → Option<ℕ> {
    apply Some;
    match kind {
        ticket => if n < 10 { n * 5 } else { n * 4 },
        weight => lookup(n)? + 2,
        gift => 0,
    }
}
```

It doesn't pay for one line. `Some(n + 1)` reads better than `apply Some; n + 1`, and `Point { x: 1, y: 2 }` better than `apply Point::mk;` with two names below it. Inside of an argument, as in `Some({ … })`, `e?` and `return` are refused, and the message says to put the call first.

Two mistakes came up on the way. `return 7` in a statement inside of an argument once gave the variables of that statement the value 7, and nobody said so. And `?h := …` didn't work for an imported theorem without implicit parameters, since a module didn't tell the names of its parameters.

**2. A refusal is a result too.** "What does it compute?" has a second half: what does it compute when the answer is no? `ring` knows by how much the sides differ, a comparison of lists knows the first place where they do. The theorem says it, next to the condition:

```heather
theorem equal_sums<K: CommRing>({ xs: List<K> }, { x, y: K }, inst a: RingExpr::Reads<K>(xs, x), inst b: RingExpr::Reads<K>(xs, y),
    h: OrSay(norm(a.expr) = norm(b.expr), ("the two sides differ by ", show(xs, norm(RSub(a.expr, b.expr))))) := by compute): x ≈ y
```

`OrSay(P, why)` *is* `P`, so nothing in a proof changes. If a call has no proof of it, `why` is worked out for that call: "the two sides differ by 3 - 2 * x ^ 3 * f(x)". It isn't only for tactics. `h: OrSay(n % 2 = 0, (n, " has to be even"))` in a function `half` makes `half(7)` say that 7 has to be even.
A class `Explain` was the plan. It would have needed one type for each tactic, only to hang a message on it, and it wouldn't know the names of the unknowns.

**3. Less Rust knows about rings, but there isn't less Rust.** What only `ring` uses went from 743 lines to 528. The loop that every reader shares is new and has 617. The next tactic gets it for nothing, and that is where it pays.
Still in Rust are: using given equations (`by ring(h, g)`), inverses, fractions where `ring.hthr` isn't imported, and trying again with definitions unfolded. The first is a search for factors, so it could become a function with a theorem as well.

**4. Reading needs no trust, but it has a price in the small kernel.** Each instance brings a proof that the data means the term, and these proofs are nested like the term. The small kernel checks a shared proof again at every place where it stands, so with a proof for every operation some goals took it 15 times more steps.
Often there is nothing to prove, since the data *computes* to the term: `value(RAdd(a, b), xs)` is `value(a, xs) + value(b, xs)`. The elaborator tries that once for each instance, and then writes no proof where it is so. Some goals still take the small kernel up to four times more steps than before, and all of the library's proofs that it finished, it still finishes.
For whoever writes a reader: let `value` compute to exactly what was written, and it costs nothing.

### Compiled answers (question 285)

> we may have it separate. Though we'd want to make so its easy for us to take theorems from outside and efficiently check them within-heather. […] I do trust our compilation once we get everything proven, so this is something to keep not wholly closed

Two cases are different:

- **A compiled finder** needs no trust. Whatever it finds, a small proved check looks at it, in the kernel. This can be built when trees compile.
- **A compiled check** is the interesting one, and it is what theorems from outside need: a file with a million steps from a SAT solver, or a proof from Lean. The check itself is a function in Heather with a proof (`check(c) = true → P`, as in [`lrat.hthr`](../../lib/std/tactic/sat/lrat.hthr)), and our compiler
  proves that its machine code computes it. What one then believes beyond the kernel is that this processor did what its model says, and that nobody changed its memory meanwhile. That is much less than with Lean's `native_decide`, which believes a whole compiler. But it isn't nothing.

If it comes, a theorem that rests on such a run has to say so, as one with an axiom does. To be discussed when a real file is too large for the kernel.

## 11. The count

Do long proofs need solvers for small languages? 30 of them were looked at on 2026-12-24 (commit `b50dc70a`).

**No, fewer than half do.** One of the 30 needs a solver that doesn't exist, and six more would get a little shorter with one. What makes most of them short exists already: **23 of the 30 get shorter with today's Heather.** They are older than the steps
that they could use.

| What makes it short | Proofs |
| --- | --- |
| Steps that exist (`match h: e`, `if`, `rw`, a `match` on two things, `by omega` as an argument) | 16 |
| A solver that exists (`linarith`, `ground`) | 4 |
| A lemma that is missing | 2 |
| A solver that doesn't exist | 1 |
| Nothing: the proof says what one wants to read, or its shape comes from the statement | 7 |

Without the one that needs a new solver, 504 lines become 367, and 23,958 characters 18,865.

### How they were chosen

List every `theorem` in the `.hthr` files of `lib/std` and `lib/native`, by path and then by line. A proof is as long as the lines between the `{` that ends its statement and the `}` that closes it, without blank lines and lines of only a comment.
1046 of 15,014 have more than ten. 1046 / 30 is 34, so these are number 34, 68, …, 1020.

For each, the shortest version that I found was put in its place in a copy of `lib/`, checked without axioms, and counted after `heather fmt`. So "10" is a proof that exists, and no guess. [This issue](../../issues/old-proofs-without-todays-steps.md#where-the-23-are) says which of them are in the library.

### The 30

| | Proof | Lines | What makes it short |
| --- | --- | --- | --- |
| 1 | `native/machine/called_back` `seen_same` | 11 → 6 | Steps: `if`, and one `rw` for a chain of equations |
| 2 | `native/machine/flow` `ends_weaken` | 13 | Nothing: one case for each way to go on |
| 3 | `native/machine/no_plan` `needs_no_plan` | 12 → 10 | Steps: `rw` with conditions that are true. *Statements* would do the rest |
| 4 | `native/machine/settled` `no_calls` | 17 → 13 | Steps: `match none: calls_in(…)` |
| 5 | `native/object/placed` `routine_there` | 11 → 10 | Steps. Half of it takes a long `&&` apart: *statements* |
| 6 | `native/optimize/holding` `tell_true_keeps` | 14 → 10 | A lemma: `Later` after `Later`. Three proofs of the 30 build it by hand |
| 7 | `native/optimize/tell` `tell_each_keeps` | 11 → 9 | The same lemma |
| 8 | `native/optimize/walk` `early_is` | 33 → 23 | Steps: `match h: e` in the goal. Before, the statement was written down twice more to split on it |
| 9 | `std/algebra/finite_fold` `fold_prepend` | 11 → 4 | Steps: induction, and two laws |
| 10 | `std/analysis/functions/sqrt` `deriv` | 13 | Nothing: which δ to take is the content |
| 11 | `std/codata/itree/core` `same_trans` | 14 | Nothing: one case for each kind of node |
| 12 | `std/cost/binary_search` `search_from_place` | 21 | Nothing: it follows the program |
| 13 | `std/cost/union_find` `new_forest` | 26 → 21 | Steps. *Reads* would know what stands in a new forest |
| 14 | `std/data/bitvec/single` `first_from_first` | 13 → 7 | `ground` |
| 15 | `std/data/lanes/fold` `gathered_below` | 19 | Nothing in the proof. `value(i, h)` takes a proof that `i` is in range, so equal places have to be made equal by a lemma |
| 16 | `std/data/set/bitset` `word_at_or_at_other` | 19 → 9 | Steps: `match (i, ws, k)` |
| 17 | `std/data/tree/eytzinger` `first_at_least_split` | 13 → 7 | Steps: `if` |
| 18 | `std/data/uf/classes` `unlink` | 14 → 11 | Steps: `match h: e` |
| 19 | `std/finite/examples` `items_merge` | 23 → 13 | **A new solver:** *products*, for multisets. Measured with [`monoid.hthr`](../../examples/tactics-sketch/monoid.hthr), and ten lines beside it that say what `+` is there |
| 20 | `std/float/eft` `eft_guard_minus` | 26 → 14 | `linarith`, which reads `iLe` too |
| 21 | `std/float/series` `series_tail` | 18 → 9 | `linarith`, which reads `rLe` too, and the triangle inequality |
| 22 | `std/graph/search` `once` | 11 → 9 | Nothing: it uses `ground` already, and the shorter one has more characters |
| 23 | `std/memory/heap/right` `both_right` | 30 → 22 | Steps, and one lemma inside of the proof. *Reads* would take away most of the rest |
| 24 | `std/memory/probing` `probe_at` | 13 → 9 | Steps: `match (xs, i)` |
| 25 | `std/number/factorization` `product_prime_factors` | 18 → 12 | Steps: `if`, `by omega` |
| 26 | `std/number/sieve` `mem_sieve_from` | 46 → 31 | Steps: `match (size, xs)`. The last eight lines are for *statements* |
| 27 | `std/sys/machine/part` `part_frames` | 16 → 10 | Steps, and `by omega` for the bounds. *Reads*, with a range in place of a place |
| 28 | `std/sys/regalloc` `right_place` | 18 → 13 | Steps: `if` |
| 29 | `std/tactic/arith/ring` `value_mul` | 12 | Nothing: a `calc` that one wants to read |
| 30 | `std/text/regex/utf8` `ascii_denotes` | 11 → 6 | `ground`, for `&&` in both directions |

### The solvers that would have a use

| | The small language | What it computes | Of the 30 | Where `lib/` does it by hand |
| --- | --- | --- | --- | --- |
| *Statements* | `∧ ∨ → ¬`, `&&` and `\|\|`, `x ∈ xs ++ ys`, `x ∈ filter(xs, p)` | What is left to prove | 26, and a little 3 and 5 | 390 uses of the lemmas that take `&&` apart or put it together, 190 of those for membership |
| *Reads* | A store with a list of writes to it, and a place | The value at this place. If two places may be equal, a case for each, which `omega` settles | 23, 13, 27 | 280 uses of lemmas like `put_same` and `put_other` |
| *Products* | Letters, `*` and `1` | The letters, sorted. Without commutativity: in a row | 19 | 920 uses of laws named `…assoc` and `…_comm` |

### What follows

**So long proofs are no reason to build solvers for small languages.** Fewer than half fit, which is the case in which [§9](#what-would-change-my-mind) wanted to start with step 7. I'd change the order like this:

1. **Use what exists.** [Old proofs](../../issues/old-proofs-without-todays-steps.md) are the largest gain, and cost nothing new. With them go three repairs that the count ran into: `ground` [builds a wrong term](../../issues/ground-applies-a-number.md) for functions that return functions,
   it [doesn't use a premise with a `¬` among its parts](../../issues/ground-premises-that-are-true.md), and a solver that finds nothing [says only "K1 rejected declaration"](../../issues/wrong-refl-in-an-applied-call.md).
2. **`ring` stays the first test of the reader.** Its reason is another one: Rust goes away, and any library can do the same. The count says nothing against that.
3. **Step 7 before new solvers.** But no proof of the 30 waits for a *step* that is missing. `Ask<P>` is for tactics that nobody thought of here, and it can wait for one.
4. **Then the solvers, in this order:** *statements*, *products*, *reads*. For *statements* the first question is whether `ground` with the two repairs is enough, since it does 14, 22 and 30 today. *Products* are nearly there: the function and its theorem are in the sketch.
   *Reads* would help most in `lib/native` and `lib/std/memory`, but nobody has written that language down yet.

**A search isn't a good solver.** The sketch of `sets` was tried on the end of number 26: six letters, four facts. Each direction of the `↔` alone, with the three facts that it needs, takes milliseconds. Both together need more than the 20 steps that the sketch allows, and with 60 the kernel gave up after 19 seconds.
`solve` should compute a result in one pass, as `norm` does for `ring`, or search outside of the kernel and give it something short to check. That agrees with §10: first ask what it computes.

### What the count doesn't say

- **Only long proofs were looked at.** The solvers may be worth more in short ones: the last column of the table above counts all of `lib/`. A chain of `assoc` in one line of 200 characters is no long proof by this rule.
- **One reader, one attempt each.** Somebody else may shorten some of the seven that are left, and those with "nothing" are a judgement.
- **The lines aren't all alike.** In 2, 6, 7 and 22 the new version has a few more characters than the old one.
