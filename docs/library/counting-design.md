# Counting in a function that calls itself

Status: **decided on 2026-12-24: nothing of this is built now.** Minus: "We'd ideally have full elaborator in Heather […] So I think that'd be neater as a general method than just time_fun / count like method. Unsure still but that's neater." So it waits for [a text as a value](#what-connects-a-program-with-its-function). Until then `merge_sort.hthr` keeps its two functions, copied by hand. Every way here is written out in [examples/loops-sketch/counting](../../examples/loops-sketch/counting/written.hthr), and checks.

## In short

- **The program:** merge sort says `if key(x) <= key(y)`, and nothing about counting. It should stay that way.
- **What is wrong today:** beside it stands the same program a second time, with a number in place of the list. If somebody changes `merge`, the number silently speaks of another program.
- **A `Compare` that counts, given from outside, can't work.** That is a theorem with the proof `Refl()`.
- **Recommended: Heather writes the second function,** from the program, each time it is checked. A person writes one line, and the bound:

```heather
count K.le in merge_sort as comparisons;

theorem merge_sort_comparisons<A, K: Compare>(key: A → K, xs: List<A>): merge_sort::comparisons(key, xs) <= len(xs) * len(xs).log2_up() { … }
```

- If `merge` then compares more often, its count grows, and the proof of the bound fails.

## 1. The program, and what goes wrong

```heather
fn merge<A, K: Compare>(key: A → K, xs, ys: List<A>) → List<A> decreases len(xs) + len(ys) {
    match (xs, ys) {
        (Nil, _) => ys,
        (_, Nil) => xs,
        (Cons(x, more), Cons(y, rest)) => if key(x) <= key(y) { [x, ..merge(key, more, ys)] } else { [y, ..merge(key, xs, rest)] },
    }
}

fn merge_sort<A, K: Compare>(key: A → K, xs: List<A>) → List<A> decreases len(xs) {
    if len(xs) < 2 { xs } else {
        let half := len(xs) / 2;
        merge(key, merge_sort(key, take(xs, half)), merge_sort(key, drop(xs, half)))
    }
}
```

[merge_sort.hthr](../../lib/std/cost/merge_sort.hthr) has `merge::comparisons` and `merge_sort::comparisons` below that, 14 lines with the same branches, written by a person.

**I tried what happens if `merge` changes.** This one compares each pair twice, and uses both answers:

```heather
let first := if key(x) <= key(y) { true } else { false };
let second := if key(x) <= key(y) { true } else { false };
if both(first, second) { … } else { … }
```

All 255 lines of the file still check, also "at most `n * ⌈log₂ n⌉` comparisons". For this program that is wrong.

For loops we don't have this problem to the same degree. `lower_bound::loop` *is* the loop of the program, and `Loop::round_count` counts its rounds. If somebody changes the loop so that it makes more rounds, there are more.

**The second program** on this page is Euclid's algorithm, as it is in [the library](../../lib/std/number/gcd.hthr). Nobody thought of counting there:

```heather
fn gcd(a, b: ℕ) → ℕ decreases b {
    if b = 0 { a } else { gcd(b, a % b) }
}
```

## 2. First way: a `Compare` that counts, from outside

The idea is good: `merge` already gets its order from outside. So hand it one that counts.

**It can't work,** because an order in Heather is a function, and a function has no way to say how often it was asked. `merge_twice` looks at each pair a second time:

```heather
theorem no_count<A, K: Compare>(count: ((A → K) → List<A> → List<A> → List<A>) → ℕ): count(merge) = count(merge_twice) { Refl() }
```

It holds for every `Compare`, however clever, and for every way to look at `merge` from outside. Heather sees that the two are the same function ([from_outside.hthr](../../examples/loops-sketch/counting/from_outside.hthr)). The same goes for insertion sort: `merge_sort(λ x => x, xs) = xs.sort()` is
a theorem, and insertion sort compares about `n² / 2` times at worst.

**What made `Operation` work** was the `&mut` in `before.call((y, x))`: each question gives back a changed `before`. That can't be hidden. If the order may change with each question, then `merge` has to hand it on from one to the next, and says so in each line.
That is what Minus read as "an arcane embedding". Heather could write *that* version from the plain one, and then we are at the third way, with more than we need.

## 3. Second way: the calls as a value, like `::loop`

A round of a loop is a value: "done, with this result" or "go on, with this state". So one can count rounds. The same works for a function that calls itself. What one call does is

```heather
inductive Calls<S, R>(size: S → ℕ, s: S) {
    done(result: R),
    call(t: S, less: size(t) < size(s), then: R → Calls<S, R>(size, s)),
}
```

*Done,* or *call yourself for `t`, and go on with the answer*. Heather would write `gcd::calls` and `merge_sort::calls` from the program, as it writes `lower_bound::loop`:

```heather
fn gcd::calls → Recursion<(a: ℕ, b: ℕ), ℕ> {
    Recursion {
        size: λ now => now.b,
        calls: λ now => if none: now.b = 0 { done(now.a) } else { call((now.b, now.a % now.b), …, λ answer => done(answer)) }
    }
}
```

`Recursion::work(calls, f, price, s)` adds up a price for every call that `s` leads to. And there is one theorem for all such functions, which is the recurrence of the textbooks: if `most(s)` pays for a call and for the calls that it makes, it pays for everything.

| | Statement | Proof |
| --- | --- | --- |
| `gcd` | `Recursion::work(gcd::calls, …, λ _ => 1, (a, b)) <= width(a) + width(b) + 1` | One says the bound and shows one step. No induction, 12 lines |
| `merge_sort` | `Recursion::work(merge_sort::calls(key), …, λ xs => if len(xs) < 2 { 0 } else { len(xs) }, xs) <= n * ⌈log₂ n⌉` | One step: `n + a * ⌈log₂ a⌉ + b * ⌈log₂ b⌉ <= n * ⌈log₂ n⌉` for the halves `a` and `b`, 14 lines |

All of it is in [calls.hthr](../../examples/loops-sketch/counting/calls.hthr), with 60 lines that would go into the library.

**It is beautiful for `gcd`, and misses the point for `merge_sort`.** It counts calls, and we asked for comparisons. What a call does itself is the `price`, and a person writes it: "a call merges `len(xs)` elements". If `merge` compares twice, nobody notices, as today.
The statement is also hard to read: it says how one counts, and not what.

## 4. Third way: Heather writes the count from the program

This is what a person writes today, but Heather writes it:

```heather
count K.le in merge_sort as comparisons;
count % in gcd as divisions;
```

**In the program:** nothing. The line stands beside the theorem about it, also in another file and for a program of somebody else, such as `gcd`.

**What Heather makes of it** is an ordinary function, which one can look at and compute with:

```heather
fn gcd::divisions(a, b: ℕ) → ℕ decreases b {
    if b = 0 { 0 } else { 1 + gcd::divisions(b, a % b) }
}
```

For merge sort these are the 14 lines that are in the file now. Heather leaves out what is 0. `merge_sort` calls `merge`, so `merge::comparisons` comes with it.

**In the statement** one sees what is counted, and in which program:

```heather
theorem gcd_divisions(a, b: ℕ, h: b <= a): gcd::divisions(a, b) <= width(a) + width(b)
```

**The proof** follows the program, as all other proofs about it do. This is the whole proof, in [written.hthr](../../examples/loops-sketch/counting/written.hthr):

```heather
rw(gcd::divisions);
if none: b = 0 { by omega } else {
    have smaller := mod_lt(a, b, by omega);
    have ih := gcd_divisions(b, a % b, by omega);
    have shorter := width_mod_lt(a, b, by omega, h);
    by omega
}
```

The proofs in `merge_sort.hthr` stay as they are, word for word.

**If the program changes,** the count changes with it. With the `merge` that compares twice, the last branch would be `2 + …`. I tried that too: `merge_comparisons` fails with a counterexample from `omega`, at the bound that isn't true any more, and the example with ten cards says that it isn't 23.

### The rules

This is all that one has to believe. The kernel doesn't check it, because there is nothing that it could compare the count with (§2):

| In the program | It counts |
| --- | --- |
| a variable, a number, a constructor | nothing |
| `f(a, b)` | what `a` and `b` count, then `f::comparisons(a, b)` if `f` can get to what is counted, and 1 if `f` is what is counted |
| `let x := a; b` | `a` once, however often `x` is used, and then `b` |
| `if c { a } else { b }`, `match` | `c`, and the branch that is taken. In `p && q` it counts `q` only if `p` holds |
| `while`, `for` | `Loop::work`, with what a round counts as the price |
| a call of the function itself | its own count |
| proofs, types, and what stands behind `decreases` | nothing |

- **It counts what stands in the program,** before anything is opened. `x < y` on a `Compare` asks for `y <= x` inside, but in the program it is one `<`. Whoever wants both signs says `count K.le, K.lt in …`.
- **`K` is the one of `merge_sort`.** `len(xs) < 2` compares numbers, and isn't counted. If `merge_sort` calls `merge` with its own `K`, it is counted there too, and otherwise not.
- **A function that is handed on,** as in `xs.map(f)`: if `f` can get to what is counted, `List::map` needs a count that takes the one of `f`. That comes later. Until then Heather refuses with this reason, and never says a number that is too small.

It gives loops something, too. "Each round of `lower_bound` compares once" is a sentence in a comment today. With `count K.lt in lower_bound as comparisons;` it is part of what is counted.

### What builds it

`decreases` already leaves the body of each such function where others can read it, as `gcd#step`, with the call of itself as a variable. [`by read`](../native/compiler-design.md#7-reading-a-function) starts from it when it makes machine code, and works for functions of other files. The count goes the same way through the same body, and is simpler: it makes
an ordinary function, and has nothing to prove but that it ends. That proof is the one of the program, since it makes the same calls.

It belongs into the elaborator, so it isn't mine to build. [The issue](../../issues/count-a-program-from-its-text.md) has the order: first `merge_sort` and `gcd`, then loops, then functions that are handed on.

**How to test it,** without trusting the same rules twice: the old way of §2 counts by itself, since each question goes through it. For ten programs, written by hand with a lent counter, both have to give the same number for lists of ten elements.

## 5. A fourth way, for another question

One can write merge sort with no order in its type. Then it can't compare, and has to ask:

```heather
fn merge_sort::asking<A, K>(key: A → K, xs: List<A>) → Method<K × K, Bool, List<A>>
```

A `Method` is *done* or *ask, and go on with the answer* ([methods.hthr](../../lib/std/cost/methods.hthr)). The theorem `merge_sort_is` says that for every order it gives what `merge_sort` gives, and that it asks as often as `merge_sort::comparisons` says ([asking.hthr](../../examples/loops-sketch/counting/asking.hthr)).

**This is as much as a theorem can say about a count.** The method can't cheat, since each comparison has to be asked for. So the list *can* be sorted with that many questions, for every order, and the count isn't too small for all programs with this result. It still doesn't say that *this* program asks no more often.

**It isn't a way to count:** it is the program a second time, 17 lines, and 49 more to prove that it does the same. And `gcd` can't be written like this. If somebody else answers what `a % b` is, nothing says that the answer is smaller than `b`, so nothing says that it ends.

**What it is good for** is the other direction: "no method needs fewer". For binary search that is proved. For sorting, `log₂(n!)` would be a statement about all values of the type `Method<K × K, Bool, List<A>>`.

## 5½. A variant of the third way: a list, and not a number

Minus, 2026-12-24, on the third way: "In some ways this is just ability to work with high level syntax tree but without funext getting in the way... unsure on this whole setup", and "I'm just generally uneasy". So this is open.

**It isn't funext.** Heather has none ([the trust base](../trust-base.md)). `no_count` has the proof `Refl()`: the kernel computes, and a `let` that nobody uses is gone. To tell the two programs apart, computing would have to change what something is.

**What Heather could write instead** is what the program asks on its way, beside its result:

```heather
struct Trace<Q, R> { result: R, asked: List<Q> }

theorem look: merge::trace(λ(n: ℕ) => n, [1, 4], [2, 3]) = Trace { result: [1, 2, 3, 4], asked: [(1, 2), (4, 2), (4, 3)] } { Refl() }

theorem merge::trace_is<A, K: Compare>(key: A → K, xs, ys: List<A>): (merge::trace(key, xs, ys)).result = merge(key, xs, ys)
```

- **The kernel checks the result** (`trace_is`). A generator that takes a wrong branch is found out. A question that is missing from the list, or stands there twice, isn't.
- **One can look at it,** and see which questions they are. A number can't be looked at.
- **Counting is `len`,** and needs no new word in the language. Other questions about the same list are possible: that a search looks at each byte once, or that no question depends on a secret.

[trace.hthr](../../examples/loops-sketch/counting/trace.hthr) has it by hand for `merge`, with a bound, and for a `merge` that looks twice.

## 5¾. The general form: a language that somebody makes up

Minus, the same evening: "computational complexity is considering 'compiled to this particular abstract IR', so how do we give a high-value general way to compile particular functions to your custom IR. So then you can do varying sorts of cost-models high above CPU-land?" And: "the mathematical reality is real and functions referenced are real".

**The compiler has no trouble with two texts of one function,** because it never speaks about the text. `Native(merge)` is a value: machine code, with a proof that it computes `merge`. `merge_twice` is the same function, so either code is code for both. The time is a statement about the code.

**Complexity can be said the same way:** *there is a program in this language that computes `merge`, and it costs at most this*. That is about the function, so equal functions may share it, as in the textbooks, where a problem is in P and not a text. The text only helps to find the program.

[languages.hthr](../../examples/loops-sketch/counting/languages.hthr) has it for `merge`, and all of it checks:

```heather
struct Language { Gives: Type → Type, done: ∀ A: Type, A → Gives(A), then: ∀ A, B: Type, Gives(A) → (A → Gives(B)) → Gives(B) }

fn merge::program<A, K>(L: Language, before: K → K → L.Gives(Bool), key: A → K, xs, ys: List<A>) → L.Gives(List<A>)

theorem merge::program_is<A, K: Compare>(key: A → K, xs, ys: List<A>): merge::program(plain, le, key, xs, ys) = merge(key, xs, ys)
```

- **One program for every language that has a `before`.** In `plain` it is `merge` itself, and the kernel checks it. In `priced` it gives a number beside the result, in `traced` the list of §5½.
- **It can't cheat.** `K` has no order here, so the only way to an answer is to ask.
- **A reduction is a program too.** `earlier` compares two dates with at most two or three questions about numbers. Give it to `merge::program` as its `before`, and the price is in numbers.

**Open:**

1. **What is free?** Here building a list costs nothing. A language has to say what costs, and Heather should name in the statement what was taken as free. Where numbers are the real ℕ, a program could compute `a % b` by itself and not ask.
2. **`gcd`** ends because `a % b < b`. So an answer has to come with what it means. Not tried.
3. **Theorems about all programs of a language,** such as "no program needs fewer", want a program as data. `Method` (§5) is that, and leads to every other language. How the two fit together isn't written down.
4. **Who writes `merge::program`?** `by read` goes through a function in the same way, and what to do with each part is said by theorems of the library (`register native`). It knows one language. Rules for each language would be the general form. That is large, and by hand one can learn first what it has to do.

### A class can work it out from the parts

Tried on parsers on 24 December, and it carried further than expected. A class says what there is to know of a program, and there is one instance for each way to put programs together. The search for instances reads the program as it is written, also through names, and works out the data and the proof at the same time. [instances.hthr](../../crates/k1-cli/tests/instances.hthr) has it for a small machine that asks and goes on with the answer:

```heather
class Costs(m: Machine, steps: ℕ) { }

inst fn costs_then({ m: Machine }, { next: ℕ → Machine }, { a, b: ℕ },
    inst first: Costs(m, a), inst rest: ∀ n: ℕ, Costs(next(n), b)) → Costs(then(m, next), a + b)

theorem names_are_seen_through: cost(six()) = 6 { Refl() }
```

Nobody writes the 6. There `Costs` has no field, so nothing says that the number is right. In [parse_reader.hthr](../../examples/compiler-sketch/parse_reader.hthr) the class has the proofs too. For a grammar it finds which texts are read, and proves that these are read and no others.

- **What that gives for question 4.** "This function has a program in `L`, and it costs at most this" can be such a class, with rules for `if`, for a call and for `then`. The rules belong to the language, and nobody writes the program. That isn't tried.
- **It goes by the text,** and that's no contradiction to the section below. What it finds is a statement about the function, as `Native(merge)` is. The text only decides whether it is found.
- **What it can't do yet:** a loop or a function that calls itself needs a rule with an induction, and parsers don't have one either. And what a class tells has to be the same for every answer, so a cost that depends on the data needs a bound, or a function in place of the number.

### What connects a program with its function

Minus, a little later: is it a fundamental issue, that compiling and complexity relate to an embedding, and not to the program itself? And would an elaborator in Heather resolve it?

**There is a way from a text to its function, and none back.** What a text means is a function of the text. What the text of a function is can't be asked: `merge` and `merge_twice` are one function, so anything that takes a function says the same of both (§2). This is so in every language in which equal things can replace each other, and it isn't a gap in Heather.

**So a statement starts from the program, and not from the function.** Here is a program `p`, as a value. This is what it means, and this is what it costs. The function in it is the real one, and no copy: `Native(merge)` has a proof about `merge` itself. Only `p` is built. For machine code that is all one wants, since `p` is what runs.

**What it can't say:** "and `p` is what stands in the file". A person sees that, or believes the elaborator.

**With an elaborator in Heather the text is a value too,** and there is a start: [`lib/k1`](../../lib/k1/README.md) reads a text and makes a term of it, for a fragment. Then "this text means `merge`" is a theorem, and "this text compares at most so often" is one about the text. Two things stay:
- That this value is the text in the file. It's a comparison of two texts, so nothing is left to understand in it.
- Heather can't say in itself what *every* text of Heather means, or it would prove itself consistent (Gödel). For a large part of it, it can.

**What can be proved of an elaborator in Heather, down to its machine code.** Its input is a text, and its output is what the kernel gets: a list of declarations.
- *The machine code does what the Heather function says.* `heather build` proves this for each program, so also for that one.
- *A text gives these declarations* is then a theorem about a function: `elaborate(text) = declarations`.
- *The one in Rust gives the same.* Rust has no meaning in Heather, but its machine code has: the bytes of the compiled program run on our model of the processor. So this can be a theorem about two programs in machine code, or about the bytes of one and a function in Heather. Minus, 2026-12-24: "compile the Rust down to the assembly, since we have a detailed model of assembly […] Compare behavior with proofs. An initial implementation can more closely match Rust and provide similar API surface to make this easier." [The design](../native/verified-drop-in-equivalence-design.md) is older than this compiler, and [the note](../../work/linux-replacement.md) says where to begin. For something as large as the elaborator it goes routine by routine. Until then both can be run on every file of the library, and give the same bytes to the kernel or not.
- *The gap that stays* is what the first machine code was made with. If the new elaborator reads its own text and gives its own declarations again, and the small kernel checks them, little is left of it.

It needs programs that change large tables in place, with memory that grows, so it comes after `Vec` and the hash table.

**Nobody should have to read `merge::program`,** no more than machine code. One reads `merge`, and the statement.

## 6. Side by side

| | From outside | Calls as a value | **Heather writes the count** | A method that asks |
| --- | --- | --- | --- | --- |
| The program stays as it is | yes | yes | **yes** | it is written again |
| A person writes | | a price for each call | **one line** | the program again, and that it is the same |
| Counts comparisons | impossible | no, calls | **yes** | yes |
| `gcd` | impossible | yes | **yes** | no |
| The statement | | hard to read | **`merge_sort::comparisons(key, xs) <= …`** | `m.questions(at_most) <= …` |
| `merge` compares twice | | nobody notices | **the bound fails** | nobody notices |
| One has to believe | | that Heather reads the calls right, and the price | **the seven rules** | nothing |
| Has to be built | | in the elaborator, and 60 lines in the library | **in the elaborator** | nothing |

## 7. Recommendation

1. **Build the third way,** `count … in … as …`. Until then `merge_sort.hthr` keeps its two functions, with a comment that they are copied by hand.
2. **Don't build the second.** Where a proof wants a recurrence, [recurrence.hthr](../../lib/std/cost/recurrence.hthr) has the theorems, and `merge_sort::comparisons` fits into them.
3. **Keep the fourth** for "nothing better exists".

**How it fits with the rest:** the complexity of a method is counted in the program as it is written, by this. What a compiled program costs is counted in the code that the compiler has for it, by `time_le`. ([Not yet in the bytes](../../issues/time-of-the-bytes.md).) Neither is derived from the other.

## 8. How others do it

- **Isabelle** has the third way. [`time_fun f`](https://isabelle.in.tum.de/library/HOL/HOL-Library/Time_Manual.html) reads the definition of `f` and defines `T_f`, which counts the calls of functions. The functions that `f` uses have to be timed before. For `map` it makes a `T_map` that takes the time of the function it is given. The user can't choose what is counted.
- **Lean's cslib** counts in the program: [`TimeM`](https://shreyas4991.github.io/Algolean/docs/Cslib/Algorithms/Lean/TimeM.html) is a result with a number, and the program says `tick`. Its documentation says that the number isn't checked, and that the user has to see to it that the ticks are right. This is our problem from §1, inside of the program.
  In [the discussion about it](https://leanprover-community.github.io/archive/stream/513188-CSLib/topic/Proposal.20on.20Time.20Complexity.html) others proposed a monad of questions, which is the fourth way.
- **Danner, Licata and others** [get the recurrence from the program](https://www.seas.upenn.edu/~jwc/assets/icfp20.pdf), by a translation that gives the cost beside the value. They prove on paper that it bounds what a program does. For us that would be a theorem about the elaborator.

## Questions

**204.** Should Heather write the function that counts? *Recommended by the costs session: yes, the third way. The coordinator would rather have the general form of §5¾.* **Answered: not now, see the status.**

And how should the line read? The words are open. Three that would work:

- `count K.le in merge_sort as comparisons;` *Recommended.* It says what, where and under which name.
- `fn merge_sort::comparisons { by count(K.le) }`, like `fn mix::native → Native(mix) { by read }`. No new word, but it is the name that says which program is meant.
- No line, and `(count K.le in merge_sort(key, xs)) <= …` in the statement. Then the function has no name that a proof could open.
