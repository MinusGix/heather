# How much work a program does

Status: built 2026-12-24, in [lib/std/cost](../../lib/std/cost/README.md). What is left and the questions for Minus are at the end.

## In short

- **What a function returns says nothing about its work.** So its cost can't be a function of the function. This is a theorem, see §1.
- **What is counted is lent.** A sort is given the comparison, `merge_sort(&mut before, xs)`, and calls it. A program lends one that only compares. A theorem
  lends one that also counts. It is the same `merge_sort` both times.
- **Loops are counted from outside.** A `while` in `f` is a value, `f::loop`. How many rounds it makes and what they cost are functions of that value, so the program stays as it is.
- **No effects, no second kind of function, and no change to the language.**
- **What this can't see:** work that is neither lent nor in a loop, and seconds. For those there is the compiler's own language (§6), later.

| Proved about the function that one runs | |
| --- | --- |
| [merge sort](../../lib/std/cost/merge_sort.hthr) | the result is sorted, has the same elements, and takes at most `n * ⌈log₂ n⌉` comparisons |
| [binary search](../../lib/std/cost/binary_search.hthr) | what is in the list is found, with at most `log₂ n + 1` comparisons |
| [a growing vector](../../lib/std/cost/growing_vector.hthr) | `n` pushes copy fewer than `2 * n` elements |
| [a binary counter](../../lib/std/cost/binary_counter.hthr) | counting to `n` flips fewer than `2 * n` bits |
| [Euclid's algorithm](../../lib/std/cost/euclid.hthr) | at most as many rounds as the two numbers have binary digits together |
| [union-find](../../lib/std/cost/union_find.hthr) | `find` climbs at most `log₂ n` steps |

## 1. The problem

```heather
fn once(x: ℕ, slow: ℕ → ℕ) → ℕ { let y = slow(x); y + y }
fn twice(x: ℕ, slow: ℕ → ℕ) → ℕ { slow(x) + slow(x) }

theorem same: once = twice { Refl() }
```

`twice` does twice the work. But as functions the two are equal, and Heather sees that by looking. So `cost(once) = cost(twice)`, whatever `cost` is. The memory design met
the same trap ([§4 there](../native/memory-design.md#4-traps)): two equal functions can need different amounts of room.

There are four ways out. One can make the work part of what the function does (§2), describe it with a second function (§4), put it into the result's type (§5),
or ask the code and not the function (§6). I followed merge sort, binary search and the growing vector through each.

## 2. Lending what is counted

If `slow` is lent, a call may change it:

```heather
fn once<F: Operation<ℕ, ℕ>>(slow: &mut F, x: ℕ) → ℕ { let y = slow.call(x); y + y }
fn twice<F: Operation<ℕ, ℕ>>(slow: &mut F, x: ℕ) → ℕ { let y = slow.call(x); let z = slow.call(x); y + z }
```

Now they are different functions. If one lends them a counter, it says 1 after the first and 2 after the second. An `Operation` is anything that takes an `X`, gives a `Y` and
may remember that it did. There are two everyday ones, and a program can have its own:

```heather
class Operation<F, X, Y> { call: &mut F → X → Y }

struct Plain<X, Y> { does: X → Y }              // calls the function, and stays as it is
struct Counting<F> { does: F, calls: ℕ }        // hands the call on to `does`, and adds 1
```

### Merge sort, all the way

This is the program. `before.call((y, x))` asks whether `y` goes before `x`:

```heather
fn merge<A, F: Operation<Pair<A, A>, Bool>>(before: &mut F, xs, ys: List<A>) → List<A> decreases len(xs) + len(ys) {
    match xs {
        Nil => ys,
        Cons(x, more) => match ys {
            Nil => xs,
            Cons(y, rest) => if before.call((y, x)) { Cons(y, merge(&mut before, xs, rest)) } else { Cons(x, merge(&mut before, more, ys)) },
        },
    }
}
```

**1. It runs.** `merge_sort(Counting { does: Plain { … }, calls: 0 }, [5, 2, 8, 1, 9, 3, 7, 4, 6, 0])` computes to the sorted list, and a counter at 23. The kernel does that, by `Refl()`.

**2. One says what a call costs.** A `Meter(spent, price)` says how to read off an operation what it has cost so far, and that a call with `x` adds at most `price(x)`:

```heather
struct Meter<X, Y, F: Operation<X, Y>, K: OrderedRing>(spent: F → K, price: X → K) {
    each: ∀ f: F, ∀ x: X, spent(F.call(f, x).snd) <= spent(f) + price(x)
}
```

For a counter, `spent` is the number of calls and `price` is 1. Costs can be in any ordered ring `K`, so a price can also be 2.5 nanoseconds.

**3. The theorem is about every operation that can be lent,** so also about the one that the program uses:

```heather
theorem merge_sort_cost<A, F: Operation<Pair<A, A>, Bool>, K: OrderedRing>(…, meter: Meter(spent, λ _ => price), …, before: F, xs: List<A>): {
    let was = before;
    let _ = merge_sort(&mut before, xs);
    spent(before) <= spent(was) + K.of_nat(len(xs)) * K.of_nat(len(xs).log2_up()) * price
}
```

**4. In whole numbers,** for a counter that starts at 0, this is the sentence that one wants to read: `counting.calls <= len(xs) * len(xs).log2_up()`. For ten cards that is 40, and it was 23.

**5. Counting changes nothing.** `merge_sort(Counting { does: before, calls: 0 }, xs).fst = merge_sort(before, xs).fst`, for every `before` (`merge_sort_counted`). More generally, two operations are `Alike` if
they answer every list of questions in the same way. Then they sort to the same list, and are alike afterwards.

"In the same way, in every state" would be too much to ask. The state of a `Plain` is its function, so that would say that all functions are equal. The first version of this theorem asked for
it, and said nothing about `Plain`.

**6. The result is right.** Here the operation has to promise something about its answers. `Answers(before, less)` says that it answers every list of questions `xs` with `map(xs, less)`, whatever it remembers. `Comparison(le, less)` says
that `less` compares by the order `le`:

```heather
theorem sorted_merge_sort<A, F: Operation<Pair<A, A>, Bool>>({ le: A → A → Sort }, { less: Pair<A, A> → Bool }, order: Comparison(le, less), before: F, answers: Answers(before, less), xs: List<A>):
    Pairwise(merge_sort(before, xs).fst, le)

theorem perm_merge_sort<A, F: Operation<Pair<A, A>, Bool>>(before: F, xs: List<A>): Perm(A, xs, merge_sort(before, xs).fst)
```

The second has no assumption at all. Also an operation that answers at random gets its own elements back. `le` needn't be the order of the numbers. `Comparison::along(age)` sorts people by age, where two may be equally old.

The proofs are short once one has a rule that says "to show something of every run of `merge`, show it of each of the four ways that a run goes on". Then the length, the cost, the same elements and the order are four uses of one rule.
Today that rule is written by hand, about 30 lines for `merge` and 20 for `merge_sort`. Heather could make it from the function (question 192).

### Binary search, and the vector

*Binary search* has the same type of operation, one call in each round, and halves what is left. `log₂ n + 1` comes out of the induction at once.
If the list is sorted and the operation answers like its order, the result is the place where `key` belongs: all before it goes before `key`, and nothing from there on does (`search_place`). So a `key` that is in the list is found (`search_finds`).

*The vector* is lent the copying of one element. `push` makes room if the buffer is full, and `larger` copies:

```heather
fn push<A, F: Operation<A, A>>(copy: &mut F, v: &mut Vec<A>, x: A) {
    make_room(&mut copy, &mut v, x);
    v.buffer := replace(v.buffer, v.size, x);
    v.size := v.size + 1;
}
```

| push | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | together |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| copies | 0 | 1 | 2 | 0 | 4 | 0 | 0 | 0 | 8 | 15 |
| places | 1 | 2 | 4 | 4 | 8 | 8 | 8 | 8 | 16 | |

One push can copy everything. Together they don't, and the proof is a potential: `saved(v) = 2 * size - places` is what earlier pushes paid ahead. Each push pays 2, and that covers its copies and what it adds to `saved`.
[amortized.hthr](../../lib/std/cost/amortized.hthr) has the lemma that turns such a step into a bound on a loop.

### What it can't do

- **Only what is lent is counted.** `merge_sort` also takes lists apart with `take` and `drop`. That is `n` steps on each level, and the theorem doesn't mention them. The same is true of reading `xs[middle]` in a list. So a theorem says
  "at most so many comparisons", and never "so much work". Whoever reads the program has to see that nothing else in it is expensive.
- **Operations of the language aren't lent.** `a % b` in Euclid's algorithm is no call of anything. There one counts rounds (§3).
- **Today a program can hide a call.** `let mut spare = f; spare.call(x)` calls a copy, and the caller's counter stays at 0. With Rust's rule, which the
  [ownership design](../language/ownership-k1-design.md) has now, `spare` is the same place as `f`, so the call counts. Until that is checked, it's something to look for.
- **The parameter shows.** A sort that is lent its comparison is what Rust's `sort_by` is. For a sum that is lent its addition, it's a high price for a theorem. I'd do it for what is expensive in the program at hand: comparisons, copies, reads of a disk.

## 3. Loops, counted from outside

Euclid's algorithm lends nothing:

```heather
fn euclid(a, b: ℕ) → ℕ {
    let mut a = a;
    let mut b = b;
    while 0 < b decreases b {
        let rest = a % b;
        a := b;
        b := rest;
    }
    a
}
```

But the loop is a value, `euclid::loop: Loop<S, R>`. It has the step from one state to the next, and it isn't the same as the function that it computes. So two loops with the same result can differ, and a function of the loop may ask how it works:

```heather
fn Loop::round_count<S, R>(l: Loop<S, R>, s: S) → ℕ
fn Loop::work<S, R, K: OrderedRing>(l: Loop<S, R>, price: S → K, s: S) → K        // `price(s)` for each round, added up
```

Both are written with `Loop::watched(l, watch)`, which makes the same rounds as `l` and lets somebody watch. `Loop::watched_result` proves that the result stays the same.

`round_count(euclid::loop, (1071, 462))` computes to 3. The theorem says that it is at most `width(a) + width(b)`, the number of binary digits, because each round makes that sum smaller. One gives `Loop::round_count_le` two things: how many rounds are left at most in a state,
and an invariant. What stands behind `decreases` is always a bound already (`Loop::round_count_le_measure`), but often a bad one: here `b`, which is 462.

*Limits:* only loops, no functions that call themselves. And a loop inside a loop has its rounds in the price of the outer one, which one has to write.

**Lending and loops belong together.** The first counts what a program calls, wherever it does so. The second counts rounds, whatever they do. Four of the six programs above are lent an operation, and Euclid's is a loop.

**The sixth, union-find, was in the library already,** and shows a third way for functions with a budget. `uf_walk(n, parents, i)` climbs until it is at the root, or until its budget of `n` steps is used up. The file writes the number of steps as a function next to it. That alone would be §4 by hand.
But `walk_enough` connects the two: a walk with a budget of only `log₂ n` finds the same root. That is a theorem about `uf_walk` itself.

## 4. A second function for the cost

Isabelle's `time_fun` makes this from the source of `merge_sort`, and a person writes the theorem about it:

```heather
fn merge_sort::cost(xs) → ℕ {
    if len(xs) < 2 { 0 } else {
        let half = len(xs) / 2;
        cost(take(xs, half)) + cost(drop(xs, half)) + merge::cost(merge_sort(take(xs, half)), merge_sort(drop(xs, half)))
    }
}
```

| | |
| --- | --- |
| Merge sort, binary search | Good. The cost is a recurrence as in a book, and the program needs no extra parameter |
| The vector | `push::cost(v, x)` is 0 or `size`. Summing over a loop needs the potential as before |
| What it counts | Whatever the generator is told: comparisons, `%`, each call. So it could also count what §2 can't |

*Against it:* the theorem is about `merge_sort::cost`, and nothing that the kernel checks connects that to `merge_sort`. If the generator forgets a call, all proofs go on working. §1 says why no theorem can make the connection: there
is none between a function and its work. One has to believe the generator, or read what it made.

*What I would take from it:* a generator that writes the lent form. From `sort(xs)` with `<` in it, it makes `sort_with(&mut less, xs)`, and the proof that lending `Plain` gives `sort(xs)` back. Then the kernel checks that the two belong together.
That can come later, and everything in `lib/std/cost` stays as it is.

## 5. A type of steps

In [calf](../papers/2107.04663.pdf) and its successor decalf, a program that costs something has the type `Steps<A>`, and `step(1); …` says so:

```heather
fn merge(before, xs, ys) → Steps<List<A>> {
    …
    step(1);
    let tail <- merge(before, xs, rest);
    return Cons(y, tail)
}
```

| | |
| --- | --- |
| Merge sort, binary search | One `step(1)` before each question. The bound is the same recurrence as in §2 |
| The vector | `step(1)` for each element in `larger`. Then `push` and everything that pushes have the type `Steps<…>` too. The potential is the same |
| What it counts | What the author marks |

It is the cleanest of the four on paper. The cost is part of the program, and the theory has two views of it: one in which steps count, and one in which they are gone, so that behaviour can't depend on cost.

*Against it:* every function that calls a function with steps has steps itself. `map` needs a second version, and so does everything in the library that one wants to use. That is the second kind of function that Minus decided against, and that the
[memory design](../native/memory-design.md#why-still-not) found too expensive. And `step(1)` stands where the author put it. Forget one, and the theorem is about fewer steps than there are.

**What it does better:** a function that is handed another function has the cost of its argument in the type. In §2 one lends the argument, which says the same in more words.

**Its two views exist here without a new kernel rule.** `Plain` is the view without cost and `Counting` the one with it, for one program. That behaviour doesn't depend on cost is a theorem for each function, like `merge_sort_counted`, and not one rule for all.
I see no reason here to change the decision against effects.

That answers the three points of [cost-aware-semantics](../../issues/cost-aware-semantics.md): the two views need no new rule, a cost theorem speaks of every operation that can be lent and every input, and merge sort is the worked example.

## 6. Counting in the compiled code

The compiler has a language of its own, in [lib/native](../../lib/native), where a program is data: operations, tests, loops and calls. There a cost is an ordinary function again, `Cost(model, code, values)`, since two different codes are different
data. [§9 of the compiler design](../native/compiler-design.md#what-a-cost-model-can-prove) plans it.

For Euclid's loop, a round is one test, one division and two moves. In a model that says 40 for a division and 1 for the others, the theorem for two numbers of 64 bits would be like this (nothing of it is built):

```
Cost(model, code(euclid), (a, b))  <=  43 * rounds + 1        with  rounds <= 128
```

| | |
| --- | --- |
| Merge sort | Not yet: the compiler doesn't read programs that take lists apart, and none that call what they are lent |
| Binary search, the vector | Not yet, for the second reason. Without the parameter they are in reach, once references are compiled |
| What it counts | Everything that happens, also `%` and `xs[i]` |

*Against it as the only way:* the number changes with each version of the compiler, a proof is about code that nobody wrote, and it is far from "at most `n * ⌈log₂ n⌉` comparisons". And [the model of a processor](../native/performance-models-design.md) gives cycles
that depend on what came before, so there is no fixed price for an operation. Universal theorems need the simple models.

**It joins with §2 and §3 and doesn't replace them.** The number of rounds and calls depends on the algorithm, and is proved about the source. What one round costs depends on the compiler, and there a program can add it up. Together they give `time <= a * calls + b`.

## 7. Work, room and time

Three designs look at the same programs. This is how the growing vector looks in each:

| | Work | Room | Time |
| --- | --- | --- | --- |
| What is counted | copies | words asked for and given back | cycles |
| Where it is | in the source: `copy` is lent | in the code before it is optimized | in the code after it |
| The theorem | `calls < 2 * n` | `needs(fill(n)) <= 3 * n + 1`, in the sketch of the [memory design](../native/memory-design.md#6-how-much-is-enough) | later |
| The proof | a potential | an invariant: after `i` pushes the vector has at most `2 * i + 2` places, and at most `3 * i + 1` were held at one time | one price for each call and each round |

They fit, for three reasons:

- **The heap is lent too,** as `h: &mut H`, and theorems there hold for every heap as they do here for every operation. A program that asks its heap by hand can be measured with a `Meter`, where `spent(h)` is the number of words that it gave.
- **Prices are numbers in any ordered ring.** A price can be a number of cycles that the third design has proved for the routine behind `call`.
- **The mathematics is shared:** sums, recurrences and growth don't know what is counted. Potentials fit whatever adds up, such as all that an arena gives.

**What is held at one time doesn't add up.** It is a maximum, so potentials don't help there, and one needs an invariant. I tried it with a vector that has only its numbers (places, need), where a full one of `p` places moves to `2 * p + 4`, as in the memory design. For six elements that needs 16, as there.
`need <= 3 * n + 1` then takes 14 lines with `either_case` and `Loop::count_rule`. The sketch in the memory design took about 60, but it also has the list of requests, which my model leaves out.

## 8. The mathematics

All of it is in `lib/std/cost` and doesn't depend on §2. It holds in any ordered ring, and harmonic sums need a field.

| File | |
| --- | --- |
| [log2](../../lib/std/cost/log2.hthr) | `log₂` on ℕ, rounded down and up, and the number of binary digits |
| [sums](../../lib/std/cost/sums.hthr) | arithmetic, geometric and harmonic sums, and sums of logarithms |
| [growth](../../lib/std/cost/growth.hthr) | `BigO(f, g)` has its factor and its start as fields, so one can compute them and use the bound at a given `n` |
| [recurrence](../../lib/std/cost/recurrence.hthr) | divide and conquer with its three cases, and seven common recurrences |
| [amortized](../../lib/std/cost/amortized.hthr) | potentials |

**Why a ring, and not ℕ?** A potential goes down, so a proof subtracts, and `linarith` works in a ring. At the end one line goes back to ℕ (`le_of_of_nat`).

**Why no classical "for large `n`"?** `3 * n ^ 2 + 100 * n + 500` is O(`n ^ 2`) with factor 603 from 1 on, and with factor 4 from 105 on. Both are values of `BigO`. A theorem that says only that there is some factor can't tell anybody whether `n = 1000` is fast enough.

## Decided against

| | Why |
| --- | --- |
| `cost(f)` for a function `f` | §1: false for `once` and `twice` |
| A counter in a hidden global place | Then a function's value depends on something that it doesn't mention |
| Counting every step of the kernel's evaluation | It says how long a proof takes to check, and nothing about compiled code |
| A class only for comparisons | It was the first version. The vector needs copies and the counter needs flips, so it became `Operation` |
| Bounds in ℕ throughout | `omega` doesn't multiply two unknowns, and a potential needs subtraction |
| One theorem `Refl()` for each `n` | Good as an example, and no bound for every `n` |

## What is left

- **What the vector holds.** That it holds what was pushed is shown by an example, and not proved.
- **`merge_sort(before, xs).fst = xs.sort()`,** where `sort` is the one of `std::finite`, which isn't on `master` yet. With `Comparison` for every `A: Compare` it follows from `List::sort_unique`, `perm_merge_sort` and `sorted_merge_sort` in one line. I checked that against its branch.
- **That equal elements keep their order.** `merge` takes from the left list unless it has to take from the right one, so they do. It isn't proved.
- **Operations in any universe.** `class Operation<F: Type, X: Type, Y: Type>` keeps to the lowest one because of [an error that is repaired on `claude/next`](../../issues/import-fails-if-a-proof-fixes-a-universe.md). When that is on `master`, the three `: Type` and their comment can go.
- **Long sequences in a union-find.** Each `find` climbs at most `log₂ n` steps. Because `find` shortens the way for later ones, many of them need far fewer together. That proof is long and isn't here.
- **Compiled programs** (§6). It waits for `Cost(model, code, values)`, and for a compiler that reads calls of something lent.
- **The rules of functions that call themselves** are written by hand (question 192).
- **More of the small kernel.** 32 of the proofs take it more than 20 million steps, mostly because of [one known cost](../../issues/small-kernel-repeats-shared-terms.md). Those rest on the fast kernel alone.

## Questions for Minus

**190. Is lending what is counted, with loops counted from outside, the way for Heather?** The rest of the library would follow it, as in the three programs of §2.

- (a) Yes. *Recommended.*
- (b) The second function of §4, made by the elaborator.
- (c) Only bounds on compiled code (§6).

**191. What does everybody else call?** `merge_sort(&mut before, xs)` is for whoever has a comparison of their own. For the others:

```heather
fn sort(xs: List<ℕ>) → List<ℕ> {
    let mut before = Plain { does: λ(p: Pair<ℕ, ℕ>) => leb(Succ(p.fst), p.snd) };
    merge_sort(&mut before, xs)
}
```

- (a) Both, and the plain one is made like this. All that is proved about `merge_sort` holds for it. *Recommended,* for the few functions where the number of calls matters.
- (b) Only the plain one, with the lent form in a file for proofs. Then nobody can lend a comparison of their own, such as one that reads a file.

**192. Should Heather make the rule of a function that calls itself?** For `merge` it would be `merge::rule`: "to show `Run` of every call, show it of each way through the body, and assume it of the calls inside". By hand it is a quarter of `merge_sort.hthr`, and every such function needs one.

- (a) Yes, with `f_eq`, which is made already. *Recommended.* It helps every proof about a recursive program, not only those about cost.
- (b) No, write it where it's needed.

**193. Shall `⌈log₂ n⌉` be written like that?** Today it is `n.log2_up()`, and `n.log2()` for `⌊log₂ n⌋`.

- (a) Names for now, and brackets for rounding once the reals have a floor, so that `⌊x⌋`, `⌈x⌉` and `⌈log₂ n⌉` come together. *Recommended.*
- (b) `⌈log₂ n⌉` now, for ℕ only.
