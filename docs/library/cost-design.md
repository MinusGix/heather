# How much work a program does

Status: counting questions and rounds is built, in [lib/std/cost](../../lib/std/cost/README.md). The running time of compiled code is [proposed](#is-that-the-real-complexity), and is to become the main way.

## In short

- **What a function returns says nothing about its work.** So its cost can't be a function of the function. This is a theorem, see §1.
- **What is counted is lent.** A sort is given the comparison, `merge_sort(&mut before, xs)`, and calls it. A program lends one that only compares. A theorem
  lends one that also counts. It is the same `merge_sort` both times.
- **Loops are counted from outside.** A `while` in `f` is a value, `f::loop`. How many rounds it makes and what they cost are functions of that value, so the program stays as it is.
- **No effects, no second kind of function, and no change to the language.**
- **What this can't see:** work that is neither lent nor in a loop. So it isn't the running time. That comes from the compiler's own language ([below](#is-that-the-real-complexity)), for ordinary functions with nothing handed in.

| Proved about the function that one runs | |
| --- | --- |
| [merge sort](../../lib/std/cost/merge_sort.hthr) | the result is sorted, has the same elements, and takes at most `n * ⌈log₂ n⌉` comparisons |
| [binary search](../../lib/std/cost/binary_search.hthr) | what is in the list is found, with at most `log₂ n + 1` comparisons |
| [a growing vector](../../lib/std/cost/growing_vector.hthr) | `n` pushes copy fewer than `2 * n` elements |
| [a binary counter](../../lib/std/cost/binary_counter.hthr) | counting to `n` flips fewer than `2 * n` bits |
| [Euclid's algorithm](../../lib/std/cost/euclid.hthr) | at most as many rounds as the two numbers have binary digits together |
| [union-find](../../lib/std/cost/union_find.hthr) | `find` climbs at most `log₂ n` steps |

## One example, from beginning to end

This is about computational complexity: "binary search asks at most `log₂ n + 1` questions". The search from step 3 on, its example and its theorem are in [binary_search.hthr](../../lib/std/cost/binary_search.hthr). The plain search of step 1 is only here, to compare.

**1. The program that everybody would write.** `search(xs, key)` says where `key` belongs in a sorted list. `low` is where the part begins that is left, and `size` is how long it is.
The proofs that each place is inside are left out here:

```heather
fn search(xs: List<ℕ>, key: ℕ) → ℕ { search_from(xs, key, 0, len(xs)) }

fn search_from(xs: List<ℕ>, key, low, size: ℕ) → ℕ decreases size {
    match size {
        0 => low,
        more + 1 => {
            let half = more / 2;
            let middle = low + half;
            if xs[middle] < key { search_from(xs, key, middle + 1, more - half) } else { search_from(xs, key, low, half) }
        },
    }
}
```

**2. Why one can't just count its comparisons.** One would like to write `cost(search) <= …`. But a function in Heather is what it computes, and nothing else. Take a search that asks each question twice:

```heather
let first = xs[middle] < key;
let second = xs[middle] < key;
if second { … } else { … }
```

A `let` leaves no trace, so this search is *equal* to the one above, by `Refl()`, and `cost` would have to give both the same number (§1 below has the proof).
The number of questions has to be something that the program *does*, so that one can see it from outside.

**3. The one change.** `xs[middle] < key` is asked of somebody, who is handed in:

```heather
if before.call((xs[middle], key)) { … } else { … }
```

`before: &mut F` is lent to the search. `before.call((a, b))` answers whether `a` goes before `b`, and may change `before`. Rust's `sort_by(|a, b| …)` is the same idea. `F` is any type that can answer, an `Operation`.

**4. Who is handed in.** There are two for everyday use:

| | What it holds | What a call does |
| --- | --- | --- |
| `Plain { does: f }` | a function | answers `f(a, b)`, and stays as it is |
| `Counting { does: other, calls: 0 }` | another operation, and a number | passes the question on to `other`, and adds 1 to the number |

A program hands in the first. Whoever wants to know how many questions there were hands in the second:

```heather
let less = λ(p: Pair<ℕ, ℕ>) => leb(p.fst + 1, p.snd);      // `leb` is `<=` with the answer `true` or `false`
let mut before = Counting { does: Plain { does: less }, calls: 0 };
let place = search(&mut before, [2, 3, 5, 7, 11, 13, 17, 19], 11);
place             // 4
before.calls      // 3
```

**5. What happens.** The search asks, and the counter goes up. The search knows nothing of it:

| Left | Question | Answer | `before.calls` |
| --- | --- | --- | ---: |
| 2 3 5 7 11 13 17 19 | is 7 before 11? | yes | 1 |
| 11 13 17 19 | is 13 before 11? | no | 2 |
| 11 | is 11 before 11? | no | 3 |
| nothing | | it belongs at place 4 | 3 |

**6. The theorem for every list.** `width(n)` is the number of binary digits of `n`. That is `n.log2() + 1`, except that 0 has none. For the counter it says

```heather
before.calls <= width(len(xs))        // 8 numbers: at most 4. A million: at most 20
```

It is proved for *everything* that can be handed in, with a price for each question. `spent` reads off how much it has used so far, and `meter` is the proof that one call uses at most `price`:

```heather
theorem search_cost(meter: Meter(spent, λ _ => price), …): {
    let was = before;
    let _ = search(&mut before, xs, key);
    spent(before) <= spent(was) + K.of_nat(width(len(xs))) * price
}
```

`K` is what one pays with, such as whole numbers or fractions of a second, and `K.of_nat` turns a natural number into one of those. With a counter, `spent` is `calls` and the price is 1. With a clock, `spent` is the time, and the price is the longest that a question takes.

**7. The proof,** in one sentence: a question costs at most `price`, then at most half is left, and half of a number has one binary digit less.

**8. Why this is about the program that one runs.** It is one function, `search`, for both. It can't find out what it was handed, so it asks the same questions. For merge sort that is a theorem too: with a counter around it, it returns the same list (`merge_sort_counted`).

**9. What it can't see.** Only what is handed in is counted. If the search also copied the list each time, `calls` wouldn't show it. Rounds of a `while` can be counted without handing in anything (§3), and what the machine does needs the compiler's own language (§6).

**The other ways, for this example:**

| | One would write | The weak point |
| --- | --- | --- |
| §4, a second function | `search::cost(xs, key)`, made by Heather from the text of `search`. The program in step 1 stays as it is | the theorem is about `search::cost`. That it counts what `search` does is a matter of trust in whoever makes it. As a tool that writes step 3 from step 1, with a proof that they belong together, it would be good to have |
| §5, steps in the type | `fn search(…) → Steps<ℕ>`, and `step(1);` before each question | whoever calls it has `Steps` in the type too, so there are two versions of everything |
| §6, count the machine's work | `Cost(model, code(search), …) <= 9 * width(n) + 4`, say | the numbers change with every compiler. It sees everything, and isn't built |

## Is that the real complexity?

Minus, 2026-12-24: "you need a really rather generic implementation to measure it properly. The idea however is neat. And, fundamentally is this the 'real' complexity or something else? [...] Should we instead define it via IR? [...] It works but seems hard to apply to real code."

**It isn't the running time.** The search above shows it. It works on a `List`, and `xs[middle]` in a linked list has to walk there from the front. So it asks 20 questions about a million elements, and as written it would take between one and nineteen million steps. The theorem is true and says nothing about that.

Three different things are called complexity:

| | What it is | Good for |
| --- | --- | --- |
| **Questions asked** | how often a method uses what it was handed | "no sort can do with fewer than `log₂(n!)` comparisons", or how often a program reads from a disk |
| **Operations done** | what the compiled program does: each operation, test and jump, with a price | what a textbook means by "it runs in `O(log n)`", with the constant |
| **Nanoseconds** | what a processor takes, with its caches and its guesses | measured, in the [race](../../bench/README.md). A theorem can only be about a model of a processor |

So far the library has the first. **The second should be what "running time" means in Heather** (proposed, question 190).

### The same search, as one writes it

[`lower_bound`](../../bench/programs/lower_bound/lower_bound.hthr) is in the race against C and Rust. It is an ordinary function with nothing handed in, and it stays exactly like this:

```heather
fn lower_bound(xs: List<u32>, n: u64, c: u32, fits: n.toNat() <= len(xs)) → u64 {
    let mut lo = 0;
    let mut hi = n;
    while lo < hi && hi <= n {
        let m = lo + (hi - lo) / 2;
        if xs[m] < c { lo := m + 1; } else { hi := m; }
    }
    lo
}

fn lower_bound_native → Native(lower_bound) { by read }
```

`lower_bound_native` is built today. It holds the program in the compiler's language, which is *data*, and the proof that it computes `lower_bound`. Here is why the trap of §1 is gone: a search that asks twice is the same function, but its code is different data, and may have another time.

**1. What the compiler works out.** One round has at most 9 operations: two `<` or `<=`, the `&&`, `hi - lo`, `/ 2`, `lo +`, the load `xs[m]`, `< c` and `m + 1`. After the optimizer it is 7. Both numbers are [checked today](../../lib/native/examples/optimized.hthr#L135), by computing:

```heather
theorem lower_bound_less: (before(work, lower_bound_native), after(work, lower_bound_native)) == ((0, 9), (0, 7)) { Refl() }
//                                                                    outside of loops ^  ^ inside
```

**2. What a person proves,** about the ordinary function: how many rounds there are. That is the idea of the algorithm, and nothing else is in it. This way exists too (§3, [Euclid's algorithm](../../lib/std/cost/euclid.hthr)):

```heather
theorem lower_bound_rounds(…): Loop::round_count(lower_bound::loop, …) <= n.log2() + 1        // each round leaves at most half
```

**3. Both together,** which isn't built:

```heather
theorem lower_bound_time(…): lower_bound_native.time(xs, n, c) <= 9 * (n.log2() + 1) + 3      // the last test has 3
```

For a million elements that is at most 183 operations. With a price list in place of "1 for each", it is another number of the same kind. A list that says 1 for a load and 0 for everything else counts how often memory is read, and one that only has a price for `< u32` counts comparisons. So this also gives the first kind of number, for a program that nobody had to rewrite.

### What has to be built

1. `time` for the compiler's language, beside [`Goes`](../../lib/native/code.hthr), which says what code does. Each operation adds its price, a test adds the way that is taken, a loop adds up its rounds, a call adds the time of what is called.
2. One theorem for all loops: the time is at most *rounds × the dearest round + the rest*. The dearest round is computed from the code. For a loop in a loop the inner time is part of the price of an outer round, and may depend on it, so there it is a sum.
3. The link between a loop in the source and its loop in the code: they make the same rounds. The reader makes one loop for one loop, but its proof only speaks of results today. *This is the uncertain part.* If it is hard, the rounds are proved about the code's loop, with the same measure.
4. The optimizer: a theorem for each pass that the time doesn't grow. Until then one can ask for the time of the code after the optimizer, which has other loops if it unrolled some.
5. Later: at most `k` machine instructions for each operation, so that the bound holds for the bytes.

**What it can't do.** A function that isn't compiled has no running time. That is most of the library today: everything on ℕ and on linked lists. I think that is honest, because whether `xs[i]` is one step depends on how `xs` is kept. For such functions there are only the rounds of their loops and the calls of what they are handed. Functions that call themselves
need a recurrence, which can be made from the code as in §4, and there with a proof.

**What becomes of `lib/std/cost`?** Rounds, sums, recurrences and growth are needed either way. `Operation` stays for claims of the first kind, and for programs that are handed something anyway, such as a sort with the caller's own comparison. No other code is rewritten to have one. A plain `sort(xs)` is then simply a plain sort.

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

The second has no assumption at all. Also an operation that answers at random gets its own elements back. `le` needn't be the order of the numbers. `Comparison::along(age)` sorts people by age, where two may be equally old. Those keep the
order in which they came (`stable_merge_sort`).

For whatever can be compared (`Compare` in [std::finite](../../lib/std/finite/README.md)) this determines the result: `merge_sort(before, xs).fst = xs.sort()` (`merge_sort_is_sort`). `sort` there is insertion sort, which is made for proofs.
`merge_sort` gives the same list with `n * ⌈log₂ n⌉` comparisons.

The proofs are short once one has a rule that says "to show something of every run of `merge`, show it of each of the four ways that a run goes on". Then the length, the cost, the same elements, the order and the equal ones are five uses of one rule.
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
- **Long sequences in a union-find.** Each `find` climbs at most `log₂ n` steps. Because `find` shortens the way for later ones, many of them need far fewer together. That proof is long and isn't here.
- **Compiled programs.** [What has to be built](#what-has-to-be-built).
- **The rules of functions that call themselves** are written by hand (question 192).
- **More of the small kernel.** 32 of the proofs take it more than 20 million steps, mostly because of [one known cost](../../issues/small-kernel-repeats-shared-terms.md). Those rest on the fast kernel alone.

## Questions for Minus

**190. Is "running time" the number of operations of the compiled program?** [The section above](#is-that-the-real-complexity) has the example.

- (a) Yes. What is handed in and counted stays for claims about a method, and no other code is written that way. *Recommended.*
- (b) Lending as the main way, and compiled code later.

191 is gone with (a): a plain `sort(xs)` needs nothing handed in.

**192. Should Heather make the rule of a function that calls itself?** "Probably" (Minus, 2026-12-24). The previous toolchain had it as `f::induct` and `induct f(x)`, with [a design](../tactics/functional-induction-design.md). For `merge` it says: "to show something of every call, show it of each way through the body, and assume it of the calls inside". By hand it is about 50 lines of `merge_sort.hthr`, an eighth.

**193.** `n.log2_up()` stays, until `⌊x⌋`, `⌈x⌉` and `⌈log₂ n⌉` can come together with the reals (agreed, 2026-12-24).
