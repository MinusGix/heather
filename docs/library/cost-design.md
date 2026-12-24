# How much work a program does

Status: counting questions and rounds is built, in [lib/std/cost](../../lib/std/cost/README.md). The running time of compiled code has a [trial](#what-the-trial-says) with loops, calls, recursion and a cache. [Several cost models](#several-cost-models) says what two kinds of theorems it gives, and what is still to be decided.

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

So far the library has the first. **The second is what "running time" means in Heather** (question 190), for a model that the theorem names: see [several cost models](#several-cost-models).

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

fn lower_bound::native → Native(lower_bound) { by read }
```

`lower_bound::native` is built today. It holds the program in the compiler's language, which is *data*, and the proof that it computes `lower_bound`. Here is why the trap of §1 is gone: a search that asks twice is the same function, but its code is different data, and may have another time.

**1. What the compiler works out.** One round has at most 9 operations: two `<` or `<=`, the `&&`, `hi - lo`, `/ 2`, `lo +`, the load `xs[m]`, `< c` and `m + 1`. After the optimizer it is 7. Both numbers are [checked today](../../lib/native/examples/optimized.hthr#L135), by computing:

```heather
theorem lower_bound_less: (before(work, lower_bound::native), after(work, lower_bound::native)) == ((0, 9), (0, 7)) { Refl() }
//                                                                    outside of loops ^  ^ inside
```

**2. What a person proves,** about the ordinary function: how many rounds there are. That is the idea of the algorithm, and nothing else is in it. This way exists too (§3, [Euclid's algorithm](../../lib/std/cost/euclid.hthr)):

```heather
theorem lower_bound_rounds(…): Loop::round_count(lower_bound::loop, …) <= n.log2() + 1        // each round leaves at most half
```

**3. Both together:**

```heather
theorem lower_bound_time(…): lower_bound::native.time(xs, n, c) <= 9 * (n.log2() + 1) + 3      // the last test has 3
```

For a million elements that is at most 183 operations. With a price list in place of "1 for each", it is another number of the same kind. A list that says 1 for a load and 0 for everything else counts how often memory is read, and one that only has a price for `< u32` counts comparisons. So this also gives the first kind of number, for a program that nobody had to rewrite.

### What the trial says

*24 December 2026, in [lib/std/cost/native](../../lib/std/cost/native/examples.hthr). Question 190 was answered the same day.*

**It works.** This is all of it, about the `lower_bound` that the compiler reads, with nothing lent and nothing rewritten:

```heather
theorem lower_bound_time: lower_bound::native.time_le(operations, λ xs c n _ => 9 * (n.toNat().log2() + 1) + 3) {
    lower_bound::native.time_by(λ xs _ c _ n _ _ => Account {
        says: rounds(n.toNat().log2() + 1, λ lo hi => width((hi - lo).toNat()), done),       // how many rounds are left at lo and hi
        holds: λ _ _ => ⟨width_at_first(n), λ lo hi => ⟨λ on => {                             // at the start, and after each round
            let half := halves(lo, hi, n, on);
            ⟨λ _ => half.left, λ _ => half.right⟩                                            // if xs[m] < c, and if not
        }, λ _ => ()⟩⟩,
        bound: le_refl(_)                                                                    // 9 and 3 are computed from the code
    })
}
```

`width(k)` is how many binary digits `k` has. `halves` is the idea of binary search: both halves of a part have fewer digits than the part. It has 5 lines, and `width_at_first` has 4. A search that asks twice gets other numbers here, since its code is different.

A loop that counts up needs none of this. The compiler's code shows what counts and up to what, so the whole proof is one line:

```heather
theorem sort_time: sort::native.time_le(operations, λ xs n _ => (17 * n.toNat() + 10) * n.toNat() + 1) { sort::native.time_counted(Refl()) }
```

| Program | At most | The proof |
| --- | --- | --- |
| `memcpy` | `4 * n + 1` | inferred |
| `memchr` | `5 * n + 5` | inferred |
| insertion sort | `(17 * n + 10) * n + 1` | inferred |
| [the same, after the optimizer](../../lib/std/cost/native/optimized.hthr) | `(9 * n + 8) * n + 1` | inferred |
| `lower_bound` | `9 * (log2(n) + 1) + 3` | 9 lines, and 9 for the idea: both halves are smaller |
| [sieve](../../lib/std/cost/native/sieve.hthr), from the race | `(6 * log2(n) + 21) * n + 6` | by hand, with the sum `n/2 + n/3 + … <= n * (log2(n) + 1)` |
| [`twice`](../../lib/std/cost/native/calling.hthr), which calls `mix` two times | `9` | 12 lines, with the theorem about `mix` |
| [`fibonacci`](../../lib/std/cost/native/calling.hthr), which calls itself | `10 * fib(n + 1) - 6` | a recurrence |

**What is inferred:** a `while` or `for` that goes up in steps of 1, to anything that is known at the start or below something that is: `n`, `len(xs)`, `n / 2`, `n * m`, `100`, or the counter of the loop around it. The test may have `&&` and `||` in it, and be computed before.
**What isn't:** loops that go down, or in other steps, and loops around a call.

**What is still in the way:** one doesn't see what is left to show. For a loop that one does by hand, `?goal` prints code of the compiler and not `n - (i + 1) < n - i`. If the number in a bound is wrong, the error doesn't say which one is right, though it was computed. And the number has to be exact: if the optimizer gets better, the line fails until somebody writes the smaller one. A guard should let that pass. All of it needs the elaborator ([issue](../../issues/compute-a-goal-on-request.md)).
Until then one [asks for the number with arguments of one's own](../../lib/std/cost/README.md#running-time).

### How it is made

1. **The time is a number computed from a run.** [`Goes`](../../lib/native/code.hthr) says that code goes from these values to that end. A proof of it has every value and every round in it, so [`time`](../../lib/std/cost/native/time.hthr) goes through the proof and adds up prices. It isn't a function of the arguments, so the theorem speaks of every run: `time_le` says that however the code gets to an end, it takes no longer.
2. **The bill comes from the code alone.** [`dearest`](../../lib/std/cost/native/bill.hthr) computes "3 once, and 9 for a round". The rounds are put in at the very end. My first version put them in at once, and then a loop with two ways out had the bound `max(5 * n, 5 * n)`, which doesn't compute for a variable `n`. [`bound.hthr`](../../lib/std/cost/native/bound.hthr) proves that no run costs more than the bill, once for all code.
3. **The rounds are those of the code's loop.** I looked for the link to the source's loop, and it can't be made from outside. The reader's proof says only that the results are the same, and a proof that is finished can't be taken apart in K1. The reader would have to hand out one more fact for each loop: that a round of the code goes where a round of the source goes. It has that inside. But nothing here needed it. The measure is the same one, about the same `lo` and `hi`. What one loses is that a theorem about `Loop::round_count` can't be used again.
4. **After the optimizer** the same theorem holds for the new code: `code_time_le` takes any code. Insertion sort goes from 17 operations a round to 9. Only the bound is written down, and the kernel compares it with what it computes. An earlier version had what is left to show written out by hand, and [broke with the next change of the optimizer](../../issues/insertion-sort-time-out-of-steps.md).
   A theorem "the optimizer never makes a run longer" would be better, and isn't true as it stands: work that it moves in front of a loop is done even if the loop makes no round.
5. **What counts up is found by going through the code once,** forwards, with [notes](../../lib/std/cost/native/notes.hthr): what is known if this bit is `true`, what this word is at most, which place it is one more than. `counted` computes the bound with it, and one theorem says that it is right for all code. So nothing is searched for, and no tactic is needed.
6. **Rounds that differ are added up.** `rounds` counts each round as much as the dearest. `each` gives them growing numbers and says something about round `i` alone, and the bill has `∑ i < most, …`.
7. **Calls.** `call_time_le` is about every program that has the function and what it calls, and about runs whose calls go at most `depth` deep, for each depth. The proof is by induction on the depth, so the claim itself is there for the calls inside. One rule does for `twice` and for `fibonacci`.

**What isn't there:**

- *Machine code.* An operation of the code is one or a few instructions, and nothing says so yet. Then the bound would hold for the bytes.
- *A processor.* There is a [first model](#a-machine-that-remembers) with a cache of one line, and nothing yet about cycles.
- *A call inside of a loop that counts up.* One says it by hand.

**What it costs to keep.** About 4,300 lines with the examples. Nearly half are for the loops that count up, and a program with such loops costs one line for that. `std` now imports `native` in this one folder. If this becomes what running time means, the folder belongs into `lib/native`. The small kernel doesn't check it, as with everything about `native`.

**What it can't do.** A function that isn't compiled has no running time. That is most of the library today: everything on ℕ and on linked lists. I think that is honest, because whether `xs[i]` is one step depends on how `xs` is kept. For such functions there are only the rounds of their loops and the calls of what they are handed. Functions that call themselves
need a recurrence, which can be made from the code as in §4, and there with a proof.

**What becomes of `lib/std/cost`?** Rounds, sums, recurrences and growth are needed either way. `Operation` stays for claims of the first kind, and for programs that are handed something anyway, such as a sort with the caller's own comparison. No other code is rewritten to have one. A plain `sort(xs)` is then simply a plain sort.

## Several cost models

Minus, 2026-12-24, about the trial above:

> different things have different cost models. We have a privileged default cost model to consider (ideally closer to hardware), and then another cost model that is more abstract and perhaps considers all memory equivalent, or considers some operations as more expensive [...] And then you can define arcane systems if you only care about particular things

> It'd be neat for it to autoinfer what it can, but then we can refine the proof to be more accurate [...] As well as ensuring its *correct* so that it won't give us something that sounds "fine" but is actually ignoring some complex bit of behavior.

This answers question 190: running time is about the compiled program, and **a theorem always names the model that it is about**.

**Two models come with Heather.** They are about different programs, too:

| | **Abstract** | **A processor** |
| --- | --- | --- |
| Looks at | the code as it was read, before the optimizer | the instructions, after everything |
| Counts | operations. All memory is equally far away | cycles, on one described processor |
| Changes with | the source, and the compiler's reader | the compiler, the target, the processor |
| Good for | "did somebody make this quadratic?" | "is this faster?", and what the optimizer goes by. The default |
| Exists | yes: `operations` in [time.hthr](../../lib/std/cost/native/time.hthr) | only for one loop, as [`Processor`](../../lib/std/cost/processor.hthr). It isn't a `CostModel` yet: [what is missing](../native/processor-model-design.md#what-a-theorem-can-say) |

**Decided** (Minus, 2026-12-24, questions 194 to 199). Two separate things: "Yeah two separate things. The third kind it lists is also interesting", which is a theorem about every method, such as `search_needs` in [methods.hthr](../../lib/std/cost/methods.hthr).

- *Growth (195)* stays open: "Unsure. Hah. If our algorithms abstract over number kind (which I've considered) then they at least get `Nat` as the idealized consideration." So a program over any kind of number has two theorems: on `u64` a number, and on ℕ how it grows, where nothing is ever full. [Binary search is the first](#one-program-for-every-kind-of-number). For the others a theorem says the number.
- *An addition in ℕ (196):* "Depends on cost model, your choice on the standard complexity model and in compiled code it be its own thing." The standard model for a method counts it as 1, as textbooks do for numbers that fit in a word, and says so. In compiled code it is a loop with its own theorem.
- *The rest* as recommended.

**Anybody can define another one.** `Prices` says what each operation costs. This one counts how often two bytes are compared, and the bound for insertion sort is inferred as before:

```heather
fn byte_comparisons → Prices {
    Prices { op: λ o => match o { compare(_, w) => match w { w8 => 1, _ => 0 }, _ => 0 }, test: 0, call: 0 }
}

theorem sort_comparisons: sort::native.time_le(byte_comparisons, λ xs n _ => (1 * n.toNat() + 1) * n.toNat()) { sort::native.time_counted(Refl()) }
```

**The names.** What belongs to a function stands below its name: `fn add_up::native → Native(add_up) { by read }`, and then `add_up::native.time_le(…)`. This works today, and the new files use it. The old programs still have `lower_bound::native`.

### A machine that remembers

A list of prices isn't enough for a processor, where the price depends on what came before: the second load from the same 64 bytes is cheap. So [a model has a state](../../lib/std/cost/native/model.hthr), and a list of prices is the case without one:

```heather
struct CostModel<S> {
    step: S → ∀ o: Op, (ℕ → ℕ) → Vals(takes(o)) → Pair<S, ℕ>,      // the next state, and the cost
    test: ℕ,
    constant: Op → ℕ                                                // where the words of a constant are
}
```

My first sketch had no `ℕ → ℕ`, and it couldn't have worked. A step has to know where in memory a load reads, and the values don't say it: `xs` is a list, and two lists with the same words are one value, but may lie in two places. So a run carries the address of each buffer beside the values.
A theorem holds wherever the buffers are, and whatever the cache has in it at the start.

[The example](../../lib/std/cost/native/adding_up.hthr) adds up `n` words of 4 bytes. A load costs 4 in the line of 64 bytes that was used last, and 200 elsewhere:

| | The theorem | Who proves it |
| --- | --- | --- |
| 1 | `add_up::native.cost_le(memory, λ xs n _ => 200 * n.toNat())`: each word may be far away | nobody, it is computed |
| 2 | `add_up::native.cost_le(memory, λ xs n _ => 4 * n.toNat() + 196 * (n.toNat() / 16 + 2))`: the words lie in a row, and 16 of them are in 64 bytes | a person: 9 small lemmas |

For a million words that is 200 million and about 16 million. **The statement has the same form both times,** for `Prices` as well. So a better proof takes the place of the inferred one, and whoever uses the theorem changes nothing. **The proofs are two.** The inferred one takes the dearest price of each operation in any state, and needs no state.
The one by hand says for each loop what the rest of it costs at most, `to_read`, and shows that a round costs no more than it takes away from that. A rule for loops that walk along a list could write the second one, too.

**What keeps it honest:**

1. **Nothing costs 0 by accident.** `memory` goes through all operations by name, so it doesn't check any more when the compiler gets a new one, until somebody says what that one costs. That happened twice on the day it was written: the operations on places came, such as reading through an `&mut`, and then those on vectors, and with "nothing else costs anything" they would have been free. Now each access through an `&mut` counts as far away, since a place isn't an address. A function that is called has to have a bound, or there is no theorem. In `Prices` one can write `_ => 0`, and then it is there to read.
2. **An inferred number is a theorem,** and says "at most". A guess, such as what the optimizer goes by, says "about".
3. **Each model says what it leaves out,** beside its definition. `operations` knows no caches, no page that has to be fetched, and nothing that runs at the same time. `memory` remembers one line, where a processor remembers many and fetches the next before it is asked for.
4. **The model of a processor is measured** against the processor, with the programs of the race. A theorem about the model isn't one about the chip, and how far they are apart is written down.

### A guard, and the complexity of a method

Minus, 2026-12-24:

> counting on compiled code does have issue that it changes with language and can depend on the optimizer. This makes some sense, things that we are more guarding *against* it being quadratic or whatnot. [...] It is worse via a computational complexity view, where we're in some sense trying to get at the fundamental. Especially since optimizations can directly change the implemented algorithm. It may be we simply separate them?

There are two questions, and each wants another kind of theorem:

| | **A guard** | **The complexity of a method** |
| --- | --- | --- |
| Asks | does this program do what I expect in practice? | how much work does this way of doing it need? |
| About | the compiled code | the method as it is written down |
| When the compiler changes | the number may change, and the check is made again. That is its purpose | nothing may change |
| Proof | mostly inferred | a person's idea |

For the second kind there are three candidates. I took two programs through them: binary search, and the sum of the numbers below `n`:

```heather
fn gauss(n: u64) → u64 {
    let mut sum: u64 = 0;
    for i in n { sum := sum + i; }
    sum
}
```

Its time is inferred as `3 * n + 1`, for the code as it is read, and after today's optimizer too. An optimizer may turn it into `n * (n - 1) / 2`, as clang does for C. Then the same source takes 4 operations or so.

**Candidate 1: how the number grows.** The number is computed from the code, and one says only how it grows: "there is a `c` with `time <= c * (log₂ n + 1)`".

- *What a person writes:* next to nothing, once the number is there. [`lower_bound_log`](../../lib/std/cost/native/examples.hthr) says that `9 * (log₂ n + 1) + 3` is `O(log n)`.
- *True and misleading:* **on words everything is O(1).** `n` is below 2⁶⁴, so insertion sort never takes more than `(13 * 2 ^ 64 + 8) * 2 ^ 64 + 1`. That is a constant, and [`sort_constant`](../../lib/std/cost/native/examples.hthr) proves it. "There is a `c`" is true of each program on words that always ends, with any growth one likes.
- *When the compiler changes:* `gauss` goes from `O(n)` to `O(1)`, and nobody touched the method.

**Candidate 2: operations that are lent.** This is what [§2](#2-lending-what-is-counted) has. The program doesn't compare, it asks what it is lent.

- *What the theorem says:* [`search`](../../lib/std/cost/binary_search.hthr) asks at most `log₂ n + 1` times, for lists of any length, any type and anything that compares. A sum that is lent its `+` calls it `n` times. The formula is another program, and has another theorem.
- *What a person writes:* one more parameter, and the proof of the recurrence. For `search` that is about 50 lines.
- *True and misleading:* **what isn't lent isn't counted.** `search` takes a `List`, and in a linked list `xs[middle]` walks past `middle` elements. So it asks 20 questions about a million elements, and walks past a million of them or more. The theorem is right, and silent about it. If reading matters, one lends reading too.
- *When the compiler changes:* nothing. It doesn't know what it was lent, so it can't replace `n` calls with a formula.

**Candidate 3: methods as values.** A small language with two words, *done* and *ask*, in [methods.hthr](../../lib/std/cost/methods.hthr):

```heather
inductive Method<Q, A, R> {
    done(r: R),
    ask(q: Q, then: A → Method<Q, A, R>)
}
```

- *What the theorem says:* what no other can say, something about **every** method. `search_needs`: whoever finds the place of each key among `n` elements needs `log₂ n + 1` questions for some key, rounded down. So nobody finds a better way than binary search.
- *What a person writes:* the method a second time, as a value (10 lines), and that the program is this method (40 lines).
- *True and misleading:* **the method may not be the program.** "They return the same" isn't enough, by the trap of [§1](#1-the-problem). But for a program with a lent operation it is enough: `search_is_halves` says that they are equal for *everything* that one lends, so also for what writes down each question. And the questions are chosen: a hash table asks another one, and is faster.
- *When the compiler changes:* nothing.

**Recommended (question 194): separate them,** and don't derive one from the other.

- *The guard* is `time_le`, about compiled code. It is one line for most loops, and says the number. If the optimizer finds a formula, it gets better, and should.
- *The method* is counted with lent operations. That is built, no compiler is in it, and it holds for lists of any length.
- *Methods as values* only where one wants to say that nothing better exists.
- `BigO` of a computed number is a short way to read it, and never the only thing that is claimed.

### Decisions for the abstract model

Each has a recommendation, and `operations` does it that way today, where it can. All of them can be changed later, with the numbers in the theorems.

**195. How does something grow if a word has 64 bits?** See `sort_constant` above.

- *A textbook* lets a word grow with the input: it has at least `log₂ n` bits, so that it can hold a place in the list. For each input size that is another machine.
- *(a)* Theorems about compiled code say the number. *Recommended.* `(17 * n + 10) * n + 1` means something for `n = 1000`, and "O(n²)" doesn't.
- *(b)* The program is read once for each size of a word, and the theorem is about all of them. But then it's about programs that nobody runs, and the compiler has only words of 8, 16, 32 and 64 bits.

**196. What does an addition of numbers of any size cost?** Take the millionth Fibonacci number, with a loop on ℕ: a million additions. But the result has 694,241 binary digits, or 10,848 words, and the numbers on the way are half as long. So about 5 billion words are added.

- *A textbook* has both: 1 for each operation, or as much as the numbers have digits. With the first, one can hide any amount of work in a few multiplications.
- *(a)* ℕ gets no price at all. *Recommended.* Today a function on ℕ isn't compiled. If it is one day, `+` on ℕ is a loop over words, and has a theorem about its time like every function that is called.
- *(b)* A price of 1. It would be the first operation that costs less than it does.

With lent operations one can choose: `Meter(spent, price)` has a price that may look at the numbers.

**197. What do `n` words of new memory cost?** A table with a million places, for ten entries: is that ten steps or a million?

- *A textbook* says 1 if anything may be in it, and `n` if it has to be zero.
- *(a)* `1 + n`. *Recommended.* Somebody clears each page before a program gets it, and that is work. The number may be too large, for a page that is never touched, but it's never too small. A growing vector stays at `O(n)`, since it fills at least a fixed part of what it asks for.
- *(b)* 1, and what is written counts when it is written. That is closer for the ten entries, and wrong for a program that asks for much and reads the zeros.

Nothing waits for this until programs with a heap are compiled. The heap's own search for a free place is a function, and has a time of its own.

**198. Is a division as dear as an addition?** `a % b` in Euclid's algorithm takes 10 to 40 times as long as `a + b` on a processor.

- *A textbook* says 1 for each operation on words.
- *(a)* 1 in `operations`. *Recommended.* It changes a number by a factor, and never how many rounds there are. Who cares about divisions writes a list of prices, as above, and the same line proves it. The real price is in the model of the processor.
- *(b)* 40, or some other number, in `operations`. Then it's half a processor, and not a good one.

**199. What does a call cost?** [`twice`](../../lib/std/cost/native/calling.hthr) calls `mix`, which takes 3, two times, and subtracts: 9.

- *A textbook* says a constant, for the call and its arguments.
- *(a)* 1, and the time of what is called. *Recommended.* A list as an argument is an address, so its length doesn't matter.
- *(b)* Nothing for the call. Then a function that only calls itself, a million times, takes no time.

After the optimizer there may be no call left, and the time is another one. Work that is done at the same time needs two numbers, all of it and the longest chain. That comes with threads, and isn't decided here.

### One program for every kind of number

[`lower_bound`](../../lib/std/cost/lower_bound.hthr) is binary search, written once for any kind of number `N`. It finds the first place in a sorted list whose element doesn't go before `key`:

```heather
fn lower_bound<N: Natural, A, F: Operation<Pair<A, A>, Bool>>(before: &mut F, xs: List<A>, n: N, key: A, fits: n.toNat() <= len(xs)) → N {
    let mut lo: N = 0;
    let mut hi = n;
    while lo < hi && hi <= n {
        let m = lo + (hi - lo) / 2;
        if before.call((xs[m], key)) { lo := m + 1; } else { hi := m; }
    }
    lo
}
```

All three things come out of it:

| Lend it | With `N` | What one gets |
| --- | --- | --- |
| the comparison of two words | `u64` | [the same object file](../../crates/k1-cli/tests/objects.rs) as from the search written for `u64`, byte for byte, and [the same bound](../../lib/std/cost/native/lower_bound.hthr) on its time, `9 * (log₂ n + 1) + 3` |
| a comparison that counts | ℕ | at most `log₂ n + 1` questions for each `n`, so it is `O(log n)`, and here that says something. The same theorem at `u64` says "at most 64" |
| anything that compares | any `N` | one proof that it finds the place |

**What a kind of number is.** `Natural<N>` ([natural.hthr](../../lib/std/num/natural.hthr)) has the operations, `toNat` and one more number, `limit`: 2⁶⁴ for `u64`, and 0 for ℕ. A word is the remainder by its limit, and `n % 0` is `n`. So one law is true of both:
`(x + y).toNat() = (x.toNat() + y.toNat()) % N.limit`. `omega` knows this, and works with an `N` as with a word. `Fits<N>(n)` says that `N` has the number `n`.

**What it costs:**

- *The program* has a longer first line, and `0` has to say that it is an `N`.
- *The proof* has one theorem more, `middle`: what is true of `lo + (hi - lo) / 2` as a number in ℕ. All that follows is about ℕ, and doesn't know that there are words. Without `middle` it works too, but `omega` then takes three times as long as with words, since each fact has the case "or there is a limit".
- *The caller* on words needs an operation that remembers nothing, four lines. A function can't be lent to compiled code yet.
- *Compiling* takes no longer: 4.4 seconds and 3.7.

**Where it wouldn't help.** `checksum` adds up words and *wants* them to wrap. A hash or a random number is about 64 bits, and means nothing in ℕ. Such a program has one kind of number.

What a kind of number must have showed on the way: the numbers up to 255. In a word of one bit, 2 is 0, and then the middle of 0 and 1 is outside of the list.

**Minus read it on 2026-12-24,** and it isn't the way to write algorithms: "`F: Operation<A...>`.... blink blink, what is this? (I'm concerned about how we're writing algorithms because we want to ensure things are elegant in code and able to be reasoned about rather than an arcane embedding)". And: "Why is le and less two functions, why aren't they typeclasses, is less just le but decidable why not decidable typeclass".

It should read like this, and [does so already](../../examples/loops-sketch/plain_search.hthr):

```heather
fn lower_bound<A: Compare>(xs: List<A>, key: A) → ℕ {
    let mut lo := 0;
    let mut hi := len(xs);
    while lo < hi {                               // today also `&& hi <= len(xs)`, see below
        let m := (lo + hi) / 2;
        if xs[m] < key { lo := m + 1; } else { hi := m; }
    }
    lo
}
```

What is in the way, one thing for each oddity of the file:

| In the file | Why it is there | What would take it away |
| --- | --- | --- |
| `F: Operation<…>`, `before.call(…)` | so that questions can be counted. A program should not know that somebody counts | `Loop::round_count` counts the rounds from outside, and each round asks once. For recursive programs such as a sort: a second version that counts, made by Heather and tied to the first by a theorem |
| `le` and `less` as arguments, `Comparison` | the order isn't that of the type, and `less` has to run while `le` is for proofs | the class `Compare`: an order in which one can find out. Another order, such as people by age, is a key: `λ p => p.age` |
| `N: Natural` and `n` beside `xs` | so that the machine counts with words, and ℕ gives the growth | nothing has to: it is one way to say it. `n` beside `xs` can go, with `xs.len()` as an `N` where it fits |
| `hi <= n` in the test | `omega` has no other way to know it | a loop that says what it keeps |
| `nth(xs, i) = Some(x)` in place of `xs[i]` | `xs[i]` has the proof of `i < len(xs)` inside, and two such proofs count as different | [[any-two-proofs-in-bars]] |
| `now.snd.fst`, `either_branch` | the state of a loop has no names, and a goal shows the `if` of the program with other proofs in it | tuples with names, and how goals are shown |

**What stays, after a second look** (Minus, the same day):

- **`Natural` is good:** "being generic over numbers is fine! […] effectively a possibly bounded natural type is neat. Whether to use it literally everywhere is a more complex question". So an algorithm that is used on words *and* where its growth matters takes an `N: Natural`, as this search does. Others say `ℕ` or `u64`.
- **ℕ that the compiler keeps in a word** is the other way, "but that is also troublesome". The trouble is in the numbers in between: `lo` and `hi` are at most `len(xs)`, but `lo + hi` need not fit in a word. If it is built, a program never becomes slower in silence: it is refused, with the sum that may not fit.
  Minus, later that day: "Feels a bit magic but also is neat and something that is valuable. Though we ideally avoid overrelying on it". So it is planned small: for the variables inside a
  function, and only counts and places; signatures and fields say their type; the report shows what was done and why; and the library doesn't rely on it.
- **`Operation` is a good class with an odd name,** and it doesn't belong into a search. It is what Rust calls `FnMut`: something that one can call, and that may remember something. `Callable<X, Y>` says that.

**203. Which programs should be written like this?** *Answered on 2026-12-24: where it helps, and not everywhere. See above. What follows is the question as it was.*

- *(a)* Those that count places or rounds: searches, heaps, union-find, hash tables and vectors. *Recommended.* Binary search exists twice today, on ℕ for the proof and on words for the code, and nothing says that the two do the same.
- *(b)* Everything that works on numbers. Then arithmetic on words has a parameter that is always `u64`.
- *(c)* None but this one. ℕ for theorems, words for code.

With (a), the next step is small: [binary_search.hthr](../../lib/std/cost/binary_search.hthr) and [the search in the compiler's examples](../../lib/native/examples/buffers.hthr) go, and this one takes their place.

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
- **Compiled programs.** [What isn't there yet](#how-it-is-made): loops that count down or in other steps, machine code, and a model of a processor.
- **The rules of functions that call themselves** are written by hand (question 192).
- **More of the small kernel.** 39 of the proofs take it more than 20 million steps, mostly because of [one known cost](../../issues/small-kernel-repeats-shared-terms.md). Those rest on the fast kernel alone.

## Questions for Minus

**190.** Running time is about the compiled program, for a model that the theorem names (answered, 2026-12-24).

**194 to 199** are answered: a guard and the complexity of a method are [two things](#a-guard-and-the-complexity-of-a-method), and there are [five decisions](#decisions-for-the-abstract-model) about what the abstract model counts.

**203** is new: [which programs are written for every kind of number](#one-program-for-every-kind-of-number).

191 is gone with it: a plain `sort(xs)` needs nothing handed in.

**192. Should Heather make the rule of a function that calls itself?** "Probably" (Minus, 2026-12-24). The previous toolchain had it as `f::induct` and `induct f(x)`, with [a design](../tactics/functional-induction-design.md). For `merge` it says: "to show something of every call, show it of each way through the body, and assume it of the calls inside". By hand it is about 50 lines of `merge_sort.hthr`, an eighth.

**193.** `n.log2_up()` stays, until `⌊x⌋`, `⌈x⌉` and `⌈log₂ n⌉` can come together with the reals (agreed, 2026-12-24).
