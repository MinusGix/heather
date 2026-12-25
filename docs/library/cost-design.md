# How much work a program does

Status: counting questions and rounds is built, in [lib/std/cost](../../lib/std/cost/README.md). The running time of compiled code has a [trial](#what-the-trial-says) with loops, calls, recursion and a cache. [Several cost models](#several-cost-models) says what two kinds of theorems it gives, and what is still to be decided.

## In short

- **What a function returns says nothing about its work.** So its cost can't be a function of the function. This is a theorem, see §1.
- **A program isn't written for being counted.** It says `if xs[m] < key`. What is counted stands beside it.
- **A loop is counted from outside.** A `while` in `f` is a value, `f::loop`. How many rounds it makes and what they cost are functions of that value.
- **A function that calls itself has a second one beside it.** `merge_sort::comparisons` has the branches of `merge_sort`, and gives a number in place of the list. Today a person writes it. [Heather should](counting-design.md).
- **No effects, no second kind of function, and no change to the language.**
- **What this can't see:** work that nobody counts. So it isn't the running time. That comes from the compiler's own language ([below](#is-that-the-real-complexity)), for ordinary functions too.

| Proved about the function that one runs | |
| --- | --- |
| [merge sort](../../lib/std/cost/merge_sort.hthr) | the result is sorted, has the same elements, equal keys keep their order, and it compares at most `n * ⌈log₂ n⌉` times |
| [binary search](../../lib/std/cost/lower_bound.hthr) | it finds the place in at most `log₂ n + 1` rounds, with one comparison each, and [no method needs fewer](../../lib/std/cost/methods.hthr) |
| [a growing vector](../../lib/std/cost/growing_vector.hthr) | `n` pushes copy at most `2 * n` elements |
| [a binary counter](../../lib/std/cost/binary_counter.hthr) | counting to `n` flips fewer than `2 * n` bits |
| [Euclid's algorithm](../../lib/std/cost/euclid.hthr) | at most as many rounds as the two numbers have binary digits together |
| [union-find](../../lib/std/cost/union_find.hthr) | `find` climbs at most `log₂ n` steps |

## One example, from beginning to end

This is about computational complexity: "binary search makes at most `log₂ n + 1` comparisons". All of it is in [lower_bound.hthr](../../lib/std/cost/lower_bound.hthr), for any kind of number. Here the places are counted in ℕ.

**1. The program that everybody would write.** It gives the first place in a sorted list whose element isn't below `key`:

```heather
fn lower_bound<A: Compare>(xs: List<A>, key: A) → ℕ {
    let mut lo := 0;
    let mut hi := len(xs);
    while lo < hi && hi <= len(xs) {
        let m := lo + (hi - lo) / 2;
        if xs[m] < key { lo := m + 1; } else { hi := m; }
    }
    lo
}
```

The test says `hi <= len(xs)` only until Heather finds for itself what a loop keeps ([question 429](../tactics/proofs-that-follow-the-program-design.md#10-questions)). [plain_search.hthr](../../examples/loops-sketch/plain_search.hthr) is this program on ℕ alone.

**2. Why one can't write `cost(lower_bound)`.** A function in Heather is what it computes, and nothing else. Take a search that compares twice:

```heather
let first := xs[m] < key;
let second := xs[m] < key;
if second { … } else { … }
```

A `let` leaves no trace, so this search is *equal* to the one above, by `Refl()`, and `cost` would have to give both the same number (§1 below has the proof).

**3. The loop is a value.** `lower_bound::loop(xs, key)` has the step from one pair `(lo, hi)` to the next. Two loops can compute the same and be different values. So one can ask a loop how it works, and `Loop::round_count` does.
For 11 among the first eight primes it is 3:

| Left | Compares 11 with | Goes on |
| --- | --- | --- |
| 2 3 5 7 11 13 17 19 | 11, not below | on the left |
| 2 3 5 7 | 5, below | on the right |
| 7 | 7, below | on the right |
| nothing | | the place is 4, after 3 rounds |

**4. The theorem for every list.** `width(n)` is the number of binary digits of `n`. That is `n.log2() + 1`, except that 0 has none.

```heather
theorem lower_bound_rounds(xs: List<A>, key: A): Loop::round_count(lower_bound::loop(xs, key), (0, len(xs))) <= width(len(xs))
```

Eight numbers take at most 4 rounds, and a million at most 20.

**5. The proof,** in one sentence: a round leaves at most half, and half of a number has one binary digit less.

**6. That it is right** is a theorem of its own about the same program, `lower_bound_finds`: before the place all are smaller than `key`, and from there on none is.

**7. What it can't see.** That a round compares once is something that one reads in the program. If a round also copied the list, the number of rounds wouldn't show it. What the machine does is a question for the compiler's own language (§6).

**A function that calls itself** has no loop to ask. For merge sort see §4.

## Is that the real complexity?

Minus, 2026-12-24: "you need a really rather generic implementation to measure it properly. The idea however is neat. And, fundamentally is this the 'real' complexity or something else? [...] Should we instead define it via IR? [...] It works but seems hard to apply to real code."

**It isn't the running time.** The search above shows it. It works on a `List`, and `xs[m]` in a linked list has to walk there from the front. So it makes 20 comparisons in a million elements, and as written it would take between one and nineteen million steps. The theorem is true and says nothing about that.

Three different things are called complexity:

| | What it is | Good for |
| --- | --- | --- |
| **Questions asked** | how often a method compares, copies or reads | "no sort can do with fewer than `log₂(n!)` comparisons", or how often a program reads from a disk |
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

A loop that counts needs none of this. The compiler's code shows what counts and up to what, so the whole proof is one line:

```heather
theorem sort_time: sort::native.time_le(operations, λ xs n _ => 17 * n.toNat() * n.toNat() + 10 * n.toNat() + 1) { sort::native.time_counted(Refl()) }
```

| Program | At most | The proof |
| --- | --- | --- |
| `memcpy` | `4 * n + 1` | inferred |
| `memchr` | `5 * n + 5` | inferred |
| insertion sort | `17 * n * n + 10 * n + 1` | inferred |
| [the same, after the optimizer](../../lib/std/cost/native/optimized.hthr) | `9 * n * n + 8 * n + 1` | inferred |
| `lower_bound` | `9 * (log2(n) + 1) + 3` | 9 lines, and 9 for the idea: both halves are smaller |
| [sieve](../../lib/std/cost/native/sieve.hthr), from the race | `(6 * log2(n) + 21) * n + 6` | by hand, with the sum `n/2 + n/3 + … <= n * (log2(n) + 1)` |
| [`twice`](../../lib/std/cost/native/calling.hthr), which calls `mix` two times | `9` | 12 lines, with the theorem about `mix` |
| [`fibonacci`](../../lib/std/cost/native/calling.hthr), which calls itself | `10 * fib(n + 1) - 6` | a recurrence |

**What is inferred by counting:** a `while` or `for` that goes up to anything that is known at the start or below something that is: `n`, `len(xs)`, `n / 2`, `n * m`, `100`, or the counter of the loop around it. It may go in steps, and different ones: with 1 or 2 in a round there are at most `n` rounds, and with 64 at most `n / 64`. Or it goes down. The test may have `&&` and `||` in it, and be computed before.
**What is inferred by [paying](#loops-that-share-a-way):** loops where an inner one goes on from where the outer one is, loops with two counters of which one moves, and steps whose length only the run knows.
**What isn't:** loops that halve what is left, and loops around a call.

**A wrong number is told the right one:** "the bound that the code gives is `4 * #0 + 2`, where `#0` is the first argument".

**What is still in the way:** one doesn't see what is left to show. For a loop that one does by hand, `?goal` prints code of the compiler and not `n - (i + 1) < n - i`. And the number has to be exact: if the optimizer gets better, the line fails until somebody writes the smaller one. A guard should let that pass. Both need the elaborator ([issue](../../issues/compute-a-goal-on-request.md)).

### How it is made

1. **The time is a number computed from a run.** [`Goes`](../../lib/native/code.hthr) says that code goes from these values to that end. A proof of it has every value and every round in it, so [`time`](../../lib/std/cost/native/time.hthr) goes through the proof and adds up prices. It isn't a function of the arguments, so the theorem speaks of every run: `time_le` says that however the code gets to an end, it takes no longer.
2. **The bill comes from the code alone.** [`dearest`](../../lib/std/cost/native/bill.hthr) computes "3 once, and 9 for a round". For loops that count, [`formula`](../../lib/std/cost/native/priced.hthr) writes it as a sum of products of the arguments. Sixteen loops one after the other then have the bound `108 * n + 8224`, and not a sum with sixteen parts. The rounds are put in at the very end. My first version put them in at once, and then a loop with two ways out had the bound `max(5 * n, 5 * n)`, which doesn't compute for a variable `n`. [`bound.hthr`](../../lib/std/cost/native/bound.hthr) proves that no run costs more than the bill, once for all code.
3. **The rounds are those of the code's loop.** I looked for the link to the source's loop, and it can't be made from outside. The reader's proof says only that the results are the same, and a proof that is finished can't be taken apart in K1. The reader would have to hand out one more fact for each loop: that a round of the code goes where a round of the source goes. It has that inside. But nothing here needed it. The measure is the same one, about the same `lo` and `hi`. What one loses is that a theorem about `Loop::round_count` can't be used again.
4. **After the optimizer** the same theorem holds for the new code: `code_time_le` takes any code. Insertion sort goes from 17 operations a round to 9. Only the bound is written down, and the kernel compares it with what it computes. An earlier version had what is left to show written out by hand, and [broke with the next change of the optimizer](../../issues/insertion-sort-time-out-of-steps.md).
   A theorem "the optimizer never makes a run longer" would be better, and isn't true as it stands: work that it moves in front of a loop is done even if the loop makes no round.
5. **What counts is found by going through the code once,** forwards, with [notes](../../lib/std/cost/native/notes.hthr): what is known if this bit is `true`, what this word is at most, which place it is 64 more than. `counted` computes the bound with it, and one theorem says that it is right for all code. So nothing is searched for, and no tactic is needed.
6. **Rounds that differ are added up.** `rounds` counts each round as much as the dearest. `each` gives them growing numbers and says something about round `i` alone, and the bill has `∑ i < most, …`.
7. **Calls.** `call_time_le` is about every program that has the function and what it calls, and about runs whose calls go at most `depth` deep, for each depth. The proof is by induction on the depth, so the claim itself is there for the calls inside. One rule does for `twice` and for `fibonacci`.

**What isn't there:**

- *Machine code.* An operation of the code is one or a few instructions, and nothing says so yet. Then the bound would hold for the bytes ([what it needs](../../issues/time-of-the-bytes.md)).
- *A processor.* There is a [first model](#a-machine-that-remembers) with a cache of one line, and nothing yet about cycles.
- *A call inside of a loop.* One says it by hand.

**What it costs to keep.** About 8,700 lines with the examples. 3,200 are for the loops that count, and 2,700 for those that share a way. A program with such loops costs one line for that. `std` now imports `native` in this one folder. If this becomes what running time means, the folder belongs into `lib/native`. The small kernel doesn't check it, as with everything about `native`.

**What it can't do.** A function that isn't compiled has no running time. That is most of the library today: everything on ℕ and on linked lists. I think that is honest, because whether `xs[i]` is one step depends on how `xs` is kept. For such functions there are only the rounds of their loops and the calls of what they are handed. Functions that call themselves
need a recurrence, which can be made from the code as in §4, and there with a proof.

**What becomes of `lib/std/cost`?** Rounds, sums, recurrences and growth are needed either way. No code is written differently to be counted. A plain `sort(xs)` is simply a plain sort.

### The programs of the race

The [race](../../bench/README.md) has 42 programs, and none was written for this. **For 33 of them Heather finds the time by itself**, among them SHA-256, the Levenshtein distance and base64. These have it in a file beside the program:

| Program | At most, as the code is read | |
| --- | --- | --- |
| [a regular expression](../../bench/programs/automaton/time.hthr), as a table | `16 * n + 6` operations, and `12 * n + 3` after the optimizer | `n` is the length of the text. It is the same for every expression |
| [counting words](../../bench/programs/count_words/time.hthr) with a hash table | `17 * n * mask + 27 * n + 1` | The worst case: each of the `n` words goes past the whole table |
| [an interpreter](../../bench/programs/interpreter/time.hthr) | `32 * steps + 3` | whatever the program is that it runs |
| [a radix sort](../../bench/programs/radix_sort/time.hthr) | `108 * n + 8224` | sixteen loops, one after the other |
| [going through JSON](../../bench/programs/json_scan/time.hthr) | `68 * n + 3` | three loops that share the `n` bytes |
| [a merge](../../bench/programs/merge/time.hthr) | `11 * len(xs) + 11 * len(ys) + 15`, and 8 in place of 11 after the optimizer | each round is paid by the list that it takes a word from |
| [is it UTF-8?](../../bench/programs/utf8_valid/time.hthr) | `37 * n + 1` | a round goes past one to four bytes |
| [unpacking LZ4](../../bench/programs/lz4/time.hthr) | `8 * m + 29 * n + 1` | `n` bytes to read, and room for `m`. Five loops, and both the input and the output pay |
| [finding a byte](../../bench/programs/find_byte/time.hthr) | `5 * find_byte(xs, n, c) + 4` | the answer is in the bound: it stops where the byte is |

**What people ask is often simpler: does a search look at each byte only once?** That is a claim about each place `k`. So there is a [model that pays for place `k` only](../../lib/std/cost/native/visits.hthr), and the theorem holds for every `k`:

```heather
theorem looks_at_each_byte_once(k: ℕ): find_byte::native.cost_le(visits(k), λ xs n c _ => 1)
```

"At most `n` bytes in all" would be less: that could be one byte, `n` times. [`find_in_lanes`](../../bench/programs/find_in_lanes/time.hthr), which reads 64 bytes in a round, has a 2 there. It reads the block with the answer once more, to see where in it the byte is.

**The other nine:**

| Program | Why not |
| --- | --- |
| `lower_bound`, `sieve` | Their rounds are `log₂ n`, or get shorter and shorter. Both have [a proof by hand](../../lib/std/cost/native/examples.hthr) |
| `heapsort` | It is `n * log₂ n`: from a place, `sink` goes on to one more than twice as far |
| `find_word`, `grep_word` | At each place where the first and the last byte fit, `find_word` compares the whole word. So `n * m`. Neither is looked into yet |
| `queens`, `quicksort` | They call themselves. A bound is a recurrence as for `fibonacci` |
| `copy`, `kruskal` | `by read` makes no code for them without help |

### Loops that share a way

`json_scan` goes through a text. Inside, one loop looks for the end of a string, and one for the end of a number:

```heather
while i < n {
    …
    if b == 34 {
        let end = string_end(xs, n, i + 1, fits);        // a loop of its own
        …
        i := end + 1;
    }
    …
}
```

There are at most `n` rounds outside, and each may have `n` inside. That gives `n²`, and it's true and far too much: the outer loop goes on where the inner one stopped, so no byte is gone past twice.

**The idea is old, and is called amortized costs:** what is cheap saves something for what is dear. Here a *place* pays. Each byte that `i` goes past brings 68, and a round has to live on that. A round that skips a space goes past one byte, and must not cost more than 68. One that skips a string of 10 bytes goes past 12, so it has 816. Looking for the end of the string takes 9 of them for each byte. So nothing is ever owed, and after `n` bytes at most `68 * n` is spent, and 3 for the start and the end.

**How Heather does that:**

1. *It goes through the code once, with sums in place of numbers.* The place after a string is `j + 1`, where `j` is open: it is where the inner loop stopped. Of `j` it is known that `i + 1 <= j` and `j < n`, and of the time that `spent <= before + 9 * (j - (i + 1)) + …` ([walk.hthr](../../lib/std/cost/native/paying/walk.hthr)).
2. *At the end of each round there is one question:* does `spent <= before + 68 * (new i - old i)` follow? That is an inequality between sums, and [a small solver](../../lib/std/cost/native/paying/solver.hthr) answers it. It removes the newest open number again and again, until none is left.
3. *The 68 is searched for,* from the innermost loop outwards, and also who pays ([find.hthr](../../lib/std/cost/native/paying/find.hthr)). The search proves nothing and needs no proof, since what it finds is checked in step 2.
4. *That the check is right is a theorem,* once for all code ([right.hthr](../../lib/std/cost/native/paying/right.hthr)).

**Several can pay.** `lz4` reads how many bytes to copy, and copies them:

```heather
for k in count { out[o + k] := xs[j + k]; }
o := o + count;
```

How many rounds is that? Any number up to 2⁶⁴, as far as the code shows, since `count` comes from the input. But there is a test before it that so much room is left, and `o` moves on by `count`. So each byte of the *output* pays 8 for the round that fills it, and each byte of the *input* pays 29 for all the rest. The search starts with everybody who never goes back, here `i` and `o`, and lets one after the other pay as little as it can. In a merge it is `i` in some rounds and `j` in the others. That is the same search.

**What was read is unknown, and something is known of it all the same** ([unknown.hthr](../../lib/std/cost/native/paying/unknown.hthr)). The compiled code computes `n - j` first and tests `j <= n` afterwards. If `j` is larger, the difference is some large number. So the walk keeps "if `j <= n`, then `d + j = n`", and looks at it again behind the test.

**How much is that for the kernel?** All of it is one `Refl()`, and a theorem may take 10 million steps. `json_scan` takes 1.6 million, `utf8_valid` 5.1 and `lz4` 8.5. What counts is on how many ways one can get from the beginning to the end, since each is looked at by itself. In `lz4` there are three ways through the first length and three through the second, so nine to all that comes after. Each further `if` that changes what follows doubles the work ([an issue](../../issues/time-of-code-with-many-ways.md)).

**A bound can have the answer in it.** `find_byte` stops where the byte is:

```heather
theorem find_byte_time: find_byte::native.time_le(operations, λ xs n c fits => 5 * (find_byte(xs, n, c, fits)).toNat() + 4) { find_byte::native.time_by_answer((), Refl()) }
```

At the end, the variable of the loop is what comes back. So the bound may speak of it, in place of `n`. That a run gives back what `find_byte` says is what `Native(find_byte)` is about, so the bound is a function of the arguments as always.

**One name for both.** Counting multiplies: rounds times rounds, as in `9 * n * n`. Paying only adds up, and finds no products. `time_counted` tries the first and then the second, so nobody has to know which one it is.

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

theorem sort_comparisons: sort::native.time_le(byte_comparisons, λ xs n _ => n.toNat() * n.toNat() + n.toNat()) { sort::native.time_counted(Refl()) }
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
- *True and misleading:* **on words everything is O(1).** `n` is below 2⁶⁴, so insertion sort never takes more than `17 * 2 ^ 64 * 2 ^ 64 + 10 * 2 ^ 64 + 1`. That is a constant, and [`sort_constant`](../../lib/std/cost/native/examples.hthr) proves it. "There is a `c`" is true of each program on words that always ends, with any growth one likes.
- *When the compiler changes:* `gauss` goes from `O(n)` to `O(1)`, and nobody touched the method.

**Candidate 2: what the program does as it is written,** its rounds and its comparisons, as in [§3](#3-loops-counted-from-outside) and [§4](#4-a-function-beside-the-program).

- *What the theorem says:* [`lower_bound`](../../lib/std/cost/lower_bound.hthr) makes at most `log₂ n + 1` rounds, for lists of any length and of anything that can be compared. The loop in `gauss` makes `n` rounds. The formula is another program, and has another theorem.
- *What a person writes:* the proof of the recurrence. For `lower_bound` that is 20 lines.
- *True and misleading:* **what isn't counted isn't mentioned.** `lower_bound` takes a `List`, and in a linked list `xs[m]` walks past `m` elements. So it compares 20 times in a million elements, and walks past a million of them or more. The theorem is right, and silent about it.
- *When the compiler changes:* nothing.

**Candidate 3: methods as values.** A small language with two words, *done* and *ask*, in [methods.hthr](../../lib/std/cost/methods.hthr):

```heather
inductive Method<Q, A, R> {
    done(r: R),
    ask(q: Q, then: A → Method<Q, A, R>)
}
```

- *What the theorem says:* what no other can say, something about **every** method. `search_needs`: whoever finds the place of each key among `n` elements needs `log₂ n + 1` questions for some key, rounded down. So nobody finds a better way than binary search.
- *What a person writes:* the method a second time, as a value (10 lines), and that the program is this method (50 lines).
- *True and misleading:* **the method may not be the program.** "They return the same" isn't enough, by the trap of [§1](#1-the-problem). `lower_bound_is_halves` says more: the same place, and exactly one round for each question. And the questions are chosen: a hash table asks another one, and is faster.
- *When the compiler changes:* nothing.

**Recommended (question 194): separate them,** and don't derive one from the other.

- *The guard* is `time_le`, about compiled code. It is one line for most loops, and says the number. If the optimizer finds a formula, it gets better, and should.
- *The method* is counted as it is written, by its rounds and comparisons. That is built, no compiler is in it, and it holds for lists of any length.
- *Methods as values* only where one wants to say that nothing better exists.
- `BigO` of a computed number is a short way to read it, and never the only thing that is claimed.

### Decisions for the abstract model

Each has a recommendation, and `operations` does it that way today, where it can. All of them can be changed later, with the numbers in the theorems.

**195. How does something grow if a word has 64 bits?** See `sort_constant` above.

- *A textbook* lets a word grow with the input: it has at least `log₂ n` bits, so that it can hold a place in the list. For each input size that is another machine.
- *(a)* Theorems about compiled code say the number. *Recommended.* `17 * n * n + 10 * n + 1` means something for `n = 1000`, and "O(n²)" doesn't.
- *(b)* The program is read once for each size of a word, and the theorem is about all of them. But then it's about programs that nobody runs, and the compiler has only words of 8, 16, 32 and 64 bits.

**196. What does an addition of numbers of any size cost?** Take the millionth Fibonacci number, with a loop on ℕ: a million additions. But the result has 694,241 binary digits, or 10,848 words, and the numbers on the way are half as long. So about 5 billion words are added.

- *A textbook* has both: 1 for each operation, or as much as the numbers have digits. With the first, one can hide any amount of work in a few multiplications.
- *(a)* ℕ gets no price at all. *Recommended.* Today a function on ℕ isn't compiled. If it is one day, `+` on ℕ is a loop over words, and has a theorem about its time like every function that is called.
- *(b)* A price of 1. It would be the first operation that costs less than it does.

A count that stands beside the program can choose: `Loop::work` has a price that may look at the numbers.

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

[`lower_bound`](../../lib/std/cost/lower_bound.hthr) is written once for any kind of number `N`:

```heather
fn lower_bound<N: Natural, A: Compare>(xs: List<A>, key: A) → N {
    let n: N := N.of(len(xs));
    let mut lo: N := 0;
    let mut hi := n;
    while lo < hi && hi <= n {
        let m := lo + (hi - lo) / 2;
        if xs[m] < key { lo := m + 1; } else { hi := m; }
    }
    lo
}
```

| `N` | What one gets |
| --- | --- |
| `u64` | [the same object file](../../crates/k1-cli/tests/objects.rs) as from the search written for `u64`, byte for byte, and [a bound](../../lib/std/cost/native/lower_bound.hthr) on its time |
| ℕ | at most `log₂ n + 1` rounds for each `n`, so it is `O(log n)`, and here that says something. The same theorem at `u64` says "at most 64" |
| any | one proof that it finds the place |

**What a kind of number is.** `Natural<N>` ([natural.hthr](../../lib/std/num/natural.hthr)) has the operations, `toNat` and one more number, `limit`: 2⁶⁴ for `u64`, and 0 for ℕ. A word is the remainder by its limit, and `n % 0` is `n`. So one law is true of both:
`(x + y).toNat() = (x.toNat() + y.toNat()) % N.limit`. `omega` knows this, and works with an `N` as with a word. `Fits<N>(n)` says that `N` has the number `n`.

**What it costs:**

- *The program* has `N` in its first line, and `0` and the length have to say that they are an `N`.
- *The proof* has one theorem more, `middle`: what is true of `lo + (hi - lo) / 2` as a number in ℕ. All that follows is about ℕ, and doesn't know that there are words. Without `middle` it works too, but `omega` then takes three times as long as with words, since each fact has the case "or there is a limit".
- *The theorem* asks for `Fits<N>(len(xs))`. The program doesn't: with `u8` and 300 elements it searches the first 44, and the theorem says nothing.
- *In the model that counts operations* a round takes 10 at `u64`, and 9 if it is written for `u32`: `x < y` of `Compare` is "not `y <= x`". The optimizer turns the comparison around, so the machine code is the same.

**Where it wouldn't help.** `checksum` adds up words and *wants* them to wrap. A hash or a random number is about 64 bits, and means nothing in ℕ. Such a program has one kind of number.

What a kind of number must have showed on the way: the numbers up to 255. In a word of one bit, 2 is 0, and then the middle of 0 and 1 is outside of the list.

**Minus, 2026-12-24,** about the first version, whose comparison was lent to it: "`F: Operation<A...>`.... blink blink, what is this? (I'm concerned about how we're writing algorithms because we want to ensure things are elegant in code and able to be reasoned about rather than an arcane embedding)". And about `N`: "being generic
over numbers is fine! [...] Though not everything needs to be generic over the number type [...] effectively a possibly bounded natural type is neat". That version is gone (§2). What was in the way then, and what still is:

| Then | Now |
| --- | --- |
| `F: Operation<…>`, `before.call(…)` | gone. Rounds are counted from outside |
| `le` and `less` as arguments | gone. The class `Compare` is an order in which one can find out |
| `n` beside `xs`, with a proof that it is right | gone. `N.of(len(xs))` is never more than `len(xs)`, whatever the limit, and `omega` knows it |
| `nth(xs, i) = Some(x)` in place of `xs[i]` | gone. A theorem about `xs[m]` takes the proof that `m` is inside as an argument, so it is about any such proof |
| `now.snd.fst` | gone. The state of a loop has the names of its variables, `now.lo` and `now.hi` |
| `either_branch(_, λ then => …, …)` | gone. `if less: _ { … } else { … }` takes the next test from the goal, so the proof has the shape of the program |
| `hi <= n` in the test | still there. Heather is to find what a loop keeps ([question 429](../tactics/proofs-that-follow-the-program-design.md#10-questions)), and then it goes |

This is the round of the loop in the proof that the place is right:

```heather
?round := λ now more known => {
    let mid := middle(now.lo, now.hi, more.left);
    if less: _ { known.above(sorted, mid, less) } else { known.below(sorted, mid, less) }
};
```

**203. Which programs are written like this?** Answered: where it helps, and not everywhere. An algorithm that is used on words and whose growth matters gets `N`. Others say ℕ or `u64`.

**The other way,** ℕ in the source that the compiler keeps in a word, "is also troublesome" (Minus, the same day). The trouble is in the numbers in between: `lo` and `hi` are at most `len(xs)`, but `lo + hi` need not fit. [Which numbers of this search can be too large](../native/representations-design.md#ℕ-in-the-source-a-word-in-the-machine-what-binary-search-shows), and what proves that they aren't, stands there.
Minus, later that day: "Feels a bit magic but also is neat and something that is valuable. Though we ideally avoid overrelying on it". It waits. If it is built, then small: for the variables inside a function, and only counts and places. Signatures and fields say their type, the report shows what was done and why, and the library doesn't rely on it.

## 1. The problem

```heather
fn once(x: ℕ, slow: ℕ → ℕ) → ℕ { let y = slow(x); y + y }
fn twice(x: ℕ, slow: ℕ → ℕ) → ℕ { slow(x) + slow(x) }

theorem same: once = twice { Refl() }
```

`twice` does twice the work. But as functions the two are equal, and Heather sees that by looking. So `cost(once) = cost(twice)`, whatever `cost` is. The memory design met
the same trap ([§4 there](../native/memory-design.md#4-traps)): two equal functions can need different amounts of room.

There are four ways out. One can make the work part of what the function does (§2), ask a loop (§3) or describe it with a second function (§4), put it into the result's type (§5),
or ask the code and not the function (§6). I followed merge sort, binary search and the growing vector through each.

## 2. Lending what is counted: tried, and given up

The first version of this library handed the comparison to the program, as something that may remember its calls:

```heather
fn merge<A, F: Operation<Pair<A, A>, Bool>>(before: &mut F, xs, ys: List<A>) → List<A> {
    …   if before.call((y, x)) { Cons(y, merge(&mut before, xs, rest)) } else { Cons(x, merge(&mut before, more, ys)) }
}
```

A program lent a function, and a theorem lent a counter. It is one `merge` both times, and it can't find out what it was handed. That is a real advantage, and it isn't worth its price:

- **Everybody who reads the program pays,** for a question that only a theorem asks. Minus, 2026-12-24: "the program shouldn't need to know that, its distorting how we write code in the typical case for another desirable language feature".
- **The proofs pay more.** An operation that remembers has a state, so each theorem was about two of them, before and after. "It answers like this order" and "these two can't be told apart" needed definitions and theorems of their own.
- **Only what is lent was counted,** so it saw no more than the way of §4.

| Lines, with all proofs | lent | now |
| --- | ---: | ---: |
| merge sort | 394 | 255 |
| binary search, twice before, on ℕ and for any `N` | 427 | 171 |
| the vector | 158 | 109 |
| the counter | 171 | 117 |
| no method is better than binary search, now for any `N` | 233 | 256 |
| the class, with its counter and what they promise | 150 | 49, for the class alone |

The same is proved as before. Two sentences changed: the vector copies "at most" and not "fewer than" `2 * n`, and the counter's bound is an equation now.

**The class stays, for what it is good for:** a program whose *user* wants to lend it something that remembers, such as a source of random numbers or a cache. It is called [`Callable`](../../lib/std/core/callable.hthr), and in Rust `FnMut`.

## 3. Loops, counted from outside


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
fn Loop::work<S, R, K: Semiring>(l: Loop<S, R>, price: S → K, s: S) → K           // `price(s)` for each round, added up
```

Both are written with `Loop::watched(l, watch)`, which makes the same rounds as `l` and lets somebody watch. `Loop::watched_result` proves that the result stays the same.

`round_count(euclid::loop, (1071, 462))` computes to 3. The theorem says that it is at most `width(a) + width(b)`, the number of binary digits, because each round makes that sum smaller. One gives `Loop::round_count_le` two things: how many rounds are left at most in a state,
and an invariant. What stands behind `decreases` is always a bound already (`Loop::round_count_le_measure`), but often a bad one: here `b`, which is 462.

*Limits:* only loops, no functions that call themselves. And a loop inside a loop has its rounds in the price of the outer one, which one has to write.

**A price for each round** is how the vector is counted. One push can copy everything:

| push | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | together |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| copies | 0 | 1 | 2 | 0 | 4 | 0 | 0 | 0 | 8 | 15 |
| places | 1 | 2 | 4 | 4 | 8 | 8 | 8 | 8 | 16 | |

`push_all` has a loop, and `push::copies(v)` says what the push in one round copies. `Loop::work` adds them up:

```heather
fn push_all::copies<A>(v: Vec<A>, xs: List<A>) → ℕ { Loop::work(push_all::loop, λ now => push::copies(now.snd), (xs, v)) }
```

The proof is a potential: `saved(v) = 2 * size - places` is what earlier pushes paid ahead. Each push pays 2, and that covers its copies and what it adds to `saved`. [amortized.hthr](../../lib/std/cost/amortized.hthr) has the lemma that turns such a step into a bound on a loop.

**Union-find was in the library already,** and shows a third way for functions with a budget. `uf_walk(n, parents, i)` climbs until it is at the root, or until its budget of `n` steps is used up. The file writes the number of steps as a function next to it. That alone would be §4.
But `walk_enough` connects the two: a walk with a budget of only `log₂ n` finds the same root. That is a theorem about `uf_walk` itself.

## 4. A function beside the program

Merge sort calls itself, so there is no loop to ask. Beside `merge` stands a function with the same branches, which gives a number in place of the list:

```heather
fn merge<A, K: Compare>(key: A → K, xs, ys: List<A>) → List<A> decreases len(xs) + len(ys) {
    match (xs, ys) {
        (Nil, _) => ys,
        (_, Nil) => xs,
        (Cons(x, more), Cons(y, rest)) => if key(x) <= key(y) { [x, ..merge(key, more, ys)] } else { [y, ..merge(key, xs, rest)] },
    }
}

fn merge::comparisons<A, K: Compare>(key: A → K, xs, ys: List<A>) → ℕ decreases len(xs) + len(ys) {
    match (xs, ys) {
        (Nil, _) => 0,
        (_, Nil) => 0,
        (Cons(x, more), Cons(y, rest)) => 1 + if key(x) <= key(y) { merge::comparisons(key, more, ys) } else { merge::comparisons(key, xs, rest) },
    }
}
```

**The proof follows the program.** A theorem can call itself on smaller lists like the function does, and `if first: key(x) <= key(y)` in a proof takes the step of the program's `if`. This is all of "merging `a` and `b` elements compares at most `a + b` times":

```heather
theorem merge_comparisons<A, K: Compare>(key: A → K, xs, ys: List<A>): merge::comparisons(key, xs, ys) <= len(xs) + len(ys) decreases len(xs) + len(ys) {
    rw(merge::comparisons);
    match (xs, ys) {
        (Nil, _) => by omega,
        (Cons(x, more), Nil) => by omega,
        (Cons(x, more), Cons(y, rest)) => if first: key(x) <= key(y) {
            have ih := merge_comparisons(key, more, [y, ..rest]);
            by omega
        } else {
            have ih := merge_comparisons(key, [x, ..more], rest);
            by omega
        },
    }
}
```

The length, the same elements, the order and the equal keys are proved in the same shape. `merge_sort_comparisons` puts it together: at most `n * ⌈log₂ n⌉`. Ten cards take 23, where the bound says 40.

**Sorting goes by a key,** such as `λ p => p.age`. Two people of the same age are no reason for another kind of order, and that they keep their order is easy to say: those with the key `k` come out as they went in.

### What ties the number to the program

**No theorem can.** §1 says why: there is none between a function and its work. If somebody forgets a comparison in `merge::comparisons`, or changes `merge`, all proofs go on working. This was the reason for lending: a lent counter sees each call that the program makes, so there nobody can forget one. That is what we gave up for programs that read plainly.

What ties the two here is that they have the same text, and a person has to see to it. **Heather should write the second function** from the first, each time the file is checked. [Counting in a function that calls itself](counting-design.md) compares four ways, with everything written out, and recommends that one ([question 204](../questions.md),
[issue](../../issues/count-a-program-from-its-text.md)).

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
| Merge sort, binary search | One `step(1)` before each question. The bound is the same recurrence as in §4 |
| The vector | `step(1)` for each element in `larger`. Then `push` and everything that pushes have the type `Steps<…>` too. The potential is the same |
| What it counts | What the author marks |

It is the cleanest of the four on paper. The cost is part of the program, and the theory has two views of it: one in which steps count, and one in which they are gone, so that behaviour can't depend on cost.

*Against it:* every function that calls a function with steps has steps itself. `map` needs a second version, and so does everything in the library that one wants to use. That is the second kind of function that Minus decided against, and that the
[memory design](../native/memory-design.md#why-still-not) found too expensive. And `step(1)` stands where the author put it. Forget one, and the theorem is about fewer steps than there are.

**What it does better:** a function that is handed another function has the cost of its argument in the type. In §4 the second function would need a second argument, for the cost of the first.

**Its two views exist here without a new kernel rule.** `merge_sort` is the view without cost and [`merge_sort::counted`](../../examples/loops-sketch/counting/written.hthr) the one with it. That behaviour doesn't depend on cost is a theorem for each function ([§4](#what-ties-the-number-to-the-program)), and not one rule for all.
I see no reason here to change the decision against effects.

That answers the three points of [cost-aware-semantics](../../issues/cost-aware-semantics.md): the two views need no new rule, a cost theorem speaks of every input and every order, and merge sort is the worked example.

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

**It joins with §3 and §4 and doesn't replace them.** The number of rounds and calls depends on the algorithm, and is proved about the source. What one round costs depends on the compiler, and there a program can add it up. Together they give `time <= a * calls + b`.

## 7. Work, room and time

Three designs look at the same programs. This is how the growing vector looks in each:

| | Work | Room | Time |
| --- | --- | --- | --- |
| What is counted | copies | words asked for and given back | cycles |
| Where it is | beside the source: `push::copies` | in the code before it is optimized | in the code after it |
| The theorem | `calls < 2 * n` | `needs(fill(n)) <= 3 * n + 1`, in the sketch of the [memory design](../native/memory-design.md#6-how-much-is-enough) | later |
| The proof | a potential | an invariant: after `i` pushes the vector has at most `2 * i + 2` places, and at most `3 * i + 1` were held at one time | one price for each call and each round |

They fit, for three reasons:

- **The heap is lent,** as `h: &mut H`, and theorems there hold for every heap. That is no trick for counting: a program really has a heap, and asks it for memory. How many words it gave is something that a heap can say.
- **Prices are numbers in any ordered ring.** A price can be a number of cycles that the third design has proved for the routine behind `call`.
- **The mathematics is shared:** sums, recurrences and growth don't know what is counted. Potentials fit whatever adds up, such as all that an arena gives.

**What is held at one time doesn't add up.** It is a maximum, so potentials don't help there, and one needs an invariant. I tried it with a vector that has only its numbers (places, need), where a full one of `p` places moves to `2 * p + 4`, as in the memory design. For six elements that needs 16, as there.
`need <= 3 * n + 1` then takes 14 lines with `either_case` and `Loop::count_rule`. The sketch in the memory design took about 60, but it also has the list of requests, which my model leaves out.

## 8. The mathematics

All of it is in `lib/std/cost` and doesn't depend on how one counts. It holds in any ordered ring, and harmonic sums need a field.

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
| Lending the program what is counted | §2: it was built, and it makes programs and proofs worse |
| One theorem `Refl()` for each `n` | Good as an example, and no bound for every `n` |

## What is left

- **What the vector holds.** That it holds what was pushed is shown by an example, and not proved.
- **Long sequences in a union-find.** Each `find` climbs at most `log₂ n` steps. Because `find` shortens the way for later ones, many of them need far fewer together. That proof is long and isn't here.
- **Compiled programs.** [What isn't there yet](#how-it-is-made): loops that count down or in other steps, machine code, and a model of a processor.
- **[Functions that count](#4-a-function-beside-the-program)** are written by hand.
- **More of the small kernel.** 23 of the proofs take it more than 20 million steps, and 16 of those are examples. Those rest on the fast kernel alone.

## Questions for Minus

**190.** Running time is about the compiled program, for a model that the theorem names (answered, 2026-12-24).

**194 to 199** are answered: a guard and the complexity of a method are [two things](#a-guard-and-the-complexity-of-a-method), and there are [five decisions](#decisions-for-the-abstract-model) about what the abstract model counts.

**203** is answered: a program is written [for every kind of number](#one-program-for-every-kind-of-number) where it helps, and not everywhere.

**204** is new: should Heather write [the function that counts](counting-design.md)?

191 is gone: a plain `sort(xs)` needs nothing handed in.

**192. Should Heather make the rule of a function that calls itself?** "Probably" (Minus, 2026-12-24). The previous toolchain had it as `f::induct` and `induct f(x)`, with [a design](../tactics/functional-induction-design.md). For `merge` it says: "to show something of every call, show it of each way through the body, and assume it of the calls inside". Since a theorem can call itself where the function does, `merge_sort.hthr` needs no such rule any more. The program's branches are written out again in each proof, and that is what `induct` would save.

**193.** `n.log2_up()` stays, until `⌊x⌋`, `⌈x⌉` and `⌈log₂ n⌉` can come together with the reals (agreed, 2026-12-24).
