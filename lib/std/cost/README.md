# How much work a program does

Theorems such as "sorting `n` things asks at most `n * ⌈log₂ n⌉` questions", about the function that one runs, and the mathematics for them.
The [design](../../../docs/library/cost-design.md) says why it is made this way, and what it can't see.

`import std::cost;` gives the tools. Each program has its own import, such as `import std::cost::merge_sort;`.

## Start here

[lower_bound.hthr](lower_bound.hthr) shows how a loop is counted, and [merge_sort.hthr](merge_sort.hthr) a program that calls itself.

## To count something in a program

**The program stays as it is.** Nobody who reads it has to know that somebody counts.

**Rounds of a `while` or `for`:** the loop of `f` is `f::loop`. `Loop::round_count` counts its rounds, and `Loop::work` adds up a price for each:

```heather
theorem euclid_rounds(a, b: ℕ, h: b <= a): Loop::round_count(euclid::loop, (a, b)) <= width(a) + width(b)
```

`Loop::round_count_le` proves such a bound. One says how many rounds are left at most in each state, and shows that a round makes it less.

**A function that calls itself:** write a second one with the same branches, which gives a number in place of the result:

```heather
fn increment(bits: List<Bool>) → List<Bool> {
    match bits {
        Nil => [true],
        Cons(bit, more) with (carried) => if bit { [false, ..carried] } else { [true, ..more] },
    }
}

fn increment::flips(bits: List<Bool>) → ℕ {
    match bits {
        Nil => 1,
        Cons(bit, _) with (carried) => if bit { 1 + carried } else { 1 },
    }
}
```

No theorem can say that the second counts what the first does ([why](../../../docs/library/cost-design.md#1-the-problem)). So keep the two next to each other, with the same branches in the same order. [Heather should write it](../../../docs/library/counting-design.md) one day.

**A few calls that are expensive,** among many that aren't: say what the cheap ones save for them. [amortized.hthr](amortized.hthr) has the idea and the theorems.

## The programs

| File | What is proved |
| --- | --- |
| [merge_sort](merge_sort.hthr) | the result is sorted by a key and has the same elements, equal keys keep their order, and it takes at most `n * ⌈log₂ n⌉` comparisons |
| [lower_bound](lower_bound.hthr) | binary search finds the place in at most `log₂ n + 1` rounds, for every kind of number. [On words](native/lower_bound.hthr) it is compiled, as well as if it were written for them |
| [growing_vector](growing_vector.hthr) | `n` pushes copy at most `2 * n` elements |
| [binary_counter](binary_counter.hthr) | counting to `n` flips fewer than `2 * n` bits |
| [euclid](euclid.hthr) | at most as many rounds as both numbers have binary digits together |
| [methods](methods.hthr) | nobody finds a place in a sorted list with fewer questions than binary search |
| [union_find](union_find.hthr) | `find` of [std::data::uf](../data/uf/union_find.hthr) climbs at most `log₂ n` steps |
| [kruskal](kruskal.hthr) | the cheapest way to connect `n` nodes, by [Kruskal's algorithm](../graph/kruskal.hthr) with that union-find: `m * ⌈log₂ m⌉` comparisons for `m` edges, and `4 * log₂ n` steps for each |

## Running time

How many operations the compiled code does, for any function that `by read` can read. The [design](../../../docs/library/cost-design.md#the-same-search-as-one-writes-it) says how it works, and [when to use this and when to count rounds](../../../docs/library/cost-design.md#a-guard-and-the-complexity-of-a-method).

**A loop that counts needs no proof.** One writes the bound, and Heather computes it and compares:

```heather
theorem sort_time: sort::native.time_le(operations, λ xs n _ => 17 * n.toNat() * n.toNat() + 10 * n.toNat() + 1) { sort::native.time_counted(Refl()) }
```

It finds loops that go up to anything known at the start, such as `n`, `len(xs)`, `n / 2`, `n * m` and `100`, or to the counter of the loop around it. They may go in steps, as with 64 bytes in a round. And it finds loops that go down.

**I don't know the number.** Write any, such as `λ xs n _ => 0`. The message has the right one:

```
error: the bound that the code gives is 17 * #1 * #1 + 10 * #1 + 1, where #0 is the first argument
```

It has this form: products first, with the most factors in front, then the arguments in their order, and the number last. `29 * n + 8 * m` is refused if `m` is the first argument, since the two sums are compared as they stand. For a large function there may be no message, only that the bound is refused ([an issue](../../../issues/compute-a-goal-on-request.md)).

**Loops that share a way** are found too. In `json_scan`, the loop over the text goes on where a loop inside of it stopped. So nobody can say how many rounds each has, but together they go past each byte once:

```heather
theorem json_scan_time: json_scan::native.time_le(operations, λ xs n _ => 68 * n.toNat() + 3) { json_scan::native.time_counted(Refl()) }
```

So are two counters of which one moves, as in a merge, and steps of a length that only the run knows. In `lz4`, both the input and the output pay: `8 * m.toNat() + 29 * n.toNat() + 1` for `m` bytes of room and `n` bytes to read. Such a bound is a sum, without products. [How it works](../../../docs/library/cost-design.md#loops-that-share-a-way).

**The answer in the bound:** a search stops where it finds something, and `time_by_answer` can say so:

```heather
theorem find_byte_time: find_byte::native.time_le(operations, λ xs n c fits => 5 * (find_byte(xs, n, c, fits)).toNat() + 4) { find_byte::native.time_by_answer((), Refl()) }
```

The `()` stands for the functions that `find_byte` calls. It calls none, and has to.

**By hand:** if the message says that nobody pays for a loop, one says how many rounds are left at the start of each loop, as in `lower_bound_time`:

```heather
theorem lower_bound_time: lower_bound::native.time_le(operations, λ xs c n _ => 9 * (n.toNat().log2() + 1) + 3)
```

**The optimizer's code:** `time_le` is about the code as it is read. That also has a comparison for each thing that the source proves and nothing tests, such as `i - k < n` in the sort. The optimizer learns from them and drops them. `sort::native.better()` is a `Native(sort)` carrying the optimizer's refinement proof, so `sort::native.better().time_le(...)` bounds it directly; `code_time_le` takes any code `c` together with a `Refines` proof tying `c` to the function.

**Another model:** `operations` is a value of `Prices`, and one can write others. `InsertionSort::comparisons` counts how often two bytes are compared. If the price depends on what came before, as with a cache, it is a `CostModel`, and the theorem says `cost_le`.

| File | |
| --- | --- |
| [native/examples](native/examples.hthr) | `memcpy`, `memchr`, binary search and insertion sort. Start here |
| [native/lower_bound](native/lower_bound.hthr) | the search that is written for every kind of number, at `u64` |
| [native/optimized](native/optimized.hthr) | insertion sort after the optimizer |
| [native/sieve](native/sieve.hthr) | a program from the race, with its text, its code and its time in one file. Its rounds get shorter, and they are added up |
| [native/calling](native/calling.hthr) | functions that call others, and themselves |
| [native/adding_up](native/adding_up.hthr) | a machine with a cache: a bound that is inferred, and a better one by hand |
| [native/visits](native/visits.hthr) | how often a program looks at one place of a list. [`find_byte`](../../../bench/programs/find_byte/time.hthr) looks at each byte at most once |

Programs of the [race](../../../bench/README.md) have their time beside them, in `time.hthr`: [a regular expression](../../../bench/programs/automaton/time.hthr), [a hash table](../../../bench/programs/count_words/time.hthr), [a radix sort](../../../bench/programs/radix_sort/time.hthr), [an interpreter](../../../bench/programs/interpreter/time.hthr), [insertion sort](../../../bench/programs/insertion_sort/time.hthr), [a sum in vector registers](../../../bench/programs/sum_in_lanes/time.hthr), [JSON](../../../bench/programs/json_scan/time.hthr), [a merge](../../../bench/programs/merge/time.hthr), [UTF-8](../../../bench/programs/utf8_valid/time.hthr), [unpacking LZ4](../../../bench/programs/lz4/time.hthr), [a bubble pass](../../../bench/programs/bubble_pass/time.hthr) and [a search for a byte](../../../bench/programs/find_byte/time.hthr).

And what it is made of:

| File | |
| --- | --- |
| [native/time](native/time.hthr) | the time of a run |
| [native/loops](native/loops.hthr) | what one says of the loops, and what has to be shown for it |
| [native/bill](native/bill.hthr) | the dearest way through the code, computed |
| [native/worth](native/worth.hthr) | a dearer bill is worth more, whatever the rounds are |
| [native/bound](native/bound.hthr) | no run takes longer than that |
| [native/claim](native/claim.hthr) | the same for a function and its arguments, and what a proof is made of |
| [native/function](native/function.hthr) | `time_counted`, which tries counting and then paying. Import this one |
| [native/counting](native/counting.hthr) | finds the loops that count, with [facts](native/facts.hthr), [notes](native/notes.hthr), [steps](native/steps.hthr) and [labels](native/labels.hthr) |
| [native/priced](native/priced.hthr) | writes their bill as a [formula](native/formula.hthr) in the arguments, such as `6 * n + 38 * (n / 8) + 24` |
| [native/paying/plan](native/paying/plan.hthr) and [answer](native/paying/answer.hthr) | from rules that say who pays to the time of a function, and to one with its answer in it |
| [native/paying/sums](native/paying/sums.hthr) | sums of numbers that stay open |
| [native/paying/solver](native/paying/solver.hthr) | what follows from inequalities between such sums |
| [native/paying/walk](native/paying/walk.hthr) | goes through the code with the [value](native/paying/values.hthr) of each place as such a sum, and checks the [rules](native/paying/rules.hthr) of each loop |
| [native/paying/unknown](native/paying/unknown.hthr) | what is known of a value that the code reads, or computes before it tests it |
| [native/paying/right](native/paying/right.hthr) | if nothing is wrong, each run is as the rules say |
| [native/paying/find](native/paying/find.hthr) | finds the rules, and with them the bound |
| [native/calls](native/calls.hthr) | the time of a call |
| [native/model](native/model.hthr) | models with a state |
| [processor](processor.hthr) | about how many cycles a loop takes on a processor that does several instructions at once. [Choices](processor/choices.hthr) uses it: is a jump faster here, or a choice without one? |

## The tools

| File | |
| --- | --- |
| [rounds](rounds.hthr) | the rounds of a loop, and what they cost |
| [amortized](amortized.hthr) | costs that are saved for: one step may be expensive if all of them together are cheap |
| [recurrence](recurrence.hthr) | `T(n) <= a * T(n / b) + f(n)`, solved for all three cases, and seven common ones ready to use |
| [growth](growth.hthr) | `BigO`, `LittleO` and `Theta`, with the factor and the start as numbers that one can compute |
| [sums](sums.hthr) | arithmetic, geometric and harmonic sums, and sums of logarithms |
| [log2](log2.hthr) | `n.log2()` and `n.log2_up()`, which are `⌊log₂ n⌋` and `⌈log₂ n⌉` |
| [run](run.hthr) | taking a run of a function apart at its `if`s |

## To prove that the result is right

This is about the same program, so it needs nothing special. [merge_sort.hthr](merge_sort.hthr) shows how such a proof follows a program that calls itself, and [lower_bound.hthr](lower_bound.hthr) how it goes through a loop.

## Common questions

**Is it all the work that a program does?** No, only what somebody counts. `merge_sort` also takes lists apart, and the theorem doesn't mention that. For all of it, see [running time](#running-time).

**Can a price depend on what is done?** Yes, the price for a round in `Loop::work` is a function of the state. Comparing two texts can cost the length of the shorter one.

**In what does one count?** Mostly in ℕ. `Loop::work` takes any semiring, such as fractions of a second. The theorems about [recurrences](recurrence.hthr) and [sums](sums.hthr) are about any ordered ring, so that one can subtract.

**Why isn't the comparison lent to the program, with a counter in it?** That was the first version, and it made [programs and proofs worse](../../../docs/library/cost-design.md#2-lending-what-is-counted-tried-and-given-up).
