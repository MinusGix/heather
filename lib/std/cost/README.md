# How much work a program does

Theorems such as "sorting `n` things asks at most `n * ⌈log₂ n⌉` questions", about the function that one runs, and the mathematics for them.
The [design](../../../docs/library/cost-design.md) says why it is made this way, and what it can't see.

`import std::cost;` gives the tools. Each program has its own import, such as `import std::cost::merge_sort;`.

## Start here

[merge_sort.hthr](merge_sort.hthr) shows how a program that calls itself is counted. [euclid.hthr](euclid.hthr) shows a loop, and is shorter.

## To count something in a program

**What a program calls** (comparisons, copies, reads): lend it to the program as an `Operation`.

```heather
fn total<F: Operation<Pair<ℕ, ℕ>, ℕ>>(add: &mut F, xs: List<ℕ>) → ℕ {
    let mut sum = 0;
    for x in xs {
        sum := add.call((sum, x));
    }
    sum
}
```

A program lends `Plain { does: … }`, which only adds. A theorem says it for everything that can be lent, and for everything that keeps an account of what it `spent`:

```heather
theorem total_cost<F: Operation<Pair<ℕ, ℕ>, ℕ>, K: OrderedRing>({ spent: F → K }, { price: K }, meter: Meter(spent, λ _ => price), add: F, xs: List<ℕ>): {
    let was = spent(add);
    let _ = total(&mut add, xs);
    spent(add) <= was + K.of_nat(len(xs)) * price
} {
    Loop::each_amortized(total::loop, Refl(), λ s => spent(s.fst), price, λ x s => meter.each(_, _), xs, (add, 0))
}
```

To speak of a number of calls, lend `Counting { does: …, calls: 0 }`:

```heather
theorem total_calls<F: Operation<Pair<ℕ, ℕ>, ℕ>>(add: F, xs: List<ℕ>): {
    let mut counting = Counting { does: add, calls: 0 };
    let _ = total(&mut counting, xs);
    counting.calls <= len(xs)
} {
    Counting::calls_le(total_cost(Counting::meter::<Pair<ℕ, ℕ>, ℕ, F, Int>(), Counting { does: add, calls: 0 }, xs))
}
```

**Rounds of a `while` or `for`**: the program stays as it is. The loop of `f` is `f::loop`, `Loop::round_count` counts its rounds, and `Loop::work` adds up a price for each.

## The programs

| File | What is proved |
| --- | --- |
| [merge_sort](merge_sort.hthr) | the result is sorted, has the same elements, equal ones keep their order, and it takes at most `n * ⌈log₂ n⌉` comparisons |
| [binary_search](binary_search.hthr) | what is in the list is found, with at most `log₂ n + 1` comparisons |
| [lower_bound](lower_bound.hthr) | the same for every kind of number: on ℕ it is counted, and [on words](native/lower_bound.hthr) it is compiled, as well as if it were written for them |
| [growing_vector](growing_vector.hthr) | `n` pushes copy fewer than `2 * n` elements |
| [binary_counter](binary_counter.hthr) | counting to `n` flips fewer than `2 * n` bits |
| [euclid](euclid.hthr) | at most as many rounds as both numbers have binary digits together |
| [methods](methods.hthr) | nobody finds a place in a sorted list with fewer questions than binary search |
| [union_find](union_find.hthr) | `find` of [std::data::uf](../data/uf/union_find.hthr) climbs at most `log₂ n` steps |
| [kruskal](kruskal.hthr) | the cheapest way to connect `n` nodes, by [Kruskal's algorithm](../graph/kruskal.hthr) with that union-find: `m * ⌈log₂ m⌉` comparisons for `m` edges, and `4 * log₂ n` steps for each |

## Running time

How many operations the compiled code does. Nothing is lent, and any function will do that `by read` can read. The [design](../../../docs/library/cost-design.md#the-same-search-as-one-writes-it) says how it works, and [when to use this and when to lend](../../../docs/library/cost-design.md#a-guard-and-the-complexity-of-a-method).

**A loop that counts up needs no proof.** One writes the bound, and Heather computes it and compares:

```heather
theorem sort_time: sort::native.time_le(operations, λ xs n _ => (17 * n.toNat() + 10) * n.toNat() + 1) { sort::native.time_counted(Refl()) }
```

It finds loops that go up in steps of 1, to anything known at the start, such as `n`, `len(xs)`, `n / 2`, `n * m` and `100`, or to the counter of the loop around it.

**I don't know the number.** Ask for one with arguments of your own. This fails, and prints `left: 22`:

```heather
theorem which: Option::unwrap_or(up_to_half::native.counted(operations, up_to_half::native.code)(10), 0) = 1 { Refl() }
```

`left: 0` means that some loop isn't of this kind. Then one says how many rounds are left at the start of each, as in `lower_bound_time`:

```heather
theorem lower_bound_time: lower_bound::native.time_le(operations, λ xs c n _ => 9 * (n.toNat().log2() + 1) + 3)
```

**The optimizer's code:** `time_le` is about the code as it is read. That also has a comparison for each thing that the source proves and nothing tests, such as `i - k < n` in the sort. The optimizer learns from them and drops them. `code_time_le` takes any code, such as `sort::native.better()`, which is the code after the optimizer.

**Another model:** `operations` is a value of `Prices`, and one can write others. `sort_comparisons` counts how often two bytes are compared. If the price depends on what came before, as with a cache, it is a `CostModel`, and the theorem says `cost_le`.

| File | |
| --- | --- |
| [native/examples](native/examples.hthr) | `memcpy`, `memchr`, binary search and insertion sort. Start here |
| [native/lower_bound](native/lower_bound.hthr) | the search that is written for every kind of number, at `u64` |
| [native/optimized](native/optimized.hthr) | insertion sort after the optimizer |
| [native/sieve](native/sieve.hthr) | a program from the race, with its text, its code and its time in one file. Its rounds get shorter, and they are added up |
| [native/calling](native/calling.hthr) | functions that call others, and themselves |
| [native/adding_up](native/adding_up.hthr) | a machine with a cache: a bound that is inferred, and a better one by hand |

And what it is made of:

| File | |
| --- | --- |
| [native/time](native/time.hthr) | the time of a run |
| [native/loops](native/loops.hthr) | what one says of the loops, and what has to be shown for it |
| [native/bill](native/bill.hthr) | the dearest way through the code, computed |
| [native/worth](native/worth.hthr) | a dearer bill is worth more, whatever the rounds are |
| [native/bound](native/bound.hthr) | no run takes longer than that |
| [native/function](native/function.hthr) | the same for a function and its arguments, and what a proof is made of |
| [native/counting](native/counting.hthr) | finds the loops that count up, with [facts](native/facts.hthr), [notes](native/notes.hthr), [steps](native/steps.hthr) and [labels](native/labels.hthr) |
| [native/calls](native/calls.hthr) | the time of a call |
| [native/model](native/model.hthr) | models with a state |
| [processor](processor.hthr) | about how many cycles a loop takes on a processor that does several instructions at once. [Choices](processor/choices.hthr) uses it: is a jump faster here, or a choice without one? |

## The tools

| File | |
| --- | --- |
| [operation](operation.hthr) | `Operation`, `Plain`, `Counting`, `Meter`, which says what a call costs, and `Answers`, which says what it answers |
| [rounds](rounds.hthr) | the rounds of a loop, and what they cost |
| [amortized](amortized.hthr) | costs that are saved for: one step may be expensive if all of them together are cheap |
| [recurrence](recurrence.hthr) | `T(n) <= a * T(n / b) + f(n)`, solved for all three cases, and seven common ones ready to use |
| [growth](growth.hthr) | `BigO`, `LittleO` and `Theta`, with the factor and the start as numbers that one can compute |
| [sums](sums.hthr) | arithmetic, geometric and harmonic sums, and sums of logarithms |
| [log2](log2.hthr) | `n.log2()` and `n.log2_up()`, which are `⌊log₂ n⌋` and `⌈log₂ n⌉` |
| [run](run.hthr) | taking a run of a function apart at its `if`s |

## To prove that the result is right

What an operation costs and what it answers are two promises, and a theorem asks only for those that it needs. `Meter` is the first. The second is `Answers(before, less)`: `before` may
remember what it likes, but it always answers like the function `less`. `Comparison(le, less)` says that `less` compares by the order `le`. With both, sorting sorts:

```heather
theorem sorted_numbers(xs: List<ℕ>): {
    let before = Counting { does: Plain { does: λ(p: Pair<ℕ, ℕ>) => leb(Succ(p.fst), p.snd) }, calls: 0 };
    Pairwise(merge_sort(before, xs).fst, λ x y => x <= y)
} {
    sorted_merge_sort(Comparison::along(λ n => n), _, Counting::answers(Plain::answers(_), 0), xs)
}
```

An operation that answers at random still gets the same elements back (`perm_merge_sort`), at the same cost.

For every type of the class `Compare` the comparison is there already. If `before` answers like `goes_before`, then `merge_sort(before, xs).fst = xs.sort()` (`merge_sort_is_sort`).

## Common questions

**Why are costs in a ring `K`, and not in ℕ?** So that proofs may subtract, and a price may be a time. At the end, `Counting::calls_le` and `Counting::amortized` go back to numbers of calls.

**A price is the same for each call. Can it depend on the call?** Yes, `Meter(spent, price)` has a function `price`. Comparing two texts can cost the length of the shorter one.

**Is it all the work that a program does?** No, only what is lent, or the rounds. `merge_sort` also takes lists apart, and the theorem doesn't count that. For all of it, see [running time](#running-time).
