# How a value is kept in machine words, and how to choose another way

**Proposed, 2026-12-24.** The laws below are checked in [representations.hthr](../../examples/compiler-sketch/representations.hthr). The compiler doesn't use them yet.

Minus: `way == 0` shouldn't be something that one has to know, and a library should be able to say that `None` is a null pointer. The first is done: the C header has an `enum` with the
constructors' names. This is about the second.

## The example

```heather
struct Handle { address: u64, real: address ≠ 0 }

fn find(table: List<u64>, name: u64) → Option<Handle>
```

**By default** an `Option` that a function returns is a number for the constructor and the value. In C that is a struct of two words, `way` and `value`. It works for every type, and nobody has to do anything.

**A `Handle` is never 0**, so 0 is free to mean `None`. Then the result is one word, and in C a plain pointer:

```c
void *find(const uint64_t *table, uint64_t table_length, uint64_t name);   /* NULL is None */
```

## What a library writes

How to put a value into words, how to get it back, and a proof that this gives the same value:

```heather
struct Represented(A: Sort, ways: Ways()) {
    put: A → Left(ways),
    get: Left(ways) → A,
    back: (x: A) → get(put(x)) = x
}
```

`ways` is what the compiler already has for results: one list of machine types for each way to return. `[[], [u64]]` is the default for `Option<u64>`, with two ways, and `[[u64]]` is one word.
For `Option<Handle>`, `put` gives 0 for `None` and the address for `Some`. `get` tests for 0, and that test is also where the `real` of the new `Handle` comes from. The proof is two cases.

**The proof is what makes this safe to offer.** Someone could want the null pointer for `None` in `Option<List<u8>>` too. But `Some([])` can be a null pointer as well, so C couldn't tell them apart. There is no such `back`:
`no_empty_for_none` in the example file proves it. The mistake shows when the library is checked, and not when a program runs.

`back` alone is enough. Some words may stand for no value, and `get` can answer anything for those. If C passes such words as an *argument*, that is something that the caller has to make sure of, and it is listed with the
other [assumptions about the caller](../trust-base.md#object-files), or tested at the entry if it can be.

## How it fits what is there

**The reader (`by read`).** `Passing` says today how each argument and result goes into words, with `put` for an argument and `out` for a result. These come from the shape of the type, and nothing else can supply them. With a
`Represented` for the type, the reader takes its `put`. Two things follow:

- To *return* an `Option<Handle>`, the code computes `put(x)`. `put` is an ordinary function, so the reader reads it like any other. `None` in an arm becomes 0, and nothing is tested at run time.
- To *match* on one that is held in a word, the code matches on `get(w)` instead, which is the same value by `back`. `get` is an ordinary function too: here it is `if w == 0`.

So no code is written by hand, and there is no second proof about code. This also takes away a limit. A choice can't be a parameter or a loop's state today, since nothing stores which constructor it is.
With a representation in one way, something does. The default could be one as well: `[[u64, u64]]`, a number and a value, with zeros for `None`. Then every `Option` could be passed and stored.

**Structs** go field by field, as now. A field whose type has a representation takes the words of that. `struct Entry { key: u64, handle: Option<Handle> }` is two words. The proof for the struct follows from its fields' proofs,
and the compiler makes it. A representation for the whole struct comes before those of its fields.

**In memory** the same law is there for bytes. [`Stored`](layout-design.md#52-layer-3-what-is-stored) of the layout library has `read`, `write` and `round`, which are `get`, `put` and `back`, and a size. That library was built for the old
toolchain and has to be ported. Then an array of `Option<Handle>` needs no new proof: first to a word with `Represented`, then to bytes with the word's `Stored`. `Stored::map` is that step. So there is one law with two targets,
words for registers and bytes for memory, and offsets and padding stay in the layout library.

**Addresses.** `find` returns a number here. What it points to, and who may use it, belongs to [ownership](../language/ownership-k1-design.md). The [tagged pointers of section 6](compiler-design.md#6-the-intermediate-language) also need a fact about all
addresses, such as "below 2^47". That fact would be a parameter of the `Represented`.

## Wider: from the type down to the hardware

*A direction, 2026-12-24. Nothing of it is built or checked, apart from the sketch of `Vec`.* Minus, about [a `Vec` as Rust has it](../../examples/compiler-sketch/raw_vec.hthr): "Some abstraction over raw pointers is fine. Effectively some types could have special ways they compile too, like data representation IR could be a whole thing? which can reason ever closer to actual hardware".

**`Vec` is the same question as `Option<Handle>`,** one step further. How is a list that grows kept? As a block, a length and its room. How is a block kept? As an address. So there is a ladder, and on each step one speaks of what matters there:

| What one sees | What one can say there |
| --- | --- |
| `Vec<Particle>`: a list of items | what `push` gives |
| a block, a length, room | that a loop asks for memory once |
| words, and which of them stand together | that `x` of all particles lies in one row, so sixteen of them are added in a round |
| bytes at addresses | alignment, cache lines, what C sees |

A proof stays on the highest step on which its claim can be said. The compiler knows the lowest ones: words, and *an owned block* as its abstraction over raw pointers. What is between them is library.

**The law has to be a little weaker than `back`.** Two vectors with the same items and different room are the same list. So it is not "put it into words and get it back", but "each kept value means one value":

```heather
struct KeptAs(A, R: Sort) {
    means: R → A,                  // a block with 3 of 8 places used means a list of 3
    good: R → Sort,                // which `R` are allowed: `len <= room`, the first `len` places are written
}
```

And an operation is kept by another one if the square closes: `means(raw_push(r, x)) = push(means(r), x)`, for every good `r`, and the result is good again. `Represented` is the case where there is also a `put`. Steps compose, since `means` are functions.

**Three examples have to fit before anything is built.** If one law covers them, it is the right one:

1. `Option<Handle>` in one word, with 0 for `None`. No memory, and `put` exists.
2. `Vec<A>` as block, length and room. Many kept values for one list, and an owner inside.
3. `Vec<Particle>` in columns, one block for each field. The program says `∑ p ∈ ps, p.x`, and the loop goes into the vector registers.

**What to beware of:** a language of layouts that wants to describe everything. A description is worth having only for what comes up again and again, such as fields side by side, columns, a free value for `None`, or bits packed into a word. Each is a function in the library that gives a `KeptAs` with its proof. For all else one writes `means` by hand.

### ℕ in the source, a word in the machine: what binary search shows

*From the work on costs, 2026-12-24. The theorems are checked.* [`lower_bound`](../../lib/std/cost/lower_bound.hthr) is written for any kind of number `N`, and `N = ℕ` and `N = u64` are the same text. [methods.hthr](../../lib/std/cost/methods.hthr) proves that they do the same:

```heather
theorem lower_bound_as_in_nat<N: Natural, A: Compare>(xs: List<A>, key: A, fits: Fits<N>(len(xs))): (lower_bound(xs, key): N).toNat() = lower_bound(xs, key)
```

The only assumption is that the length fits. For a list in memory it always does. So here `u64` is a way to keep ℕ in which `means` is `toNat`, and the square closes for the whole program.

**Which numbers could have been too large on the way?**

| Number | At most | What shows it |
| --- | --- | --- |
| `lo`, `hi`, `m` | `len(xs)` | the test `lo < hi && hi <= n` |
| `m + 1` | `hi` | `m < hi` |
| `hi - lo` | `len(xs)` | and it isn't below 0, since `lo < hi`. In ℕ `3 - 5` is 0, and in `u64` it is almost 2⁶⁴ |
| `lo + hi`, if one writes `(lo + hi) / 2` | `2 * len(xs)` | nothing. It fits only if the list has fewer than 2⁶³ elements, and the length alone says "below 2⁶⁴" |

`omega` finds the first three where they stand, from the tests around them, without any help. For the last it gives a counterexample. With `len(xs) < 2 ^ 63` it finds that too, and no program on x86-64 can address so many bytes. So the compiler could know it for every list in memory.

**What this suggests for programs on ℕ:** at each `+` and `*`, ask `omega` whether the result fits, with the facts that hold there. If it does, the operation on words is the one on ℕ. If it doesn't, the message can name the number: "`lo + hi` can be `2 * len(xs)`". Nobody has to say `u64`, and nothing wraps in silence.

**Where it doesn't work by itself:**

- *Sums of the user's numbers,* such as what the edges of a graph cost, or a checksum. No test in the program bounds them.
- *Twice a length:* a vector that doubles its room asks for `2 * n` places. Whoever gives out memory refuses that before it is too large, and this has to be a fact for `omega`.
- *What a loop keeps.* Today the test of the search repeats `hi <= n`, because nothing else tells `omega` ([issue](../../issues/loop-invariant-in-source-k1.md)). A program on ℕ needs that as much.

## In steps

1. `Represented`, a table `register represented`, and the reader takes `put` for results. The header gets a pointer type if the library says so. Test: `find` from C.
2. `get`, for parameters and matches, and the loops' states.
3. The default in one way, so that every choice can be passed and stored.
4. Bytes, once the layout library is on K1.

## Questions for Minus

The numbers go on from [section 12 of the compiler's design](compiler-design.md#questions-about-object-files).

27. **Does a type have one representation, or can a function choose?** *Example:* `find` is called from C, where NULL is natural, and from Heather, where two words might be faster. *Recommended:* one for a type, registered
    beside it. Whoever wants another one writes a new type around it, as with `Handle`. Then two functions always agree on what they pass each other.
28. **Who may register one for a type that isn't theirs?** *Example:* two libraries both say how `Option<Handle>` is kept, and a program uses both. *Recommended:* only the module that declares one of the types in it, so here the module of `Handle`.
    A second one for the same type is an error.
