# Numbers in ℕ, kept in words

Status: **decided, 2026-12-24: we wait.** Nothing of it is built, until a real program asks for it. Minus agreed to the recommendation at the end (it was question 32).

**In short:** a function could use ℕ for its own places and counts, and the compiler would keep them in `u64`, if it can prove that they fit. It works, but in the programs that we have it saves little.

## What it is

Binary search, as one writes it today and as one could write it:

```heather
// Today. It compiles.                               // With numbers in ℕ. It is refused today.
let mut lo: u64 := 0;                                let mut lo := 0;
let mut hi: u64 := BitVec::ofNat(len(xs));           let mut hi := len(xs);
while lo < hi && hi.toNat() <= len(xs) {             while lo < hi && hi <= len(xs) {
    let m := lo + (hi - lo) / 2;                         let m := (lo + hi) / 2;
    if xs[m.toNat()] < key {                             if xs[m] < key {
        lo := m + 1;                                         lo := m + 1;
    } else {                                             } else {
        hi := m;                                             hi := m;
    }                                                    }
}                                                    }
```

- *What one gains:* no `toNat`, no trap in `(lo + hi) / 2`, and a proof about the search never mentions words.
- *What one pays:* one has to know when the compiler finds a reason and when not. That is the magic in it.

**A small piece of it is there already.** In `for i in len(xs)` the `i` is in ℕ, and the compiler keeps it in a register. Nobody has to think about it, since the reason is always the same: `i < len(xs)`. And since 25 December, so is a field in ℕ, if the struct has a proof of how large it is, such as `used <= room` in a vector ([how](compiler-design.md#7-reading-a-function)). There the reason is written in the type, so nothing is guessed.

## The rules, if we want it

1. **Only inside a function,** for its own variables. What it takes and gives back, and the fields of a struct, say `u64` or another type themselves. So no signature and no layout depends on what the compiler could find out.
2. **Only for places and counts,** where the reason is the length of something in memory. Sums and products of data are written in words.
3. **Always visible.** `heather build --report` and the editor say it:

   ```text
   lower_bound: `lo`, `hi` and `m` are in a `u64`, since they are at most `len(xs)`
   ```

4. **Never slower in silence.** If a reason is missing, the program is refused. There is no test at run time and no large number behind one's back.
5. **Nothing relies on it.** The library goes on with `u64`, and with [`N: Natural`](../library/cost-design.md#one-program-for-every-kind-of-number) where an algorithm is for both.

**Where the reasons for the search come from:** `len(xs)` fits, since the list is in memory. `lo < hi` is the loop's test, so `m + 1` is at most `hi`. And `hi <= len(xs)` is in the test too, because `xs[m]` needs it. The compiler has to find nothing that isn't written there.

## What does `lower_bound` give back?

By rule 1 it can't be ℕ.

| | `→ u64` | `→ Place(xs)` |
| --- | --- | --- |
| What it is | a word | a struct with a word and the fact that it is at most `len(xs)`. In a register it is the same `u64` |
| What a caller knows | nothing, until they use a theorem about the function | that it is a place in `xs` or its end, from the type |
| When `xs` changes | the number stays, and nobody says whether it still means something | it is a place in the *old* list. To go on, one says why it is one in the new list, which is one line after a `push` |
| In a struct | like any word | the list has to stand beside it, since the type names it |

`Place` isn't new to the compiler. It is five lines of ordinary Heather, and functions that take one and give one back compile today:

```heather
struct Place<A>(xs: List<A>) {
    at: u64,
    inside: at.toNat() <= len(xs),
}
```

*Recommended:* `u64`, as the library does it now, and `Place(xs)` where the caller goes on with `xs[p]`. Both are useful without numbers in ℕ. A loop can't walk with a `Place` yet, because of [a gap in `omega`](../../issues/omega-doesnt-take-a-field-under-tonat.md).

## One that is refused

```heather
let mut total := 0;
for x in xs { total := total + x.toNat(); }
```

```text
`total + x.toNat()` may be too large for a `u64`, and nothing here says how large it gets.
Keep `total` in a `u64`, if it may start again at 0 after 2^64 - 1.
```

Each `x` fits, but the sum may not. If something says that the list is short, a proof could be found. Rule 2 doesn't look for one: whether a program compiles should be clear from reading it.

**The rules also refuse a program that we have.** [`wc`](../../examples/world/wc.hthr) counts lines, words and bytes in ℕ. Its input comes in pieces, so no list in memory is as long as the count, and it gives the counts back in a struct. As a program it needs `u64` there, and has to say so.

## One where you wouldn't want it

Runs of equal bytes are written as a byte and how often it comes, also in one byte:

```heather
let mut run := 0;              // at most len(xs), so it fits in a `u64`, and all rules are kept
…
out.push(BitVec::ofNat(run));  // a `u8`. For a run of 300 it is 44
```

The compiler does what the source says, and the output is wrong. This program is *about* the limit of a word, and `run: u8` with `if run = 255 { … }` shows it. The same goes for hashes and checksums, which are meant to start again at 0.

## What was tried

[`numbers.hthr`](../../examples/compiler-sketch/numbers.hthr) has all of the search, checked and without axioms:

- **`While::runs_in_words`:** any `while` on numbers does the same as the one on words, if each round leaves numbers that fit.
- **`same_place`:** the search above, as it is written on ℕ, finds the same place as the one on words, for every list shorter than 2⁶⁴.
- **`(lo + hi) / 2`** is done with `(lo & hi) + ((lo ⊕ hi) >> 1)`. That is right for any two words, so nothing has to be shown for it.

In a trial, the compiler also made code for that loop on words, while its test and the place in `xs` were still written as numbers. The proofs about the rounds were by hand. It needed two small changes, which aren't in the tree: the reader has to take the field of a pair that is written out, in an expression (`read/view.rs`) and in the pattern of a rule (`read/forms.rs`).

What would be left to build: a pass before the reader that finds the variables, asks `omega` for each reason and writes the loop on words, also into both arms of an `if`. And the two messages. It would stand in front of the reader, so the reader stays as it is.

## Recommendation

**Not now,** and so it was decided. In `lib/` and `examples/` I found two programs that would use it, this search and `wc`, and the rules refuse `wc`. The search compiles on `u64` today, and `N: Natural` gives the same algorithm on ℕ with one proof. I would build it when three programs that we want to compile have a `while` over places in ℕ.

If you want it earlier, the smallest step is a `while` with one variable that counts up to a length. That is `for i in len(xs)` with another way to stop.
