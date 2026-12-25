# Ownership in the source: a trial

*2026-12-25. For Minus, before anything becomes a rule.* The design is in [ownership-k1-design.md](ownership-k1-design.md). Here is what happens if one holds real programs against it.

```heather
let old := a;
a[0] := 5;
(a, old)
```

Today the compiler makes a second block here and says nothing. A check would say that `old` is used although `a` got its memory, and ask for a copy ([question 105](../questions.md)). **What would such a check refuse in the code that we have?**

## The answer

`heather owned FILE` goes through ordinary functions, and through all that they call. It only prints.

| | Functions | Refused |
| --- | --- | --- |
| [`last_first`](../../lib/native/examples/last_first.hthr), [`hgrep`](../../examples/world/hgrep.hthr), [`hlex`](../../examples/world/hlex.hthr) | 15, and 105 behind them | **0** |
| The 42 algorithms of [`bench/programs`](../../bench/programs): quicksort, LZ4, hash table, SHA-256, … | 109 | **2** |
| The compiler's examples, [`lib/native/examples`](../../lib/native/examples) | 752 | 8, and all 8 were written to try exactly this |
| `examples/world` and `first-steps` | 67 | 1: a pair `(a, a)`, where `a` can be of any type |
| The library: `std::world`, `std::memory`, `std::text` | 1211 | 43, and [55 more without views](#an-item-is-only-looked-at) |

**So nobody writes `let old := a; a[0] := 5; (a, old)` in a real program.** For such code the check costs nothing. What it does cost shows in the library, and it isn't what I had expected.

## The rule that was tried

*If a value is changed or given away under one name, no other name for it may be used after that.*

- **Only what lies in memory counts:** a list, a block, or something with one of these in it. Numbers are copied.
- **Two names are fine** as long as both only read. `let b := a;` moves nothing.
- **Only a write through a list or block spoils something.** After `let mut q := p; q.n := 1;` one can go on with `p`: `n` is in a register, and each of the two has its own.
- **Nobody writes down what a function does with an argument.** It is found from the code: it reads it, gives a part of it back, takes it, or changes it. For a generic function it depends on the type. `xs.get(i)` copies a number, and it gives a part of `xs` if the items are lists themselves.

[owned.hthr](../../crates/k1-cli/tests/owned.hthr) has 28 small functions, and marks each line that is refused.

## What it refuses

### The length of something that is gone

Both cases in the benchmarks are this one:

```heather
let mut out := Buffer::mk(to, …);
while o.toNat() + 3 < to.len() { out[o] := …; … }
```

`to` is gone, but its length is a number that the compiler has anyway. **I'd allow it.**

### An item is only looked at

```heather
while i < n && self.get(i).comes_before(p) { i := i + 1; }
```

`get` returns a part of `self`. After my rule in [§6](ownership-k1-design.md#a-plain-parameter-whichever-fits) it *takes* `self`, and who only wants to look writes `&`. **That was wrong, or at least too expensive:** `HashMap`, `Table`, `Probing`, the memory that asks Linux and the patterns have it, 55 functions in all.

If the result may be a *view* into the argument, all 55 pass as they are. The view ends when somebody changes what it looks into, and that is refused with both places. My reason against it was that `→ List<u8>` then sometimes means a list and sometimes a view. The check can see which one it is, and so can a message.

### An item is moved out

```heather
fn take(self: &mut Slots<A, n>, i: ℕ, h: self.Written(i)) → A {
    let x := self.get(i, h);
    self := Slots { slots: self.slots.replace(i, None), … };
    x
}
```

This is right, and refused: that place `i` is empty now is in the *value* of `i`, and the check doesn't compute. `pop`, a larger block for a `RoomVec`, and the two moves in a hash table are the same: about 10 of the 27 places in `std::memory`. **They need one operation that takes an item out and leaves the place empty** (Rust's `take` and `replace`). I haven't written them with it yet. With numbers as items nothing is refused: `last_first` keeps its numbers in a `RoomVec`.

### Memory that is handed on by value

```heather
let moved := M.out(self.mover, self.pages.words, at >> 9, b, i);
self.pages.become(moved.snd, …);
```

`M.out` changes the words, and is called without `&mut`. So `self` has lost its words until `become` puts them back, and `become` is lent all of `self.pages`. That is 10 places, in the older parts of the memory. With `&mut` at the call it should pass.

### One tree in two places

The derivative of a pattern uses `b` twice: `Alt(Seq(a.deriv(c), b), b.deriv(c))`. About half of the 26 places in `std::text::regex` are of this kind, and most others of the next one. None of these functions has native code. If one should get it, the source has to say `copy`, or share the tree, which needs a count of its owners.

### A function that gives back what it found around it

`class_named(d).map(λ spans => Read { got: spans, rest: rest })` is refused, since a function may be called twice, and then `rest` has two owners. `Option::map` calls it once at most. Rust has a type of its own for that (`FnOnce`). It could be found from the code of `map`, as everything else is, and would need no word. The trial doesn't do that.

### What is only there for a proof

Some functions say one round of a loop again, so that a theorem can speak of it (`give_round`, `any_next`). They use the state twice, 5 places. They are never run, and nothing should be asked of them.

## What I'd do

1. **Ask for the copy, but only in code that is compiled.** A proof may use a value as often as it likes. `heather build` knows which functions it compiles, so nobody has to mark anything.
2. **Refuse what needs a second block or gets a second owner.** In the benchmarks, the examples and the three programs that hits nothing, apart from the tests for it. The gain is that a slow copy is always written down. Today it can appear because of a change in some other line.
3. **Results may be views,** found by the check and not written, and `len` of a value that is gone is allowed.
4. **First the operation that takes an item out,** since the library's containers of owned items need it. Then this can be switched on.

The decision that only Minus can make is 1 and 2 together: *is this an error, or only a note in the output of `heather build`?* The questions are [480 to 482](../questions.md).

## What the trial can't do

- **It isn't proved,** and it is no part of the compiler. It works on the source and on what the editor knows about it. The check that decides something would stand on the [proved one](ownership-k1-design.md#7-what-is-proved).
- **What a function that was handed in does with its arguments isn't known.** It says that they are read. The same for the operations of a class that have no `&mut`.
- **It doesn't compute.** That two places `a[i]` and `a[j]` are apart is a proposition, and it asks for no proof: they count as the same.
- **Whether it misses something:** in [`own_blocks.hthr`](../../lib/native/examples/own_blocks.hthr) theorems say how many blocks the compiled code takes. The check refuses the 5 functions that use an old value, and none of the other 39. That is the only yardstick that I have, and it found one gap.
- **It says so when it can't see something.** At the end it lists types that it doesn't know. In the first version it had looked at nothing in functions with `decreases`, because the editor isn't told their types either. That is repaired for both.
- *What was asked of the outside world* stands in the value of an `Output`, for the proofs. On the machine there is no such list, so writing a text only reads it.

**To take it back:** delete `owned.rs`, its test, one line in `lib.rs` and its page in `help.rs`.
