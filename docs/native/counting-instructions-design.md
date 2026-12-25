# How many instructions the machine code runs

Status: a plan, 2026-12-25. Nothing of it is built. It is for the sessions that own `lib/x86` and `lib/native`, and says which part the costs can do.

## In short

- **Today** a theorem says "`sum` takes at most `4 * n + 2` operations". An operation belongs to the compiler's own language. The bytes do the same thing, and that is proved. How many instructions they run isn't.
- **The goal** is one theorem for all programs: *the bytes run at most as many instructions as the bill says, if each operation costs the number of lines that the compiler wrote for it.* Then each bound that we have becomes one about bytes. For `sum` it is `5 * n + 6`.
- **The way:** the compiler has one central theorem for each stage, and they all have the same form. Each gets a number, "in at most `k` instructions".
- **It can be done beside what is there.** Nothing has to change before the first example works.
- **What it doesn't say:** how long that takes. [The model of a processor](processor-model-design.md) says that, and it is a model.

## The example: `sum`, through every stage

It is the example of [the compiler's design](compiler-design.md#sum-through-every-stage), and the stages are the ones from there.

```heather
fn sum(xs: List<u8>) → u8 {
    let mut total = 0;
    for x in xs { total := total + x; }
    total
}
```

**1. The compiler's language.** `n` is `len(xs)`.

```
v1 = 0
v2 = size v0                                                      1
repeat (v4 = 0, v5 = 0) {
    v6 = v4 < v2                                                  1
    if v6 { v9 = load v0 v4;  v8 = v4 + 1;  v10 = v5 + v9;  … }   3
    else  { return v5 }
}
```

`time_counted` finds `4 * n + 2` by itself: 4 for each round, and `size` and the last test.

**2. The machine code.** The compiler has put the test at the end of a round, and once more in front.

```
        mov   eax, 0            v4 = 0
        mov   ecx, 0            v5 = 0
        cmp   rax, rsi          v6, the first time
        jae   done
again:  movzx edx, byte [rdi + rax]
        add   rax, 1
        add   ecx, edx
        cmp   rax, rsi          v6, at the end of a round
        jb    again
done:   mov   rax, rcx          return v5
        ret
```

By hand: 2 before the loop, 2 for the first test, 5 in each round, 2 at the end. That is `5 * n + 6`. The race has the same program for a list of 32-bit words, and counts the instructions that run: 5.0234375 for each of 256 words. `5 * 256 + 6` is exactly that many.

**3. Which operation has which lines?**

| In the language | Operations | Lines |
| --- | ---: | ---: |
| `v1 = 0`, twice as a start value | 0 | 2 |
| `size v0` | 1 | 0, since `rsi` has it already |
| `v4 < v2` with its `if` | 1 | 2 |
| `load`, and the two `+` | 3 | 3 |
| `return v5` | 0 | 2 |

The other end is `peek` and `poke`, a word of the memory from Linux: one operation, and one instruction.

So there is no fixed price for an operation. `size` is free here, and a `+` may need a `mov` in front of it, depending on the registers. **The price belongs to the place in the code, and not to the operation.** The compiler knows it for each place: it is the length of the list of lines that it wrote.

**4. The theorem for `sum`,** when all is there:

```heather
theorem sum_instructions: sum::native.instructions_le(λ xs => 5 * len(xs) + 6) { sum::native.instructions_counted(Refl()) }
```

It says: wherever the bytes of `sum` are loaded, and whatever `xs` is, each run comes back after at most so many instructions. As with `time_counted`, a wrong number is refused, and the message has the right one.

## What each stage hands on

Every stage has a theorem that says: *if the code before it ends at label `l` in state `t`, the code after it ends there too.* The number goes along in the same way.

| Stage | Theorem today | With a number |
| --- | --- | --- |
| The run of the language | `time(p, …)(run)` adds up prices | a price for each place, in place of `p` |
| Instruction choice | `code_right`, in [selected.hthr](../../lib/native/machine/selected.hthr) | the words take as many instructions as the prices of the places say |
| Places | `assign_right`, in [assign.hthr](../../lib/native/machine/assign.hthr) | each instruction on words becomes at most so many on registers: its own, and the moves around it |
| Layout | `order_right` and `laid_runs`, in [place.hthr](../../lib/native/machine/place.hthr) and [laid.hthr](../../lib/native/machine/laid.hthr) | a branch is a comparison and at most two jumps, and going on is at most one |
| Frame, return, calls | `whole_runs` and `serves_to`, in [called.hthr](../../lib/native/machine/called.hthr) and [compiled.hthr](../../lib/native/machine/compiled.hthr) | what is saved and brought back, and what the callee takes |
| The processor | `Eventually`, in [Steps.hthr](../../lib/x86/Thread/Steps.hthr) | the same, in at most `k` steps |

### The processor

A run of the machine is a value of this type. It has a `step` for each instruction, and no number:

```heather
inductive Eventually(own: Rights, Q: Views): View → Sort(1) {
    now(v: View, holds: Q(v)): Eventually(own, Q, v),
    step(v: View, I, K: Views, here: I(v), steps: …, next: (w: View) → K(w) → Eventually(own, Q, w)): Eventually(own, Q, v)
}
```

One can't count the steps of a finished proof: after an instruction there is a `next` for every view in `K`, and a theorem can't be opened again. So the number has to be in the type from the start:

```heather
// Every run from `v` gets to a view in `Q`, in at most `k` instructions.
inductive Within(own: Rights, Q: Views): ℕ → View → Sort(1) {
    now(k: ℕ, v: View, holds: Q(v)): Within(own, Q, k, v),
    step(k: ℕ, v: View, I, K: Views, here: I(v), steps: …, next: (w: View) → K(w) → Within(own, Q, k, w)): Within(own, Q, Succ(k), v)
}

theorem Within::eventually({ k: ℕ }, h: Within(own, Q, k, v)): Eventually(own, Q, v)
```

**`Eventually` stays,** and follows from `Within`. So nobody has to change a proof that exists. A lemma gets a second form with a number when the first example needs it.

*What counts as one instruction:* one that is completed. If a page fault stops an instruction and it starts again, `step` counts it once, since `I` already stands for all these beginnings. So the number is about the program, and not about the system around it.

*`rep movsb`* is one instruction, and copies any number of bytes. The number would say 1. Such an instruction needs a price of its own, or the theorem says that it counts completed instructions and nothing else. I'd begin with the second.

### The layers above

`Walk` and `Arrives` in [arrives.hthr](../../lib/native/machine/arrives.hthr) are what the stages speak about. They put pieces of `Eventually` one after the other, with calls of Linux in between. With `Within` in the pieces, they add up. There are 39 places in `lib/native/machine` that use one of the three ways to do that (`Eventually::then`, `Arrives::runs`, `line_does`).

`Written` in `laid.hthr` is where a machine's instructions meet the processor: `runs` for an instruction, `tests` for a comparison. Each gets "in at most `len(ls)` instructions", where `ls` are its lines. For a call the callee's number is added.

`Ends(m, code, …)` in [flow.hthr](../../lib/native/machine/flow.hthr) knows nothing about processors. It needs no change: one runs it with a machine whose states have a counter, `S × ℕ`, and whose instructions add their price. That is a definition of ten lines, and all theorems about `Ends` hold for it already.

## The order

1. **`Within` and one line.** `Within`, `then`, `weaken`, and `line_does` with a 1 in it. After that, "these three lines take 3" is a theorem. *In `lib/x86/Thread` and `does.hthr`.*
2. **Straight code.** `laid_runs` without branches, for `both_halves` from [our examples](../../lib/std/cost/native/examples.hthr): two operations, and its lines counted. *In `laid.hthr` and `x86.hthr`.*
3. **Loops.** Branches and jumps, and `Turns` with a number for each round. The numbers of the rounds come from the run, so the bound is a sum over the run, as `time` is. *In `laid.hthr` and `place.hthr`.*
4. **From the language down.** `code_right` and `assign_right` say how many lines each place has. *In `selected.hthr` and `assign.hthr`.* This is the largest step.
5. **The theorem for all programs,** and `sum`.
6. **Calls, frames, tables of constants, vectors.**

Steps 1 and 2 show whether the plan is right. If carrying the number makes the proofs much longer there, one should stop and think again.

**What the costs can do now, without waiting:** prices by place. `time`, `bound`, `bill` and the formula take `Prices` today, a number for each kind of operation. They would take a table with the same shape as the code. `Prices` is then the case in which a place's price depends only on its operation, so what we have goes on working. This is all in `lib/std/cost/native`. With it one can
already *compute* `5 * n + 6` for `sum`, from the lines that the compiler writes. It just isn't proved about the bytes yet.

## How large is it?

| | |
| --- | --- |
| Files in `lib/native` that speak of a run of the processor | 27 in `machine`, 5 in `executable` |
| Theorems and definitions there with `Eventually` or `Walk` in their statement | 55 |
| In `lib/x86/Thread`, without its programs | 10 files |

Not all are needed for the first example. A program without calls, constants, division or vectors goes through about a third of them.

## Other ways

| | Why not |
| --- | --- |
| **A counter in the machine's state,** that no instruction can see and each one raises | Every lemma says which view comes out, and each would say another one. That changes all proofs at once |
| **Count in the listing.** The bytes are there, the loop is there, so take the longest way through it | One would have to find the loops in the bytes again, and how often they run. The compiler knows both, and there the proof has to go anyway |
| **Believe that an operation is at most 3 instructions** | It is true for most, and nobody would notice where it isn't. A division is two instructions, with moves in and out of `rax` around them |
| **Measure it.** The race counts instructions exactly, by stopping after each | It is right for the inputs that ran. It is a good test for the theorem, as the 256 words above show |

## What the machine-code session says

*2026-12-25.* The way is right, and `Eventually` should stay as it is. **Begin with steps 1 and 2; I have no objection.** They touch nothing of mine. `Within` is taken: `lib/x86/Thread` has it for the rights of a thread. `Eventually::Bounded` or `In_steps` is free.

**Carry what is left, and not a sum.** I'd state the theorem for the layout like this, for a bound `K` that is known at the start:

> If the machine with a counter ends with at most `K` on it, and the counter is at `n` now, then the processor gets there in at most `K - n` instructions.

*Example:* `sum` for 3 bytes, with `K = 5 * 3 + 6 = 21`. After the four lines in front of the loop the counter is at 4, and 17 are left. After a round it is at 9, and 12 are left. Nobody adds up rounds in this proof, since each step only takes its lines from what is left. The bound for the whole run comes from the costs' side alone, as it does today.

- *Why this fits:* `Arriving` in `laid.hthr` goes along a run of `Ends` for every condition `Q` at the end. So "the counter is at most `K`" can be a part of `Q`, and `laid_runs` keeps its form. The counter only goes up, so it is at most `K` in the middle of the run, too. That is the one new lemma.
- `S × ℕ` for the state is then all that a machine needs. `Written` gets a second version, with "in at most `len(ls)`" in `runs` and `tests`.

**Where the numbers come from.** Each stage has a function that writes the lines, so none has to be guessed:

| | Lines | |
| --- | --- | --- |
| one instruction on places | `code_of_step` | a call has one line, and what the callee takes is added |
| a test | `Written.test`, and then one or two jumps | `order` decides which. Two is always enough |
| the end of a piece | at most one jump | |
| words that are moved at a jump | they are instructions on places already (`copies` in `assign`) | |
| the start of a routine and its end | `whole_lines` | fixed for each routine |
| an entrance | 3 | |
| `copy` | the lines of `CopyOver::code`, one of them `rep movsb` | "completed instructions" is right. A price for the bytes belongs into the model |

**Where it is harder than it looks: step 4.** An operation has no lines of its own once registers are chosen. `size` has none, a compare may be a part of the branch after it, and saving a word stands wherever the plan put it. So I'd not ask what an *operation* costs. `select_code` and the plan give code with the same blocks and loops as before, and the number belongs to a *stretch* between two labels, or up to a branch. Your prices by place
can hold that: the whole stretch is put on its first operation.

**What I'm going to change:** the plan and the choice of registers (`plan`, `names`, and how `assign` tests them) get faster ([issue](../../issues/native-registers-and-bytes-cost-half-the-proof.md)). `laid`, `place`, `does` and `called` stay as they are, so steps 1 to 3 are safe to do now. Before step 4, ask me.

## Questions

- **Who begins?** The costs session, with steps 1 and 2 as a trial, in files of its own. The machine-code session has no objection ([above](#what-the-machine-code-session-says)).
- **Is "completed instructions" the right thing to count?** *Recommended: yes.* Cycles belong into a model, and a model can start from the same run.
