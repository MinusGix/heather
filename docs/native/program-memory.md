# Where a program's memory comes from

Status, 2026-12-24: everything on this page is there and proved, and the first two memories run as machine code ([what runs today](#what-runs-today)). What `heather build` can't do yet is to take the step from `Vec` to memory by itself.

```heather
// Prints each prime below `limit`, found by dividing by those before it.
fn print_primes(out: &mut Output, limit: u64) {
    let mut primes: Vec<u64> := Vec::new;
    for n in limit {
        if 2 <= n && !divided(primes, n) {
            primes.push(n);
            out.number(n);
        }
    }
}
```

**No number says how much memory it may have.** There is none here, none in `heather.toml`, and no option for one. But each `push` needs a place for its item. Who finds that place is the program's *memory*, and there are three:

| At this `push` | **It asks Linux.** You get this if you say nothing | A fixed room, here of 16 pages | An arena |
| --- | --- | --- | --- |
| `2`, the first | asks Linux for 17 pages, and takes room for 4 items from them, at `0x10_0000_2000` | takes room for 4 items from its 16 pages, at `0x1000_1000` | takes its first 4 words |
| `3`, `5`, `7` | writes | writes | writes |
| `11`: the 4 are full | takes room for 8 at `0x10_0000_3000`, copies the four, and gives the old place back. Linux hears nothing of it | the same, at `0x1000_2000` | takes the 8 words behind, and copies. The first 4 aren't used again |
| when there is no room left | asks Linux for as much again as it has. If Linux says no, for half of that, and so on, down to what this `push` needs. **Only if Linux refuses that, too, it has run out** | it has run out | it has run out |

(A page is 4096 bytes, and Linux gives memory in whole pages.)

If it has run out, the program writes `out of memory` to its errors and ends with status 71. What it has printed until then is right: it is the beginning of what it would have printed.

**It is one program.** `Memory` is a class, and `print_primes_on<M: Memory>` is written once for all three. They are [`growing`](../../lib/std/memory/memory/growing.hthr), [`fixed`](../../lib/std/memory/memory/fixed.hthr) and [`arena`](../../lib/std/memory/memory/arena.hthr).

## When would you choose one yourself?

- **Hardly ever.** The first one is for nearly everything.
- **A fixed room** is for a program that must know its limit, such as a controller, or a server that may take 1 MiB and no more. For such a program one can also prove that it never runs out: 16 pages are enough for the primes below 500.
- **An arena** is for a piece of work with an end, such as one request of a server. Taking is one addition, and at the end all of it is free at once.

## A program that reads a file of any size

- **It looks at the file piece by piece,** for example to count its lines. Then it needs one page for reading, however large the file is. This runs today: 3 GB went through 4096 bytes, and the count was right.
- **It keeps what it reads,** for example to sort the lines. Then it needs about as much as the file has, and nobody has to say so. The memory grows with the list, as above, and it stops only if Linux refuses. This runs today too, with an input and the memory in its hands: [backwards.hthr](../../lib/native/examples/backwards.hthr) reads numbers and prints them with the last one first. Two million of them took 12 requests to Linux, and nothing in the source says how many there may be. Its theorem, `main_says`: all numbers are printed backwards. Or the input broke off, and a line says so. Or it stops with `out of memory`, and Linux had refused. It can have arguments beside that, and [a test](../../crates/k1-cli/tests/objects.rs) has a program with all of it.

**Are there really no limits?** Two that you never see. There are addresses for 32 TiB, and that can be made more. And the memory can come in 255 pieces, each as large as all before it, so a program only gets there if Linux keeps refusing the large ones. I want to get rid of that one.

*And if the machine has less than Linux promises?* That is as for a program in C. By default Linux says yes to nearly everything, and kills a program when there is really nothing left. No program can answer that. With `vm.overcommit_memory = 2` Linux says no in time, and then the program ends as above.

## What runs today

| | In the source, with proof | Compiled |
| --- | --- | --- |
| It asks Linux | yes | yes, with `heather build`. The file has 9,226 bytes and no memory of its own |
| A fixed room | yes | yes. Less than 7,000 bytes, and 64 KiB of memory |
| An arena | yes | nobody has tried |

This is all that the first one asks for, to print the 95 primes below 500:

```
mmap(0x1000000000, 4096, …)  = 0x1000000000      the list of the pieces
mmap(0x1000001000, 65536, …) = 0x1000001000      the first piece
```

And this is what it does if Linux refuses (`strace` can make it do that):

| Linux refuses | The program |
| --- | --- |
| everything | writes `out of memory`, status 71 |
| only the 64 KiB | asks for 32 KiB, gets them, and prints all primes |
| all but the first request | asks for 64, 32, 16 and 8 KiB, then `out of memory`, status 71 |

With a limit of 200,000 there are 6 requests, each for as much as all before. If Linux refuses from the fourth on, 4,096 primes are printed, up to 38,873, and then it stops.

**What is still by hand.** The program has the memory in its hands ([on_linux.hthr](../../lib/native/examples/primes/on_linux.hthr)):

```heather
fn main(memory: &mut Growing, out: &mut Output, errors: &mut Errors) → u8 {
    if print_primes_on(&mut memory, &mut out, 500) { 0 } else { errors.out_of_memory() }
}
```

And `print_primes_on` is written from `print_primes`, [30 lines](../../lib/std/memory/examples/primes/on_memory.hthr).

**Without a memory in its hands it runs too, but not from the source yet.** The compiler's language has [blocks of one's own](push-to-memory.md), and there `print_primes` and `push` know of no address and no memory. A step of the compiler puts one in. With the memory that asks Linux that gives a [program](../../lib/native/owning/examples/primes_on_linux.hthr) of 8,363 bytes, which prints the same 95 primes and makes the same two requests. And [the step is proved](push-to-memory.md#the-proof-in-pieces): the program with a memory does what the one with blocks does, or it runs out, and then what it has printed is a beginning. What is left until `heather build` does all of it stands in [a list](push-to-memory.md#it-runs-and-what-is-missing-for-a-vec-in-the-source), with a name at each piece. In short:

| | Piece | Whose |
| --- | --- | --- |
| 1 | The reader makes that code from `Vec`: a form for a block whose places aren't written yet | [ownership](push-to-memory.md#2-what-the-reader-needs), and the reader |
| 2 | `heather build` calls the step, puts this memory in, and says `out of memory` if it ran out. Then `main` doesn't ask for a memory any more. For one function and a fixed room this path is there, [written by hand](../../lib/native/owning/examples/squares_in_memory.hthr), and [`native_on_memory`](../../lib/native/owning/on_memory.hthr) is the theorem that it needs, for any memory. [`growing_in_code`](../../lib/native/owning/growing_code.hthr) says that this one is such a memory | this page's, next |

Nothing more is needed from the machine code.

## How often does it ask?

That can be said in a theorem. `Watched` is a memory that writes down what it is asked for, and does everything else as the memory in it. The program is written for any `M: Memory`, so it runs on this one too, and nothing is added to it:

```heather
let h := Watched::of(memory);
let ran := print_primes_on(h, out, 500);
ran.snd.fst.log        // [gave(64), took(128), gave(32), took(64), gave(16), took(32), gave(8), took(16), gave(4), took(8), took(4)]
```

The last one comes first. So the list had a block of 4 words, then one of 8, and so on up to 128, and each time the old one went back.

| Proved | |
| --- | --- |
| **The primes below 500 ask six times,** and for just these blocks. In any memory that has enough for them | [`asks_six_times`](../../lib/std/memory/examples/primes/asks.hthr) |
| In a room of 16 pages there is always enough, so there it holds without a condition | `room_is_asked_six_times` |
| For any limit: 4, 8, 16 and so on, up to the first that has room for all primes, and nothing else | `primes_ask_for` |
| **`squares(n)` asks once,** in any memory and for any `n`. Its length is known from the start | [`squares_ask_once`](../../lib/std/memory/examples/squares.hthr) |

*Six questions to the memory are two to Linux.* The first one brings 16 pages, and the other five blocks fit in there too. That is what `strace` shows above, and no theorem.

These theorems speak of the program with the memory in its hands, `print_primes_on`. *And in a program that knows of no memory?* `print_primes` has only a `Vec`, and that shows its items and not its room. With a list whose room one can see, a theorem says it there too. [`RoomVec`](../../lib/std/memory/vec/room.hthr) is one, and the vector that the compiler takes in place of `Vec`:

```heather
theorem squares_ask_once(n: u64): (squares_in_room(n, n)).room = n.toNat() { … }
```

It ends with the room that it began with, and growing always makes the room larger, so the list never grew. For a program with several lists, or one that gives them away, `Watched` counts all of them.

## What is proved

About the one that asks Linux, for any `limit`, and whatever Linux answers:

> All primes below `limit` are printed. Or the beginning of them is, there was no room for `n` more words, and Linux refused what would have been enough for them.

That is [`all_or_refused`](../../lib/std/memory/examples/primes/from_linux.hthr). For the `main` above, with its status and its message, it is [`main_says`](../../lib/native/examples/primes/on_linux.hthr), and that is the sentence for every program with a heap: `AllOrOutOfMemory(main, ran, why)` ([tell.hthr](../../lib/std/world/tell.hthr)). The program does what `main` says, or it stops after a beginning of it with `out of memory` and the status 71, and there was a reason. `heather build` proves that the file does what this `main` says, whatever Linux answers. For the fixed room it is [`always_enough`](../../lib/std/memory/examples/primes/in_room.hthr): all primes below 500 are printed, whatever was in the room before. Both come from one proof, [`print_primes_right`](../../lib/std/memory/examples/primes/right.hthr), which holds for any memory that keeps the promises in [`Remembers`](../../lib/std/memory/memory.hthr).

The other reasons to say no, 32 TiB and 255 pieces, stand in the theorem as well.

## Beside the arguments

A `main` can also ask for the arguments of the command line: `fn main(args: List<Text>, out: &mut Output)` ([how](compiler-design.md)). Memory of a fixed size and the arguments are there when the program starts, so both stand in `Room`: `Room { width, count, args }` has `count` words of memory, and `args` says whether the program wants its arguments.

**The memory comes first in the call, and the arguments after it.**

| Register | With memory | Without |
| --- | --- | --- |
| `rdi`, `rsi` | the memory, and how many words it has | the address of the stack, and the stack as a list of bytes |
| `rdx` | the address of the stack | how many bytes that list has |
| `rcx`, `r8` | the stack as a list of bytes, and how many it has | |

The address is there as a number of its own, since the arguments are found by the addresses that Linux has written on the stack.

**Nothing overlaps,** and the proof about the start says so for each pair:

| | Why it is apart from the others |
| --- | --- |
| The constants of the program | nobody may write there |
| Memory of a fixed size | it is a part of the file, and Linux puts no stack where a part of the file is |
| The arguments | they are above the stack pointer, and calls use what is below it |
| Memory from Linux, which comes later | it is asked for between 64 GiB and 32 TiB more. The file ends before that, and the stack is above 2⁴⁶ |

**The heap that asks Linux doesn't change the start.** It is something that `main` is lent, as `out` is, and takes no register. So `args` and a growing heap have nothing to settle between them but the last line of the table.
