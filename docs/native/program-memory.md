# Where a program's memory comes from

Status, 2026-12-25: everything on this page is there and proved, and the first two memories run as machine code ([what runs today](#what-runs-today)). **A program with a `Vec` gets its memory by itself now,** and its source says nothing about that. (One thing is open: `main` says `out: &mut Output` and not yet `W: Write`, [below](#a-program-that-says-nothing-about-memory).)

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

### A program that says nothing about memory

[`last_first.hthr`](../../lib/native/examples/last_first.hthr) reads numbers, one on each line, and prints them again with the last one first. It has to keep all of them. This is the whole program:

```heather
fn keep(all: &mut RoomVec<u64>, now: &mut u64, piece: List<u8>) {
    for b in piece {
        if b = 10 {
            all.push(now);
            now := 0;
        } else {
            now := with_digit(now, b);
        }
    }
}

fn say(all: RoomVec<u64>, out: &mut Output) → Result<Unit, Error> {
    for i in all.len {
        write_number(&mut out, all[all.len - 1 - i])?;
        out.write(b"\n")?;
    }
    Ok(())
}

fn main(input: &mut Input<File<StandardInput>>, out: &mut Output) → Result<Unit, Error> {
    let mut all := RoomVec::new<u64>();
    let mut now: u64 := 0;
    for piece in &mut input {
        keep(&mut all, &mut now, piece?);
    }
    say(all, &mut out)
}
```

`heather build` does the rest. The file has 11,330 bytes.

| | |
| --- | --- |
| two million numbers | the same as `tac` prints |
| 20,000 numbers | five requests to Linux |
| at most 9 MB for it, and two million numbers | `out of memory`, status 71. It has printed nothing, since it was still reading |
| an input that breaks off | `./last_first: is a directory`, status 1 |

**What is proved about the file** is one sentence (`made` in what `--proof` writes):

> Whatever Linux answers, there is a result that keeps this promise, and the program asks Linux for what the result says: *it is what `main` returns. Or Linux refused to give more memory, and then everything that the program wrote is a beginning of what `main` says, and after that come `out of memory` and the status 71.*

For a program with a `RoomVec`, which counts in words, there is no third case: it can't run out for another reason ([`only_refused`](../../lib/native/owning/start_on_linux.hthr)). **With a `Vec` the promise names one more:** `main` asks for more places at once than a word can count, 2^64 of them. In the source a vector can be as long as it likes, so a theorem has to say what happens then. No computer gets there. What the program wrote before is a beginning of what `main` says in this case too ([`arrives_on_linux`](../../lib/native/owning/arrives_on_linux.hthr)). For a program with only an output, the promise is `AllOrOutOfMemory(…)` in the words of the source.

*Why "there is a result", and not "it returns this"?* Whether the memory is enough could depend on more than the words that the program was started with, such as the place where they lie. Nobody has proved that it doesn't, and nobody needs it: [`promised.hthr`](../../lib/native/promised.hthr) says what a program does that keeps a promise. So a program with a vector can take arguments, an input or a disk like any other.

**What happens on the way:**

1. The reader makes code of each function. A vector is a block of places there, and nobody says where it lies.
2. The build asks which routines have blocks, and puts the memory into these ([`new_part_of`](../../lib/native/owning/program_on_linux.hthr)). The others stay as they are.
3. It adds the 32 routines of the memory, and a start that lends it to `main` and has the last words.

**How long the build takes,** with four cores and a library that is checked already:

| | |
| --- | --- |
| the first time | 35 s |
| after a change in `keep` | 26 s |
| nothing changed | 18 s |
| another program with a vector | 22 s |

Most of that is the proof. It says something about each of the 45 routines *in this program*, so all of them are proved again after each change ([issue](../../issues/proofs-about-routines-name-the-whole-program.md)). What the compiler says about a routine is remembered, also for other programs.

**What is refused, and what doesn't work yet:**

| | |
| --- | --- |
| The old vector is used after a `push`: `let old := all; all.push(1); old[0]` | works. The code reads `old[0]` before the `push`. If both are changed, it makes two vectors, each with its own items |
| The same, and the vector came from whoever called the function | refused, with the place in the source: nothing says there how to make a second one |
| The items are `u8`, `u16` or `u32` | works. They lie packed, so a `RoomVec<u8>` with a million items has about a million bytes. The program gets the memory's routines for the widths that it uses, four for each |
| The items are vectors | not yet |
| One function does much with vectors, such as two of them and two loops that print | can be over the 100 million steps that one proof may take. The message says to split it into shorter functions |
| It prints much | it works, and it is slow: [each digit is a request to Linux](../../issues/write-number-asks-linux-for-each-digit.md). Of the 1.4 s for two million numbers into `/dev/null`, more than half is that |
| `main` computes for long with a number that stands in the source: `squares(1000)` | [can't be compiled](../../issues/constant-in-main-is-computed-by-the-kernel.md), with or without a vector. The kernel computes it too while it checks the proof |
| `Vec` | works. The build compiles the program with a [`RawVec`](../../lib/std/memory/vec/raw.hthr) in its place, and proves that it does the same ([how](push-to-memory.md#vec-in-the-source)) |
| `Vec`, and `main` takes any output: `fn main<W: Write>(…, out: &mut W)` | not yet. Such an output has a page in front, and the reader can't follow what was printed through that. With `out: &mut Output` it works |
| The program looks into a vector as a list: `v.items` | refused, and it says why. `items` is for proofs |

**A program can still have the memory in its hands,** to choose another one, or to go on when there is none left ([on_linux.hthr](../../lib/native/examples/primes/on_linux.hthr)):

```heather
fn main(memory: &mut Growing, out: &mut Output, errors: &mut Errors) → u8 {
    if print_primes_on(&mut memory, &mut out, 500) { 0 } else { errors.out_of_memory() }
}
```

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
theorem squares_ask_once(n: u64): (squares_in_room(n, n)).room() = n { … }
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
