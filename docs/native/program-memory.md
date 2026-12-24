# Where a program's memory comes from

Status, 2026-12-24: in the source everything on this page is there and proved. Compiled, the fixed room runs, and the memory that asks Linux doesn't yet ([what runs today](#what-runs-today)).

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
- **It keeps what it reads,** for example to sort the lines. Then it needs about as much as the file has, and nobody has to say so. The memory grows with the list, as above, and it stops only if Linux refuses.

**Are there really no limits?** Two that you never see. There are addresses for 32 TiB, and that can be made more. And the memory can come in 255 pieces, each as large as all before it, so a program only gets there if Linux keeps refusing the large ones. I want to get rid of that one.

*And if the machine has less than Linux promises?* That is as for a program in C. By default Linux says yes to nearly everything, and kills a program when there is really nothing left. No program can answer that. With `vm.overcommit_memory = 2` Linux says no in time, and then the program ends as above.

## What runs today

| | In the source, with proof | Compiled |
| --- | --- | --- |
| It asks Linux | yes | **not yet.** The compiler's proofs know of memory that comes while a program runs. Two things are missing: the call to Linux itself, and code that works on a part of this memory |
| A fixed room | yes | yes. 6,630 bytes, and it prints the 95 primes |
| An arena | yes | nobody has tried |

And in all three cases `heather build` can't make `print_primes_on` from `print_primes` yet. It is [30 lines by hand](../../lib/std/memory/examples/primes/on_memory.hthr). [From `Vec` to memory](push-to-memory.md) is about that step.

## What is proved

About the one that asks Linux, for any `limit`, and whatever Linux answers:

> All primes below `limit` are printed. Or the beginning of them is, there was no room for `n` more words, and Linux refused what would have been enough for them.

That is [`all_or_refused`](../../lib/std/memory/examples/primes/from_linux.hthr). For the fixed room it is [`always_enough`](../../lib/std/memory/examples/primes/in_room.hthr): all primes below 500 are printed, whatever was in the room before. Both come from one proof, [`print_primes_right`](../../lib/std/memory/examples/primes/right.hthr), which holds for any memory that keeps the promises in [`Remembers`](../../lib/std/memory/memory.hthr).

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
