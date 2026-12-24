# A program with memory of its own

Status: **proposed, 2026-12-24.** One program is built this way and proved, from its source to the 4911 bytes that Linux starts. [What is built](#what-is-built) says where. This page is about steps 4 and 7 of the [memory design](memory-design.md#15-the-order-of-work).

> **This is the first step, and not how programs will get their memory.** By default the heap will ask Linux whenever it needs more, as `malloc` does ([question 113](memory-design.md#16-questions-for-minus)). A fixed room was the smallest thing with which a program that pushes could be proved down to its bytes. It stays as a choice, for a program that must know its limit.

## In short

- **You write `fn main(out: &mut Output)` and `v.push(x)`.** Nothing about memory.
- **All the memory that the program will ever have is there from the beginning.** Its size stands in the file. It takes no bytes there, and none of the machine's memory before somebody writes to it.
- **The compiled program is your function with one more argument, the memory.** The theorem says that for *whatever is in it*, the result is that of your `main`.
- **If there is too little,** the program writes `out of memory` to its errors and ends with status 71. Or it can be shown that this never happens, and then the theorem has no such case.
- **At the end nobody gives anything back.** Linux takes all of it.

## One program, from the source to Linux

```heather
// Prints each prime below `limit`, found by dividing by those before it.
fn print_primes(out: &mut Output, limit: u64) {
    let mut primes: Vec<u64> := Vec::new();
    for n in limit {
        if 2 <= n && !divided(primes, n) {
            primes.push(n);
            out.number(n);
        }
    }
}

fn main(out: &mut Output) { print_primes(&mut out, 500); }
```

In a proof `primes` is a list, and `push` puts one more at its end. What happens on the machine?

### 1. Linux starts it

The file has two parts:

| | Address | In the file | In memory |
| --- | --- | --- | --- |
| the code | `0x4000E8` | 4679 bytes | the same. It may be run |
| the memory | `0x10000000` | nothing, only its size | 65,536 bytes, all 0. They may be written |

The first two instructions put the address and the length of the memory into registers. Then `main` is called.

*What if the machine doesn't have so much?* Linux looks at the size before the program begins. If it is more than the machine has, the program doesn't start. (Tried with 24 GiB on a machine with 16: nothing is written, and the shell says "Segmentation fault".) If Linux promises more than it can give, it kills the program later. That is the assumption [`Backed`](memory-design.md#10-linux), and nothing new.

### 2. `main` gets the memory

This is what the compiler will write for `main`. For this program I wrote it by hand.

```heather
fn main_on(mem: List<u64>, long: len(mem) = 8192, out: &mut Output, errors: &mut Errors) → u8 {
    let mut h := Pages::new(mem, …);                   // a heap in it: 16 pages, one of them for its own table
    if print_primes_on(&mut h, &mut out, 500) { 0 } else {
        errors.write(b"out of memory\n");
        71
    }
}
```

`mem` starts as zeros, but nobody relies on that. The theorem is for every list of 8192 words:

```heather
theorem main_on_right(mem: List<u64>, long: len(mem) = 8192, out: Output, errors: Errors):
    main_on(mem, long, out, errors) = (0, (main(out), errors))
```

**This one line joins the two worlds.** On the left is a program that writes to words, and on the right your `main`, in which there is no memory at all. Everything below it was there already: the compiler proves that the bytes do what `main_on` says, whatever is in `mem`.

*Why an argument, and not something lent, as `out` is?* A function that is lent the memory has it in its type, and then `Vec::push` would have it too, and all functions that call it ([decided against](memory-design.md#13-decided-against)). A program that wants to ask, `h.attempt(…)`, is lent its heap: `fn main(out: &mut Output, h: &mut H)`. It is the same memory. Then the rest of the program can see that there is some, and only then.

### 3. `push`

`primes` is three words: where it begins, how long it is, and how much room it has. At first all are 0, and the heap isn't asked. Then:

| Items | Room | Begins at word | |
| --- | --- | --- | --- |
| 1 to 4 | 4 | 512 | the first page after the heap's table |
| 5 to 8 | 8 | 1024 | taken first. Then the items move, and the old block goes back |
| 9 to 16 | 16 | 512 | its page was free again |
| 17 to 32 | 32 | 1024 | |
| 33 to 64 | 64 | 512 | |
| 65 to 95 | 128 | 1024 | 95 primes, and room for 33 more |

`Lies(count, s0, h, v, xs)` says "in the memory `h`, the list `xs` lies at `v`". [`Lies::push`](../../lib/std/memory/vec/right.hthr) is the theorem for one push, in a heap of any size: `x` is behind the items now, or there is no room for it, and then nothing has changed.

### 4. If there is no room

`push` answers `false`. Each routine then leaves with "there was no room", up to `main_on`. That is the [second way to return](ran-out.md), and it only costs a test after each call that can grow something.

With 5000 in place of 500, and still 16 pages, the program prints 512 primes. The next block would be larger than a page. So it writes `out of memory` to its errors and ends with status 71, which is `EX_OSERR` in `sysexits.h`: the system can't give what is needed. Nothing wrong is printed before that.

*Can that be excluded?* Yes, with a number. For the list up to 512 items, the heap has to have one page for each size of a block and one for its table:

```heather
theorem sixteen_pages: Enough(16, 7)       // 16 pages are enough until it has grown 8 times, to 512 items
```

This is why `main_on_right` has no "or it ran out of memory". For a program that reads its input, there is no such number. There the theorem gets the second case: what it has written is a beginning of what `main` writes, then comes the message, and it needed more than there was. *This form isn't built yet.*

### 5. The end

`main_on` returns 0, and the program asks Linux for its end. The list is still there at that moment, and nobody gives it back. While the program runs, each block goes back to the heap after its last use, as in the table above. Who finds the last use? The [ownership check](../language/ownership-k1-design.md). Here I did.

### What is proved in the end

```heather
theorem made: primes_program.Made(primes_main, file)
```

`file` is a list of 4911 bytes, and `primes_main` is `main` with the status 0. In words: by the rules of the file format, the file is this program. And on every machine where Linux starts it, with any arguments, it asks for exactly the writes that `main` makes, and then for its end. It gets to each of them. There are no axioms in it. [What is assumed of Linux](../trust-base.md) got one line longer: a part of a file may be larger in memory than in the file, and the rest is zeros. That is how the file format has always been. Until now our rules for reading a file refused it.

## One that is refused

Somebody wants the same promise for 5000:

```heather
theorem never_out(…): main_on(mem, long, out, errors) = (0, (print_primes(out, 5000), errors))
```

It is false, so it can't be proved. A proof as above stops here:

```text
error: the list may have more items than there is room for
  `Lies::never_stuck` needs `n <= 512`, and all that is known is `n < 5000`
  help: 512 items are as many as fit in a page. Larger blocks are the next step
```

(The message is a proposal. Today it is `omega` that refuses `n <= 512`.) The program itself isn't refused. It compiles, with the theorem that has the second case.

## Beside the arguments

A `main` can also ask for the arguments of the command line: `fn main(args: List<Text>, out: &mut Output)` ([how](compiler-design.md)). Both are memory that is there when the program starts, so both stand in `Room`: `Room { width, count, args }` has `count` words of memory, and `args` says whether the program wants its arguments.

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

*Tried, 2026-12-24:* `claude/object-files` and `claude/ownership-design` (8f4db7266) put together. Only `machine/main.hthr` had conflicts, in six places. With them resolved, all of `lib/std`, `lib/native`, `lib/k1` and `lib/x86` checked, without axioms. What the second of the two to be merged has to do:

- `main_area` has the memory, the stack, and `no_bytes` where it had `nowhere`. `one_of` and `not_both` take that empty area as an argument.
- `Mine`, which says that an area may be written to and that calls don't use it, also says that it is apart from `later_range`. Then the memory and the arguments both have it.
- `RoomFor` says the same of the part of the stack that calls use, as `calls`.
- `args_find` and `main_finds` take `Can_grow`.
- `Room::mk(Width::w64, 8192)` in the primes gets a third argument, `false`.

## How the size is chosen

| | |
| --- | --- |
| There is a proof that so much is enough | the size is in it, as `len(mem) = 8192` here |
| `heather build --memory 1MiB`, or `memory = "1MiB"` in `heather.toml` | that much |
| Nobody says anything | 256 MiB |

Why 256 MiB? What the program doesn't touch costs nothing, so it can be generous. But Linux doesn't start a program that asks for more than the machine has, and small machines have 512 MiB. When the heap can ask Linux for more (the next step), the size is only where it begins.

## Decided against

| | |
| --- | --- |
| **Memory on the stack** | A program can have a buffer there today. It worked at once, but Linux gives 8 MiB, and a program that needs more dies at the first word beyond them. In the file the size is known before the first instruction |
| **`mmap` at the start** | It would give a better message than "Segmentation fault". But the memory is new for the program then, and the model of a thread has fixed rights. In the file, all that it may ever write to is known from the beginning. That is also what [moving pages](memory-design.md#10-linux) wants |
| **A program relies on the zeros** | Then `mem` isn't "whatever is in it". That is what makes the proof simple: a block that comes from the heap a second time isn't zero, and nobody has to think about which time it is |
| **`main` returns "out of memory" in its type** | Each caller would have to say something about it, and most can't |

## What is built

| | |
| --- | --- |
| A list on the heap, in place: `push`, reading, growing, giving back, for a heap of any size | [`vec/at.hthr`](../../lib/std/memory/vec/at.hthr) and [`vec/right.hthr`](../../lib/std/memory/vec/right.hthr), and [`heap/in_place.hthr`](../../lib/std/memory/heap/in_place.hthr) for single words of a block |
| A part of the file that is only zeros. A `main` that gets a row of words of any width | on the branch `claude/zen-clarke-p0l6x3`, which builds on `claude/object-files`. It changes `machine/room`, `machine/main`, `whole` and `executable/format` in `lib/native`, and the small `cat` has its buffer there too |
| The program above, `main_on` by hand, and the theorem that the code does what `main` says | the same branch, in `lib/native/examples/primes`. Only `made` isn't there, since its proof is too long for the limit |

**Three things are missing for programs that you write:**

1. **Somebody has to write `main_on`.** Until the ownership check and the reader do it, `main_on` and `main_on_right` stand in files of their own, and `heather build` has to be told of them, which it can't be yet. For the primes that is 80 lines, and 165 for the proof.
2. **The proof about the whole program is too long.** It takes 218 million steps, and one proof may take 100 million. For the trial I raised the limit. Then it takes 10 s. The compiler works on each routine by itself, so the proof can be [cut into pieces](../../issues/proof-about-a-program-in-pieces.md).
3. **Blocks of more than a page.** `Room` has them, and the list uses `Pages` only. They cost two to three times as many steps, so 2 comes first.

What the program costs: 4911 bytes. A bit more than half is the heap (2565), and `push` takes 550. Each digit is a system call of its own, since the text isn't collected in memory yet.
