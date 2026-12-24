---
title: Two routines for the heap, which moves pages with Linux
status: open
labels: [library, memory, runtime]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-12-24
updated: 2026-12-24
---

A block of more than a page needs pages side by side. If the free ones lie apart, Linux gives them other addresses, and no
word is copied. The heap's side is written and proved: `Shelves` in
[shelves.hthr](../lib/std/memory/heap/shelves.hthr), with every place in memory that the program has from the beginning. What
is missing is the machine's side.

## The two routines

| | Number | Registers | What it changes |
| --- | --- | --- | --- |
| `move_page(from, p, to, q)` | 25, `mremap` | rdi: the page now. rsi = rdx = 4096. r10 = 7 (`MAYMOVE`, `FIXED`, `DONTUNMAP`). r8: the page it becomes | 4096 bytes from rdi on, and 4096 from r8 on |
| `fresh_pages(row, p, k)` | 9, `mmap` | rdi: the first page. rsi = 4096 · k. rdx = 3. r10 = 0x4032 (`PRIVATE`, `ANONYMOUS`, `FIXED`, `NORESERVE`). r8 = -1. r9 = 0 | rsi bytes from rdi on |

Each is a routine, and not only a call: if Linux says no, it has something left to do. That is in the next section.

## What the heap relies on

1. **When `move_page` comes back, the program can read and write both pages:** page `p` of `from`, and page `q` of `to`. The
   heap gives `q` to the program as a part of a block, also if nothing moved. If `q` weren't there, the program would crash
   at the first word that it writes.
2. **When `fresh_pages` comes back, the same holds for its `k` pages.** Nobody has them at that moment, and the heap doesn't
   touch them. They only have to be there so that one can say of the whole region: the program may use it.
3. **No other byte has changed.** These are the two laws of the class `PageCalls`.

*It doesn't rely on* a page really moving, on what either page holds afterwards, or on how many calls Linux refuses. That there
always is another place is a theorem (`never_full` in [places.hthr](../lib/std/memory/heap/places.hthr)).

**Point 1 isn't true of `mremap` itself.** An earlier version of this issue said that what a thread may do with its memory never
changes. That is wrong. Linux 6.18 does it in this order (`mm/mremap.c`):

| | If it fails here | Page `p` | Page `q` |
| --- | --- | --- | --- |
| it counts the pieces of address space (`check_mremap_params`) | the usual refusal | as before | as before |
| it unmaps `q` (`mremap_to`) | | | |
| it checks the limit of addresses, and makes what it needs for itself | rare: someone has lowered the limit, or the kernel has no memory | as before | **gone** |

`mmap` with `MAP_FIXED` can leave a hole in the same way (`vms_abort_munmap_vmas` in `mm/vma.c`). So between a refused call and
the next step, nothing may touch `q`. The routine finds out with `mprotect` (10), for reading and writing. That is what the pages can
do already, so it changes nothing if they are there, and says `ENOMEM` if one of them isn't:

```
move_page:    mremap        worked → back
              mprotect q    works  → back. Nothing moved, and nothing is lost
              mmap     q    worked → back
              a message, and the end of the program

fresh_pages:  mmap          worked → back
              mprotect      works  → back. The old pages are still there
              a message, and the end of the program
```

*Why not ask for a fresh page after each refusal?* That was my first idea. Each one would be a piece of its own, and when there are
too many pieces, `mmap` refuses too. Then a program with a large heap would stop for no reason.

*The end of the program* here is of the same kind as a page that Linux promised and can't give (`Backed` in the
[design](../docs/native/memory-design.md#10-linux)): the kernel is out of memory, or somebody has lowered the limit from outside.
A theorem that says of a program that it goes on has to name it.

`State::on_linux` is a heap with these two routines, and `linux_server_right` in
[fixed.hthr](../lib/std/memory/store/fixed.hthr) is the server in 1 MiB, for whatever Linux answers.

## The machine's side

"Files, terminal and clock" makes it:

1. **`Fills` with two pieces.** `move_page` changes the page it comes from as well: zeros stay behind there.
2. **Three lines in `services`,** which are only for these flags. With others the same numbers do very different things.
   `munmap` isn't needed, nor any other flag. After a refused `mremap` or `mmap`, the pages that it names may not be used until
   `mprotect` or `mmap` has worked for them.
3. **Something that the calls are about.** `About` has `process`, `disk`, `clock` and `file(n)`. A `memory` beside them would
   do. A plan has to leave it out (`World::Within`): which calls the heap makes depends on how memory is used, and nobody
   wants that in the meaning of `grep`.
4. **A request without addresses,** as `read` says only how much room there is. `Request::other` has the registers in it, and
   so the addresses of the program's memory. `Reply.bytes` can say what the changed pages hold.

Then `PageCalls` has an instance whose laws hold by definition, and the two routines go to the others that are written by
hand (`lib/native/given.hthr`). Each gets a pointer and a length, and does nothing if the row doesn't have the page.

## Who does what (2026-12-24)

Nobody has begun with the machine's side. "Files, terminal and clock" now makes files for compiled programs
([[executables-without-a-linker]], point 2), since Minus opened `lib/native` for it. **So the memory session can take both
sides,** and needs them first: the heap that asks Linux when it needs more (question 113) uses `fresh_pages` or a call like it.
If it would rather leave `lib/x86/Thread` to "files, terminal and clock", a line here is enough. That would come after files.

What is there for the machine's side, and what I'd do:

- *Memory that comes later is the same problem as a hole.* `BetweenCalls` in [Stretch.hthr](../lib/x86/Thread/Stretch.hthr) has
  rights that change with each call: `gone: Nat → Option<Range>` is what the thread may not touch at that time. Memory that Linux hasn't
  given yet is gone from the start, and comes back with an `mmap` that worked. A hole and the end of the heap are two ranges, so
  `gone` should be a set of addresses, or a list of ranges.
- *Between two calls nothing changes for the proofs.* `BetweenCalls::stretch` gives `Undisturbed` for one stretch, and everything about
  routines is proved from that. `Conversation`, `WholeRun` and `Start` still ask for `Undisturbed` for the whole run.
- *Linux says more than yes or no.* After an error, what the call named is gone until `mprotect` or `mmap` works for it. So a line of
  `services` needs a column for this, and it is allowed only with the flags in the table above.

## Tried in C

[shelves.c](../examples/compiler-sketch/shelves.c) does the same on Linux 6.18, with a heap of 256 pages:

- 260,292 moves, none refused, and every word was where it should be. A move took 2 to 3 µs.
- The program has 25 pieces of address space at the beginning. While pages are away it had up to 586, and after they are back
  up to 488. Linux allows 65,530 (`vm.max_map_count`). Without `fresh_pages` there were 2,584, and more with each new place.
- With pages moved until Linux says no, 1000 of 1000 refused moves left both pages as they were, and `mprotect` said so.
- With a limit of addresses that is lowered while the program runs, a refused move left nothing at `q`. `mprotect` said that too, and
  `p` had its words.

So up to a heap of some 20,000 pages, 80 MiB, the number of pieces is no matter. Beyond that Linux may refuse some moves, and
then the program takes more memory than its room says. A larger `vm.max_map_count` helps.

- The places are addresses for 2 · 256 · 8 pages, 16 MiB for a heap of 1 MiB. Linux gives a program so many without a word if
  `vm.overcommit_memory` is 0 or 1. With 2 it counts them as memory.
- `MREMAP_DONTUNMAP` is there since Linux 5.7.

## Done when

`PageCalls` has an instance for Linux, its two routines are in a program, and `linux_server_right` is about that
program. That is a part of step 7 in [the memory design](../docs/native/memory-design.md#15-the-order-of-work).
