# Following libuv through unlock

The question here is whether a proof about the C queue can describe
the memory left by the **compiled** callback. A client can now start
with the registered callback and obtain a detached list at the first
loop test. It can then reason about both C versions using that list,
including any changes permitted during the unlock service.

[Run it](../../examples/c/queue/README.md#check-the-instructions-between-lock-and-unlock)
· [Queue semantics](c-libuv-queue.md)
· [Continue from unlock to return](c-libuv-return.md)
· [Linked functions](c-libuv-linked.md)

## What a client gets

| Step | What Heather checks | What the client supplies |
| --- | --- | --- |
| Registration and notification | [The two paths](../../examples/c/owner/handoff.hthr) name the installed callback and recover its enclosing loop. | A live registered handle, the notification handoff, loaded code and CPU support. |
| Lock | [A call and a wrapper](../../examples/c/owner/provider.hthr) use the address of the loop's work mutex. A [returning service](../../examples/c/owner/finished.hthr) reports a C outcome and an actual machine state. | The OS service contract, including success for the path that proceeds. Linux error paths have their own outcomes. |
| Queue move | [The transfer](../../examples/c/detach/transfer.hthr) executes the selected instructions. [The bridge](../../examples/c/detach/bridge.hthr) relates the pointer writes to the imported C operation. | A queue under the lock, valid memory, access permissions and separation from live stack slots. |
| Unlock | [The call and return](../../examples/c/detach/publish.hthr) use that post-move heap. The returned image represents the state actually reported, with the sentinel still in its stack slot. | A returning release provider which preserves the detached batch. The visible shared queue can change. |
| First test | [The machine result](../../examples/c/detach/client.hthr) holds in each execution. The instruction pointer, stack pointer, direction flag, list cursor, representation and pending jobs are related at this point. | Separate frames, addresses and rights for each executable. The two providers need not select identical states. |
| Remaining C loop | [The agreement rule](../../examples/c/detach/end.hthr) gives, from each observed state, both C executions with the same ordered list of events, ending with an empty detached queue. | The job count fits `int`, callbacks return under their [contract](../../examples/c/queue/execute.hthr), and the identified loop remains live. |

The last row is a **source** conclusion. The machine postcondition of
`Pair::agreement` stops immediately before the first queue test.
The conclusion does not depend on replaying a nondeterministic unlock
to get a more convenient state. [`Outcome::source`](../../examples/c/detach/source.hthr)
also accepts a particular loop execution, which lets a subsequent proof
supply the calls it observed.
The [machine loop proof](../../examples/c/dequeue/README.md)
does this by recording each visit to a completion function together
with the heap it actually receives on return.

## Checking the real link

[The importer](../../examples/c/queue_detach.py) matches owner, queue,
callback, mutex and wrapper inputs for every pair. It chooses the
host's wrapper from each callback's actual executable. The address of
a perfectly valid standalone wrapper can be wrong in this executable.

[Short instruction proposals](../../examples/c/queue_assembly.py) let
the symbolic executor work with small terms. The generated proof
compares them with the instruction decoder on the bytes and with the
code sequence in the caller. A disassembly hint alone cannot establish
this equality. The recording of build inputs, selection of the original
C text, external link facts, OS behavior, synchronization and the
notification contract remain outside the instruction proof.

## Rechecking both bindings and the composition

Each row checks one **pair** of links at `1b8ab2d92`. The first compiler builds the
host, the second builds the thread pool. Setup opens the fixed
dependencies once. The first and median times are costs of checking a
module with eight entries in that session. The median is over 15
additional submissions of the same text. Timings depend on load and on
the edit. Export, fresh elaboration and arena replay are separate.

| Platform | Host | Pool | Arena entries | Rejections | Unlock moved by | Setup (s) | First (s) | Median (ms) |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Linux | GCC | GCC | 33,150 | 12 | 0 | 58.28 | 2.25 | 72.1 |
| Linux | GCC | Clang | 33,126 | 12 | 0 | 50.92 | 2.56 | 98.9 |
| Linux | Clang | GCC | 32,950 | 12 | 0 | 48.54 | 2.34 | 71.0 |
| Linux | Clang | Clang | 32,926 | 12 | 0 | 38.53 | 1.64 | 88.0 |
| Windows | GCC | GCC | 32,912 | 12 | 0 | 46.88 | 2.08 | 86.5 |
| Windows | GCC | Clang | 32,908 | 14 | +64 B | 41.11 | 2.01 | 65.3 |
| Windows | Clang | GCC | 32,848 | 14 | +16 B | 39.47 | 2.13 | 59.9 |
| Windows | Clang | Clang | 32,844 | 14 | +16 B | 39.05 | 2.05 | 75.9 |

Each replay had zero axioms and no unfinished entries. The Windows
links use the MinGW environment. Six controls per version change a
field offset, point inside the call, point just after it, shorten the
frame, equate two different call targets or bind the lock as the unlock.
Three pairs allowed an extra test in both directions, reusing a stale
wrapper after relinking. All 102 altered claims failed.

The small reference kernel and the arena kernel both checked the
10,822-entry slice for the queue movement. The larger release proof
exceeded the reference run's 8 GiB limit. The full linked results here
use arena replay. The [edit harness](../../examples/c/owner_provider.py)
checks that an independent export is byte-for-byte identical to the
freshly replayed proof.

## Applying the theorem in an editor

[The second experiment](../../examples/c/queue_agreement.py) fixes
those eight entries too, imports `Pair::agreement` and asks for a
single theorem about both links. Below are the observations for
revision `1b8ab2d92`. The first column of numbers counts entries
already checked before starting the client.

| Platform | Host | Pool | Imported | Open (s) | First (ms) | Median of 15 (ms) |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| Linux | GCC | GCC | 33,298 | 44.20 | 2,383 | 30.5 |
| Linux | GCC | Clang | 33,274 | 47.26 | 2,548 | 36.0 |
| Linux | Clang | GCC | 33,098 | 47.17 | 1,730 | 22.9 |
| Linux | Clang | Clang | 33,074 | 48.89 | 1,675 | 28.1 |
| Windows | GCC | GCC | 33,060 | 45.24 | 1,480 | 29.3 |
| Windows | GCC | Clang | 33,056 | 40.15 | 1,415 | 30.2 |
| Windows | Clang | GCC | 32,996 | 38.81 | 1,407 | 25.3 |
| Windows | Clang | Clang | 32,992 | 38.59 | 1,866 | 21.4 |

All eight exported proofs matched their independently elaborated
and replayed counterparts. These times describe resubmission of an
unchanged client. The [120 source edits](c-libuv-queue.md) exercise
changes in the queue code itself.
