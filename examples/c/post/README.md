# When does publishing a libuv job wake a worker?

Run [the owner build](../README.md#replace-the-enclosing-loop-calculation-in-a-callback)
and keep its compiler environment. Then use a fresh output directory.

```sh
python3 examples/c/post_source.py target/uv-owner --out target/uv-post --controls
```

Read `target/uv-post/post.hthr` at `published`. It combines the
[public submission](../submit/README.md) with the [actual `post` definition](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/threadpool.c)
and two inline helpers from the same preprocessed unit. The source
proof includes both versions of the surrounding module, for GCC and
Clang on Linux and Windows with MinGW-w64. The six additional text
ranges were identical across the four profiles. The request layouts
and caller proofs still differ.

## What the proof says

A successful submission reaches `post` with the embedded queue node
`q` and the CPU kind. Its initial call is `uv_mutex_lock(&mutex)`.
The lock reply supplies the list `xs` and unsigned idle count `n`.
They may have changed while this thread was waiting. Assume a live
ring, a fresh writable node and a separate readable count. Other
threads must respect the critical section.

| Point | What follows |
| --- | --- |
| After acquiring the lock | The CPU enumerator is 0. The slow-I/O enumerator is 2. Neither the early return nor the assignment to the slow-work marker runs. |
| After the inline insertion | The list is exactly `xs ++ [q]`. The other bytes, including all four bytes of `n`, survive. |
| If `n == 0` | Call `uv_mutex_unlock(&mutex)` with the updated heap. |
| If `n != 0` | First call `uv_cond_signal(&cond)`. Pass its returned state to `uv_mutex_unlock(&mutex)`. |
| After unlock returns | Finish `post`. The caller makes no further access to the job before returning zero. A worker may already have removed it. |

The [reader](read.hthr) resolves names and both arms of the slow-I/O
branch. [Execution](eval.hthr) uses the ordinary [block interpreter](../control/README.md)
and actual helper bodies. [The append proof](append.hthr) needs no
bound on queue length or initial contents of the new links.
[The trace proof](trace.hthr) checks the arguments and order of calls
for **any** successful replies. It does not prove that a lock returns,
a worker wakes or the scheduler eventually runs this particular job.

[`Verified::publish`](handlers.hthr) also carries the owner and the
five other pointer values through insertion. The lock must preserve
two 24-byte ranges. The four queue stores preserve them by separation.
This is the point to transfer ownership, before any call that could
change or retire those fields.

## Where the machine reads

The [four stores](words.hthr) write `q->next`, `q->prev`, the old
tail's `next` and the sentinel's `prev`, in that order. The
[frame rule](../tactic/link_frames.hthr) checks both the final C heap
and preservation of protected stack bytes. Matching the final stores
alone leaves two [load obligations](loads.hthr).

1. The old tail comes from `wq.prev` **after** storing `q->next`.
   These are different fields in the record layout.
2. Both GCC builds read `idle_threads` just before the last store.
   Both Clang builds read it just after. Project the value from the
   final C heap and transport the read across that one store using
   separation of the counter from the queue.

The rule rejects a missing write even if another write appears twice.
It also rejects stores outside the proven field set. Repetition alone
is allowed for these ordinary, nonvolatile fields.

## From public entry to the idle test

```sh
python3 examples/c/post_links.py target/uv-owner --out target/uv-insert --controls
```

Open `WindowsGccClang/linked.hthr`. GCC built the host, Clang the
pool. Compare `Before::decision` and `After::decision`. Each uses
one linked body for the [earlier calls](../submit/README.md#follow-the-initializer-return-to-the-mutex)
and [the actual insertion](binding.hthr). On the return from the
lock, Heather relates the saved request to the saved queue node
at offset 112 on Linux and 160 on Windows. It then checks each
reference to `wq` and the counter against the loaded image.

| Pool build | Instructions from lock return through branch | Count loaded | Offset when zero | Offset when nonzero |
| --- | ---: | --- | ---: | ---: |
| Linux GCC | 9 | Before store 4 | 154 | 176 |
| Linux Clang | 8 | After store 4 | 161 | 149 |
| Windows GCC | 9 | Before store 4 | 183 | 208 |
| Windows Clang | 8 | After store 4 | 192 | 180 |

Offsets are decimal bytes from `uv_queue_work`. Each row held in
four links, across both host compilers and both versions.
[`Client::through`](outcome.hthr) proves which offset is reached
using the count on acquisition, even if the queue changed while
the submitter waited. The proof needs the [lock contract](reply.hthr)
and permissions for the live fields.

All eight pairs replayed in the arena kernel. This adds 136
instruction positions to the earlier 476 across 16 links. The
216 negative checks include giving the counter read the relocation
of the final queue store. Windows Clang's two COFF symbol numbers
differ, so the wrong symbol fails immediately. The other three
builds use one section symbol. The relocation field check catches
the substitution there.

## Follow the decision to return

```sh
python3 examples/c/finish_links.py target/uv-owner --out target/uv-finish --controls
```

Each `linked.hthr` checks `decision` and `exit` on each side.
The [site proof](resolve.hthr) binds each direct call to the named
import, checks the return boundary and resolves the argument. A
[single call rule](../tactic/unary.hthr) handles both the retained
pointer and the fresh PC-relative address. Signal needs `&cond`.
Both unlock paths need `&mutex`. Only after unlock has returned can
the [epilogue](unlock.hthr) use the saved stack words.

| Pool build | Signal call | Unlock without signal | Unlock after signal | How the two paths end |
| --- | ---: | ---: | ---: | --- |
| Linux GCC | 183 | 157 | 191 | Separate unlock calls and epilogues. Both clear EAX between pops. |
| Linux Clang | 156 | 168 | 168 | Fall through to a fresh address calculation. An ADD discards a padding push. |
| Windows GCC | 215 | 186 | 186 | Jump backwards to the shared unlock. Restore the saved registers after freeing the home area. |
| Windows Clang | 187 | 199 | 199 | Fall through to the shared unlock. The error path has its own epilogue. |

The byte offsets above identify the CALL instructions. In the 16
linked functions, 180 instruction positions participate in the
success tails. Twenty of those positions also serve the Windows
GCC rejection path. That gives 612 + 180 − 20 = **772 distinct
positions** out of 788. All 16 other positions decode as padding
NOPs. These are positions in proved paths, not execution counts.

All eight pairs passed arena replay. The 260 altered claims include
changing the register in a pop, substituting a different import and
changing just the pointer argument of the signal while leaving the
destination and decoded bytes alone. The last one fails at `c_unary`.

## What a caller can rely on

To track a particular job after publication, [follow the installed
addresses into both handlers](../job/README.md). Use the decision
before unlock even if the worker and the submitter run concurrently.

[`Client::execute`](result.hthr) gives an exit view of the machine
and a complete trace of [one source program](interface.hthr). Use
`Rejection::realizes` for the null worker path. Both use `Realizes`
to connect the actual C result to EAX, the returned heap to memory
and the restored registers, stack and return address to the caller.

| Worker and acquired idle count | Calls in the trace, in order | Result | Final C heap |
| --- | --- | --- | --- |
| Null worker | None | Target's `UV_EINVAL` | Original heap |
| Present, zero | `uv_once`, `uv_mutex_lock`, `uv_mutex_unlock` | 0 | Unlock reply |
| Present, nonzero | `uv_once`, `uv_mutex_lock`, `uv_cond_signal`, `uv_mutex_unlock` | 0 | Unlock reply |

The [trace proof](history.hthr) counts the actual answers. An
[event map](../../../lib/std/codata/itree/translate.hthr) lets the
outer caller reuse the queue's proof. Each reply in the smaller
interface needs a reply in the larger one which maps back to it.
The two interfaces here simply keep the answers unchanged.

The positive path uses a [returning initializer](../submit/service.hthr),
a [lock contract](choose.hthr) and [provider executions](offer.hthr)
at the actual nested call sites. The signal hands its own returned
heap to the unlock. Each reply preserves the caller's saved state.
A provider which diverges cannot discharge the contract. No proof
of the library's scheduler or of progress is implicit here.

The generic theorem, the error path and the call and queue tactics
replayed together in 432 ms in the arena kernel and 2.99 s in the
reference kernel here (12,442 selected entries). This excludes
parsing, proof generation and the per-build certificates.

## Checks and limits

* The shared proposition connecting submission to the list, fields
  and calls replayed in both kernels. Its 1,324 dependency entries
  took 56 ms in the arena checker and 454 ms in the reference checker
  here, excluding generation, type checking and slicing.
* The arena checker replayed all 8,383 entries including the real
  source parses. All 128 altered claims failed at the intended
  theorem for the expected reason. Changes include dropping a lock,
  changing a static object's type, making the wake-up unconditional,
  using the wrong list and corrupting a link store.
* The [input driver](../post_inputs.py) binds the ranges and
  measurements to the same object files used for the linked checks.
  As with the submission proof, selecting ranges, preprocessing,
  compiler measurements and linking the wider build are external.
  The slow-I/O branch has executable semantics. The order and
  wake-up theorem here concerns CPU submissions.
