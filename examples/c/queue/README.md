# Prove and change an inline C queue

See the [experiment and results](../../../docs/surveys/c-libuv-queue.md).
To reverse the stores in `uv__queue_init` and compare the generated
code, run [the header experiment](../record/README.md#check-libuvs-queue-initializer).
To try the five proof rules without installing libuv, check
[these small examples](../tactic/link_tests.hthr).

```sh
scripts/capped target/release/heather check --root . --cache target/k1-cache examples/c/tactic/link_tests.hthr
```

For the real inputs, start from [the work callback build](../README.md#replace-the-enclosing-loop-calculation-in-a-callback)
and set `LIBUV` to that same checkout. Use trusted build products and fresh
output directories. These commands compile and execute native C.

```sh
python3 examples/c/queue_inputs.py "$LIBUV" target/uv-owner \
  --sysroot /usr/x86_64-w64-mingw32 --out target/uv-queues
python3 examples/c/queue_proof.py target/uv-queues target/uv-owner \
  --out target/uv-queue-proof --controls
```

Omit `--sysroot` on Linux-only inputs. Read the generated `source.hthr`.
In `C::Source::Links::Queue::Observed`, `original` and `replacement` prove
the ring postconditions. `identical` compares all final cells. `exact`
characterizes the changed test. `difference`, `minimal` and `missing`
specialize the claims to actual finite heaps.

## Append to an arbitrary ring

Given a verified library `good: Verified(api)`, the call
`append_tail(good.back, layout, ring, fresh)` proves that running
`api.insert_tail` on the sentinel and the new node succeeds. Project
`.result` to obtain the ring for `xs ++ [n]`. Project `.effect`
to reuse the four final links and the frame in a machine proof.
No bound on the number of existing jobs is required.

The [proof](insert.hthr) cuts the ring between the old tail and
the sentinel. It preserves all the edges along the resulting chain
and [closes it](append.hthr) via the new node. For the empty ring
the old tail *is* the sentinel. Requiring all the symbolic roles to
be distinct would lose this case.

On an old edge `p → q` the next field of `p` survives because
`p` is neither the old tail nor the new node. The previous field
of `q` survives because `q` is neither the sentinel nor the new
node. [`c_links_keep`](../tactic/link_keep.hthr) finds these facts
in either orientation and skips writes to other fields. The
[negative tests](../tactic_checks.py) drop each essential distinction
or supply a fact about two unrelated roles.

## Take a job and mark it as executing

The worker calls `remove(q)` and then `init(q)` while holding the
pool mutex. For a ring with sentinel `h` and order `[q, ..xs]`, use
`have d := good.isolate(layout, ring);`. The same verified helpers
give different answers at the two intermediate heaps.

| Projection | What the call or proof establishes |
| --- | --- |
| [`good.look(layout, ring)`](look.hthr) | The queue is nonempty. Its head is `q`. The next node compares equal to `h` exactly when `xs` is empty. |
| [`d.take`](take.hthr) | `remove(q)` links the neighbors. The old links in `q` are still present. |
| [`d.linked`](isolate.hthr) | `empty(q)` returns false even if `q` was the last job. |
| `d.reset`, `d.single`, `d.executing` | `init(q)` sets both links to `q`. Now `empty(q)` returns true. |
| `d.rest`, `d.free` | The order at `h` is `xs`. The removed node is outside that ring. |
| [`d.requeue(good, layout)`](side.hthr) | Appending the removed node gives `xs ++ [q]`, as needed for a deferred slow-work marker. |
| `d.side`, `Appended::side` | The [frame rule](across.hthr) preserves a second ring in the same heap when its sentinel and nodes are disjoint from the affected records. |

This is the first test in libuv's cancellation condition
`!uv__queue_empty(&w->wq) && w->work != NULL`. The intermediate
observation explains the second write. It does not assume that a
concurrent canceller can observe it under the lock. The five theorem
roots for inspection, isolation, requeue and the two frame proofs
replayed in both kernels (459 entries, 19 ms arena and 63 ms
reference on one run). The full imports replayed in the arena
(6,191 entries). Both checks used zero axioms.

## Select only the jobs ahead of a request

[`v.advance(xs, layout, ring)`](advance.hthr) accepts a ring
containing `xs ++ tail`. Its result contains a witness to each
`head`, `remove` and `init` in order, and a ring on exactly `tail`.
`Selected::unique` proves that these transitions leave the same
heap for any two witnesses with the same inputs. This is for
queue operations with no other writes in between. The [worker
application](../threadpool/arrival.hthr) uses a singleton tail.

## Try all five-statement orders

Build [the edit client](../tactic/README.md#edit-a-proof) for `--time`.
The saved mode uses Clang for a proposal, then checks the proposal with
the same independent reader. Both modes parse every new function from C.

```sh
python3 examples/c/queue_orders.py "$LIBUV" target/uv-queues target/uv-owner \
  --sysroot /usr/x86_64-w64-mingw32 --out target/uv-orders
python3 examples/c/queue_schedules.py target/uv-queues target/uv-owner \
  target/uv-queue-proof target/uv-orders --out target/uv-direct --time
python3 examples/c/queue_schedules.py target/uv-queues target/uv-owner \
  target/uv-queue-proof target/uv-orders --out target/uv-saved --time --saved
```

Each directory has a receipt. `source.hthr` contains the imported
functions. `saved.hthr`, when present, proves the proposed library is
exactly the reader output. `schedules.hthr` contains the 120 separate
claims in a single replayable proof. `negative.hthr` is expected to fail
and is never imported. The timed checks have one buffer per C edit.
Compare [the measured rows](../../../docs/surveys/c-queue-edits.csv).

The differences between [a symbolic refusal](../links/symbols.hthr),
[a concrete read failure](orders.hthr) and [a completed call that changes
the result](edits.hthr) matter. Only the last two refute a universal
claim about defined, equivalent execution on all valid inputs.

## Follow a registered callback

Use the same inputs as for the queue proof.

```sh
python3 examples/c/queue_callback.py target/uv-queues target/uv-owner \
  --out target/uv-queue-callback --controls
```

Start with `callback.hthr`. For example,
`C::Source::Links::Queue::Callback::Measured::LinuxGccGcc::study` connects
the selected source, owner, queue library and measured offsets.
[Study::replace](replace.hthr) transfers complete runs under the
registration invariant. [Study::order and Study::complete](result.hthr)
predict the calls and give conditions for completion. In `sample.hthr`,
`completed` and `exact` instantiate the results on a live two-job heap.
One job has a cancellation marker, the other a null worker. Both have
callable completion functions. Try [the sample](sample_test.hthr)
before changing the service relations in [execute.hthr](execute.hthr).

## Enqueue from a completion callback

Use the same build and [owner inputs](../README.md#replace-the-enclosing-loop-calculation-in-a-callback).
The [driver](../queue_completions.py) links a new main with the observed
objects. It sets `UV_THREADPOOL_SIZE=1` in each child before startup.

```sh
python3 examples/c/queue_completions.py "$LIBUV" target/uv-owner target/uv-linux \
  --windows target/uv-win --sysroot /usr/x86_64-w64-mingw32 \
  --out target/uv-completions
```

Omit `--windows` and `--sysroot` for Linux alone. [The client](completions.c)
uses a second event loop and two semaphores to hold the worker first
before any test job starts and then after all six reach the completion
queue. It checks all 64 choices of jobs to cancel. The cancellations
are issued in reverse order. It reads the actual ring before running the
client loop and checks the order and status of every callback.

In the **first** callback it queues and cancels another job. Later
callbacks check that this new singleton remains in the shared queue
while the detached batch drains. Each callback frees its own request.
See [results and limits](../../../docs/surveys/c-libuv-queue.md#work-arriving-during-a-callback).

## Check the instructions between lock and unlock

Use the same inputs as [the provider check](../README.md#continue-from-registration-to-the-lock-provider)
plus `uv-queues` above. These commands expect the full eight pairs of
links. Use fresh output directories.

```sh
python3 examples/c/queue_detach.py target/uv-queues target/uv-owner target/uv-locks \
  --out target/uv-detach --controls
python3 examples/c/queue_agreement.py target/uv-detach --out target/uv-agreement
```

Build [proof_edit](../tactic/README.md#edit-a-proof) and add `--rounds 15`
to either command to measure the cost of repeatedly checking its client.
The first checks both bindings and the composition. The second keeps
those fixed and checks one use of the theorem. Both export and compare
the complete proof in a separate session.

For example, open `WindowsGccClang/assembly.hthr`. Each version imports
the decoded bytes from the same executable as the registration. Look
for `transfer`, then the two applications of [`c_release`](../tactic/release.hthr)
in `detach.hthr`. The [second driver](../queue_agreement.py) reuses
that directory's checked modules in its own output. Its `agreement.hthr`
is a complete example of using [`Pair::agreement`](../detach/end.hthr).
See the [experiment](../../../docs/surveys/c-libuv-detach.md) for
assumptions, timings and the boundary between machine and source results.

The [loop proof](../dequeue/README.md) continues through the compiled
removals and calls. It reuses the `uv-detach` inputs above.
[The return proof](../notify/README.md) goes on to check the actual
request handler, metric updates and epilogue.
