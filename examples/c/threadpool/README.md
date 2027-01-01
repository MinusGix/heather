# Which locks does libuv's worker hold?

The [worker](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/threadpool.c)
runs a `for (;;)` around a waiting `while`, two paths back to the top
with `continue`, a shutdown `break` and a callback. The comment above
the function says a worker never holds the pool and loop mutexes
simultaneously. We checked that claim in a model which can actually
reach the state with both locks held.

## Prove a protocol

The proof of the worker's control flow is [one tactic application](locks.hthr).

```heather
by c_protocol(law, free, [global, global])
```

`law` says how each primitive acts on the tracked state. `free` says
the worker enters without either mutex. Each `global` says the pool
mutex alone is held at a loop header, first the outer loop, then the
wait loop. [The tactic](../tactic/protocol.hthr) checks both answers
to every test, including paths C might rule out for other reasons.
It handles normal exits, early returns, `break` and `continue`
separately. [The soundness proof](../control/certify.hthr) turns a
successful calculation into a safety proof for every finite
observation of the recursive interaction tree under the contract.

[The monitor](monitor.hthr) implements `law` with two independent
bits. A lock sets its own bit, an unlock clears it. A wait exposes a
separate sleeping event between release and reacquisition. The
monitor admits *all* replies, so an environment cannot suppress the
obligation at a bad call by declining to answer.

| Where | Pool | Job's loop | What the proof covers |
| --- | --- | --- | --- |
| Thread name, semaphore post, argument reset | Free | Free | Before the initial lock |
| Both loop headers, guard operands and pool queue operations | Held | Free | Includes slow work, rescheduling and both `continue` paths |
| Inside a wait | Free | Free | Acquired again on return |
| Recovering the job and invoking `w->work(w)` | Free | Free | The point of entry to the callback |
| Clearing `work`, appending to the loop and notifying it | Free | Held | Through entry to `uv_async_send` |
| Shutdown signal, then pool unlock | Held | Free | Unlock leaves both free |
| Any observed procedure exit | Free | Free | No fallthrough with a held mutex |

[Examples of actual monitor traces](paths.hthr) include a sleep
before shutdown and an induction over any finite number of
ordinary jobs followed by shutdown. `c_prepend` checks that the
prefix reaches the already proved continuation with the right
state and remaining trace. [Guard tests](guards.hthr) cover short
circuiting, including the case where the slow marker is alone.

### Mix waits and jobs

[`complete_schedule`](schedule.hthr) takes any finite list of the
steps below, then takes the shutdown path. `waiting` ends the same
kind of history inside a condition wait, before the mutex has been
reacquired. Neither theorem assumes a bound on the number of jobs.

| Step | What the monitor observes |
| --- | --- |
| `idle` | The queue is empty. Skip the head tests and sleep. |
| `full` | The marker is alone and the running limit is reached. Sleep. |
| `work` | Remove and initialize the node, run the callback and notify the loop. |
| `requeue` | Other work follows the marker. Put it at the back and continue. |
| `drained` | The pending queue is empty. Continue without running a callback. |
| `pending(empty)` | Take the last slow job. |
| `pending(queued)` | Slow jobs remain. Reinsert the marker. No thread is waiting. |
| `pending(wake)` | Reinsert the marker and signal a waiter. |

For a previously proved suffix `h`, one more job takes `by c_again(h)`.
One more wait takes `by c_nested(h)`. The [nested rule](../control/nested.hthr)
keeps the rest of the iteration after the wait loop, along with
the enclosing loop's step. The three slow paths share the proof
from `dispatch` onward.

The two schedule theorems, three rules and their dependencies
replayed in both kernels (324 entries, 58 ms in the arena and
3.55 s in the reference kernel here). Times exclude elaboration,
dependency extraction and loading C. Eight [negative tests](../tactic_checks.py)
change the observed wait, the path to `continue` or the proposed
join. Some ask for a valid result with a deliberately wrong proof.

Each step specifies test replies. The monitor checks that the
interpreter can take them in that order and tracks both locks.
Whether those replies are possible for a particular heap or
interleaving is a separate question.

The argument is per worker. It assumes the usual successful effects
of the mutex and condition primitives, including reacquisition on
return from a wait. The body of a callback and synchronization
between workers need separate contracts. The theorem does not
establish global freedom from deadlock, fairness, race freedom,
termination or the correctness of a queue mutation. The
[publication](../post/README.md) and [handler](../job/README.md)
proofs address different parts of the job's life.

## Derive the wait condition from memory

[The heap interpreter](questions.hthr) uses the same pointer
fragments, allocation identities and checked queue code as the
submitter. It reports an error for a failed read. The
[four proofs](decide.hthr) apply to the parsed guard of `worker`
with a verified library, the queue layout and a ring in the
current heap. They work for any ring length.

| Contents of `wq` in order | Last test evaluated | Wait? |
| --- | --- | --- |
| Empty | `uv__queue_empty(&wq)` | Yes |
| Head other than the slow marker, including the exit message | Compare the head to the marker | No |
| Slow marker followed by one or more nodes | Compare the marker's next link to `&wq` | No |
| Slow marker alone | Read the running count and thread count | Exactly when `busy >= (nthreads + 1U) / 2U` |

Only the last row needs any permissions or values for the two
counters. It requires two live, initialized four-byte words.
The [short-circuit rule](../control/README.md#prove-a-short-circuit)
ensures that each evaluated test uses the right state. The
[queue proof](../queue/look.hthr) establishes that comparing the
second link with the sentinel decides whether the marker is alone.

The [arithmetic](threshold.hthr) uses 32-bit unsigned addition.
Increment followed by logical right shift agrees for every input.
For 1 to 1,024 threads the threshold is the mathematical ceiling
of half the count and lies between 1 and 512. At `UINT_MAX`
the sum wraps and the threshold is zero. The last case tests
the semantics outside libuv's configured pool sizes.

The four guard proofs and five arithmetic results replayed in
both kernels (778 entries, 56 ms arena and 201 ms reference).
The full imports replayed in the arena (8,528 entries). Replacing
the large numeral with `BitVec::all_ones` and using the addition
and remainder laws let the reference kernel finish at its original
budget of 100 million steps per declaration. This checks the
decision at a particular heap. No fairness or wakeup assumption
can supply missing counter bytes.

## Select the first ordinary job

[`dispatch_first`](choose.hthr) proves equality of the remaining
interaction trees from two starting points. Begin at `iteration`
with a nonempty ready queue whose head is neither marker. Or
begin at `dispatch` with the selected pointer, the post-init heap
and the slow flag cleared. Both have the same continuation.

The [interpreter](run.hthr) exposes only the two startup services,
locks, condition calls, work callback and async notification.
The [updates](update.hthr) operate on the heap. In particular, the
caller can obtain `d` by [`proof.isolate(layout, ring)`](../queue/README.md#take-a-job-and-mark-it-as-executing).
That supplies both successful calls, the order of remaining jobs
and the new self-links. The seven steps are the wait test, head
selection, exit check, removal, initialization, flag write and
slow check. None of these requires a provider reply.

`dispatch_first` and [`c_steps`](../control/README.md#reach-a-suffix-after-several-statements)
replayed together in 129 ms reference and 45 ms arena (691 entries).
The full imports replayed in the arena (8,589 entries). No proof
about an ordinary job gives the same conclusion for either marker.

### Follow the actual callback read

[`worker_call`](boot.hthr) starts at the loaded function. Thread
naming, semaphore post and pool lock each supply a state. The
worker clears its argument between post and lock. Given an
ordinary head in the state returned by lock, it removes that node,
initializes its links and releases the pool mutex. The reply to
**unlock** supplies the space and memory for the following reads.

| Evidence after unlock | Observation checked in Heather | Proof starts at |
| --- | --- | --- |
| Moving back 24 bytes from the queue node is allowed, and the work slot is readable and contains `op` | Pending call of `op` on the recovered job | [Function entry](boot.hthr) |
| The allowed range starts at the node and covers just its 16 bytes | `Issue::container` at `container_of` | [Function entry](limited.hthr) |
| Recovery succeeds, but the readable work slot contains null | `Issue::invalid_pointer` at the work slot | [Dispatch inside the loop](limited.hthr) |

These are observations under specified pointer rules. A fault
in the model makes no prediction of a particular machine trap.
The results use the same [loop checkpoint](../control/point.hthr).
The [rules for calls and updates](../control/in_loop.hthr) keep the
actual remaining code, continuation and recursion depth. A proof
may stop at a call or continue with a reply and a different state.

### Connect the selected job to the submitter

[`Front::invoke`](join.hthr) accepts a verified pool worker,
the verified body of `uv__queue_work` and a previously installed
request at the head of a queue. The remaining jobs can be arbitrary.

| Interval | Required fact | Who supplies it |
| --- | --- | --- |
| Enqueue to pool lock reply | The internal work pointer and the application's callback survive | Caller, via [`Waiting`](../submit/visit.hthr) |
| Removal and queue initialization | Neither update changes those bytes | [Proved](protected.hthr) from the queue effects and the two private regions |
| Unlock call to unlock reply | Both pointers still survive | Provider contract, open to changes elsewhere |
| Reads after unlock | The request is live and both backwards displacements are allowed | Caller, in the current allocation map |
| Dispatch | The pool calls `syms.work` on the job. Its handler selects `t.worker` with `t.request` | The two conclusions of [`Invoked`](join.hthr) |

[`c_subrange`](../tactic/subrange.hthr) narrows each 24-byte region
protected by submission to the single 8-byte pointer needed now.
The proof does not require the entire queue, heap or allocation map
to survive a call. It ends before execution of application code.

The startup proof is `by c_start(h)`, where `h` proves the loop
observation after the initial lock. The [tactic](../tactic/start.hthr)
follows only calls to the environment and silent transitions in
one unfolded layer. It leaves recursive calls to the proof of the
suffix. This avoids repeatedly reducing the recursive interpreter.
On one run the four worker results above and both [prefix tests](../tactic/start_tests.hthr)
replayed together in 645 ms reference and 84 ms arena (1,543 entries).
The full imports passed arena replay (8,940 entries).

### When does the published job reach the head?

[`published`](arrival.hthr) starts with the actual list from the
[submitter](../post/handlers.hthr), `xs ++ [t.node(win)]`. If all
these jobs are ordinary, there is a sequence of lock acquisitions
that brings the new job to the head. It includes the case where
the submitter found the queue empty.

1. [Select each earlier node](../queue/advance.hthr) in order. The
   proof records both the removal and the reset for each selection.
2. [Follow the loaded worker](ahead.hthr) to the unlock call at
   each of those heaps. The reply to the initial lock in each
   observation supplies the preceding worker's output heap.
3. [Invoke the new job](arrival.hthr) from the resulting singleton
   ring. Its own unlock may change memory, subject to preservation
   of the two slots and permission for the subsequent reads.

These are separate worker observations, not a scheduling theorem.
They cover a sequence without intervening heap changes between
earlier selections. A slow marker or shutdown sentinel requires
different control flow. For arbitrary intervening changes use
`Front::invoke` at a separately established front.

For a policy granting the whole request at each conversion,
[`Access::enclosing`](starting.hthr) discharges both pointer
calculations. Both start with the **current** allocation map.
The node and job are at offsets 112 and 88 on Linux, 160 and 136
on Windows. A policy limited to the node itself fails at the
first subtraction on both layouts. The [source tactic](../tactic/enclosing.hthr)
also allows a one-past pointer for subtraction. It gives no
permission to dereference that pointer.

The publication, invocation, enclosing-range and queue uniqueness
proofs plus three [range tests](../tactic/enclosing_tests.hthr)
replayed together in 825 ms reference and 73 ms arena (1,659
entries). The full imports passed arena replay (8,896 entries).

## Run ordinary jobs from startup to shutdown

[`Heap::execute`](history.hthr) takes a checked source, the startup
replies, a list of tasks and evidence for those tasks in order.
Heather computes the full interaction, including the heaps at the
call sites. The length is arbitrary. The empty list shuts down after
the initial pool lock. These are possible executions under the
specified replies. An application is free to give a different
reply, or never return.

| At this point | Client provides | Heather checks |
| --- | --- | --- |
| Pool lock returns | A ready ring with the expected ordinary job at its head | The wait guard, head read, sentinel test, removal, reset and slow flag |
| Pool unlock returns | Permission to recover the job and its current work slot | The actual indirect call with the recovered job |
| Work returns | A readable loop pointer in the job and the loop's current region | Which mutex is acquired |
| Loop lock returns | Permission to write `work`, current loop pointer, private fields, loop queue and a fresh job node | The clear followed by the append. The new order is `prior ++ [node]`. The work pointer stays null. |
| About to send | No new reply required | The address of the async handle from the post-append heap |
| Send returns | The loop pointer still identifies this loop in the new heap | The second mutex lookup and unlock |
| Loop unlock and pool lock return | The two replies, including the next ready queue | Re-entry with the updated frame. An ordinary job skips the slow counter decrement. |
| Exit sentinel reaches the head | A distinct slow marker and replies to signal and unlock | [Signal, release, break](closing.hthr) without removing the sentinel |

Several facts keep the proof local.

* [`Owned`](owner.hthr) concerns the loop field of the nested job
  at offset 16. A pointer in the outer request alone cannot
  justify the access. Each service can replace the heap.
* [`Ring::framed`](../queue/retain.hthr) runs the separation
  argument in the opposite direction. A write in a private
  region cannot affect the queue. After the append, the same
  separation keeps the cleared work slot and the completion
  fields intact. See [`Locked::deposit`](deposit.hthr).
* [`Round::send`](round.hthr) stops with the async call pending.
  [`Round::then`](round.hthr) handles a returning send. The
  [loop rule](../control/return_to.hthr) takes the next iteration's
  state and proof of its remaining interaction. The user does
  not choose an interpreter depth.

The history accepts an observed work slot for each ordinary task.
To identify it with an earlier submission use the [publication
proof](../job/README.md#from-the-submitted-queue-to-application-code).
The lock monitor separately covers waits, slow jobs and rescheduling.
The heap history here excludes those cases.

The extraction below replayed in 762 ms reference and 85 ms arena
(1,465 entries). Full imports including the two extra field tests
passed arena replay (8,961 entries). Run from the repository root after
building Heather and [`proof_slice`](../README.md#replay-one-named-theorem).

```sh
h=target/release/heather
src=examples/c/threadpool/history.hthr
"$h" check --root . --cache target/k1-cache --wire-out target/history.k1 --json "$src"
target/release/examples/proof_slice "$src" target/history.k1 target/history-proof \
  C::Source::Worker::Heap::execute C::Source::Worker::Heap::Round::send \
  C::Source::Worker::Heap::Deposit::order C::Source::Worker::Heap::Deposit::pending
"$h" replay --arena --json --fuel 5000000 target/history-proof/proof.k1
"$h" replay --json --fuel 5000000 target/history-proof/proof.k1
```

## Deliver a completed request

The worker clears `work` and appends the node. The event loop
uses `work` to choose between success and cancellation. The
[bridge](finished.hthr) keeps the null pointer, the done handler,
the outer request's loop and the optional application callback
until the handler reads them. An unrelated operation is free
to change the active count before delivery. Use the count from
the [current heap](counter.hthr).

* [`AtFront`](harvest.hthr) starts with the actual result of an
  append to an empty completion queue. It also works given any
  ring headed by this job. Moving to the local list and removing
  the head preserve the count and all four fields. Across a service
  call, `Retained` specifies which bytes must stay fixed.
* [`AtFront::step`](channel.hthr) rewrites the execution of the
  loop in **either direction**. For a nonempty queue headed by an
  ordinary completed request, the internal event has the done
  address, embedded job and status zero. Heather checks the
  decrement modulo 2³², including when the input count is zero.
  The optional application call gets the enclosing request and
  zero. The remaining loop starts on the application's actual
  return state. [`Taken::unroll`](../queue/uncons.hthr) works for
  any type of event.
* [`AtFront::one`](consume.hthr) gives an exact result for one
  job. If there is no application callback, the last empty test
  follows outright. With a callback it suffices to retain the
  readable local sentinel and **eight bytes** of its next link.
  The request can have been freed by this point.

To replay the local proofs from `consume.hthr`, use the
[history commands](#run-ordinary-jobs-from-startup-to-shutdown)
with that input and the following names in the extraction step.
The 1,133 entries replayed in 543 ms reference and 70 ms arena.

```sh
c=C::Source::Links::Queue::Callback
target/release/examples/proof_slice "$src" target/history.k1 target/history-proof \
  "$c"::Consumer::invoke "$c"::Consumer::actual "$c"::Consumer::enqueue "$c"::Waiting::links \
  "$c"::Consumer::single "$c"::AtFront::held "$c"::AtFront::move "$c"::AtFront::moved \
  "$c"::AtFront::remaining "$c"::AtFront::rest "$c"::AtFront::absent \
  "$c"::AtFront::preserved "$c"::AtFront::one
```

### Between notification and delivery

[`InFlight`](delay.hthr) keeps the four pointers and the two
links of each element of the singleton ring, including the sentinel.
It says nothing about the count. [`Consumer::changed`](count_change.hthr)
proves a concrete intervening four-byte store at the active count
can change it to **any** `u32`. The resulting `Pickup` uses this
new count. [`Pickup::count`](answer.hthr) gives the actual bytes
at the application boundary. Other queues can be live.

[`Study::versions`](bridge.hthr) connects the worker's measured
queue and handle offsets to the event-loop registration, the
enclosing loop, its lock and the two parsed sources. The mutex
offset follows from its position after the queue. For one job,
both the original and the edited `uv__work_done` agree with the
following specifications up to the metrics suffix.

| Theorem | Service condition | Exact result |
| --- | --- | --- |
| [`received`](posted.hthr) | Unlock preserves the local job and list. Returning application leaves the final empty test true. | One success event and some actual unlock reply followed by the optional application effect. Neither service has to be deterministic. |
| [`silent`](site.hthr) | This unlock returns unchanged. The application pointer is null. | One internal success event. The result is the computed heap after removal and decrement. |
| [`callback`](site.hthr) | This unlock returns unchanged. A returning application preserves the final test. | One internal success event. The application relation receives the exact saved pointer, enclosing request and zero, on that computed heap. |

These are equivalences. A blocking application need not produce a
returning trace. The main premise on entry is successful acquisition
of the same mutex. The [registration](../owner/install.hthr)
includes permission for the callback cast. The result says nothing
about when delivery is scheduled.

Use `src=examples/c/threadpool/site.hthr` in the
[replay commands](#run-ordinary-jobs-from-startup-to-shutdown)
with this selection. Both kernels replayed 1,497 entries (571 ms
reference, 77 ms arena).

```sh
c=C::Source::Links::Queue::Callback
target/release/examples/proof_slice "$src" target/history.k1 target/history-proof \
  "$c"::immediate "$c"::InFlight::then "$c"::Consumer::changed "$c"::Pickup::cleared \
  "$c"::Pickup::local "$c"::Study::received "$c"::Pickup::protect "$c"::Pickup::count \
  "$c"::Study::silent "$c"::Study::callback
```

### Go from publication to the application

[`Wake::absent` and `Wake::present`](wakeup.hthr) put the two
threads together for a specific schedule. Take an ordinary job
after any number of earlier ordinary selections, with an empty
completion queue when the worker acquires the loop lock.

| Boundary | Proof obligation discharged | External condition |
| --- | --- | --- |
| Publication to pool unlock | [Any number of unlinks and resets](../queue/protect.hthr) preserve both three-pointer regions. | Protect the fields through the reply to pool unlock. |
| Pool unlock to application worker | Read the inner slot from this heap, then evaluate the submitted `uv__queue_work` on the same heap. The user function receives its original request. | Live request and two valid enclosing ranges. |
| Application worker to completion queue | [Narrow the protected set](travel.hthr) to the two loop pointers, done and after. Infer both loop reads and the pending completion at the next lock. | Current rights and those four fields preserved through work and acquisition. |
| Clear to notification | [Run the worker](report.hthr) with its actual work call, loop lock, clear, append and async send. | A fresh node and a separate count and job area. |
| Notification to release | [Follow the return of send and unlock](release.hthr). The worker is about to lock the pool again. | The send reply still identifies the loop. |
| Worker to loop thread | [The state returned by unlock](relay.hthr) is exactly the one acquired by the loop. Both sides use the same queue routines, handler symbols and enclosing-range policy. | Synchronization, registration and preservation through the handoff, with a fresh count. |
| Event loop to application | Derive the trace and full reply relation through either version of the C loop. The application receives the same request and status zero, or no external call occurs. | This loop unlock leaves memory unchanged. A returning application preserves the final test. |

This joins two observations on a shared heap. The proof doesn't
derive thread scheduling, a C11 happens-before graph, or a native
lock implementation. The two applications have separate roles.
The worker call is read from the heap. Its reply is an input.
The completion callback can determine the final heap or block.

Use `src=examples/c/threadpool/wakeup.hthr` with the
[replay commands](#run-ordinary-jobs-from-startup-to-shutdown)
and the following selection (2,459 entries, 1.70 seconds reference
and 203 ms arena).

```sh
v=C::Source::Worker::Heap
c=C::Source::Links::Queue::Callback
target/release/examples/proof_slice "$src" target/history.k1 target/history-proof \
  "$v"::Returning::same "$v"::Returning::held "$v"::Visit::send "$v"::Visit::work_call \
  "$v"::Visit::done "$v"::Visit::completes "$c"::Wake::absent "$c"::Wake::present "$c"::Wake::active
```

### Construct a request from its initial bytes

The example starts with two self-linked queues, a registered
async handle, a token in `req->data` and zero active and idle
counts. The [object map](sample.hthr) gives each live object a
separate block with 4,096 bytes of backing storage. Types and
field positions use the measured sizes. The requests and loops
occupy just part of those blocks.

1. [Run initialization](initial.hthr) using an already complete
   `uv_once`. The lock reply leaves the heap unchanged.
2. [Read back the slots](room.hthr) written before submission.
   The actual entry stores preserve both rings, the idle count,
   the data token and the async registration. The active count
   becomes one.
3. [Execute the posting code](programs.hthr) and return zero
   with three service replies. The worker starts on the very same
   heap. [Insertion, removal and reset](pool.hthr) preserve the
   separate completion queue.
4. [Run the worker](ordinary.hthr). The application work function
   receives the original request. Use a returning service with
   unchanged memory for work, send and the lock replies in this
   schedule. The result includes release of the loop mutex.

The client supplies checked definitions in `Sources`. The example
builds the heap, rights, register of live objects and service
replies. It works with both ABI layouts and with and without an
application callback.

Two changes made this example cheaper to check. [`c_block`](../tactic/block.hthr)
uses the round trip from a natural number through an unsigned
64-bit size. The count proof reuses [`Ready::count`](../submit/fields.hthr)
and the zero-addition law. Direct reduction hit a 30 million
step limit on each of those declarations. The revised proofs
fit a 5 million per-declaration limit. Running the
[replay commands](#run-ordinary-jobs-from-startup-to-shutdown)
with `src=examples/c/threadpool/ordinary.hthr` and this selection
took 1.80 s reference and 123 ms arena (2,363 entries).

```sh
d=C::Source::Links::Queue::Callback::Demo
target/release/examples/proof_slice "$src" target/history.k1 target/history-proof \
  "$d"::Sources::entry_run "$d"::Sources::scheduled "$d"::Sources::invoked \
  "$d"::Sources::one "$d"::Sources::registered_slots "$d"::slots "$d"::empty \
  "$d"::active "$d"::lock "$d"::opened "$d"::data
```

### Run the submission and callback together

[`Demo::Checked::run`](receipt.hthr) gives a single receipt for
this schedule. It contains the returning submission, both worker
calls, release of the mutex, executions of **both** event-loop
bodies and a characterization of all their returning outcomes.
The worker's final heap is the loop's initial heap. The proof
[tracks the original registration](registration.hthr) through
the writes on both threads.

| Application callback | Internal event | Final active count | Final `req->data` |
| --- | --- | ---: | --- |
| Absent | `uv__queue_done(job, 0)` once | 0 | Initial token |
| Present | `uv__queue_done(job, 0)` once | 0 | Null |

The internal completion still runs when there's no application
callback. For the present case, [the application rule](user.hthr)
uses `c_init` on the C statement `req->data = 0;`. It binds the
request argument, treats `data` as a pointer at offset zero and
checks the writable region. The [final reads](choice.hthr) refer
to the actual pointer fragments and four counter bytes. The proof
also shows the write preserves the loop's final empty test.

This covers one scheduling choice, the [specified lock replies](session.hthr)
and an application statement. The event-loop source relation stops
before the metrics suffix. To supply the C definitions the caller
must prove `Sources` and `Study` with the same routines, layouts
and callback inputs.

Use the [replay commands](#run-ordinary-jobs-from-startup-to-shutdown)
with `src=examples/c/threadpool/receipt.hthr`, this selection
and `--fuel 200000000` for both replays. One run took 10.78 s
reference and 186 ms arena (2,998 entries).

```sh
target/release/examples/proof_slice "$src" target/history.k1 target/history-proof \
  C::Source::Links::Queue::Callback::Demo::Checked::run
```

### Replay both compiler inputs

Use the [owner and queue records](../queue/README.md) from the
same build. To generate a proof including the caller and worker,
run the following command from the repository root.

```sh
python3 examples/c/threadpool_demo.py target/uv-queues target/uv-owner \
  --out target/uv-demo --controls --replay
```

Each pool build supplies the public entry, posting code, ten queue
routines, worker and both completion handlers. The two host builds
supply registration and enclosing-loop inputs. The driver checks
both versions of the pool object and compares the queue definitions
with the separate queue client. In Heather, [`shared_api`](install.hthr)
uses success of the worker's library parse and method lookup to
show both clients use the same programs. [`assemble`](install.hthr)
combines the proofs before substituting any concrete syntax trees.

| Pool | Two host compilers | Receipts | Full arena entries | Rejections |
| --- | --- | ---: | ---: | ---: |
| Linux GCC | GCC, Clang | 4 | 9,786 | 8 |
| Linux Clang | GCC, Clang | 4 | 9,786 | 8 |
| Windows MinGW-w64 GCC | GCC, Clang | 4 | 9,786 | 8 |
| Windows Clang with MinGW-w64 | GCC, Clang | 4 | 9,786 | 8 |

Each row checks 7,239 declarations including imports. Each
`demo.hthr` instantiates `clear` and `keep` for each host. Each
receipt covers both source versions. The failed claims swap the
layout, queue head, edit, link positions or helper. `--replay`
also extracts the three **shared** proofs once and checks those
3,003 entries in both kernels. One run took 180 ms arena and
13.72 s reference. The concrete instantiations and their parser
dependencies went through the arena kernel. Compiler attribution,
byte extraction and ABI measurements remain external.

### Observe the token after a real return

[The C client](delivery.c) submits one request at a time and
alternates a null callback with the real assignment. It reuses
the same request, so it reinstalls the token before each submission.
The worker checks the request, loop and token and increments a test
counter. The application handler ignores status. The test driver
checks the active count at entry and on successful submission,
then reads the count and data after `uv_run` returns.

```sh
python3 examples/c/threadpool_delivery.py "$LIBUV" target/uv-owner target/uv-linux \
  --windows target/uv-win --sysroot /usr/x86_64-w64-mingw32 \
  --out target/uv-delivery
```

Use the inventories and owner build from the [queue experiment](../queue/README.md).
Omit the Windows options with a Linux-only owner build. The driver
[relinks the same library objects](../queue_completions.py) and
runs the programs with `UV_THREADPOOL_SIZE=1`. Each host directory
retains the preprocessed client, object, commands, images, maps,
callback instructions and per-request traces.

| x86-64 | Linked programs | Returned with token | Returned with null | Active count nonzero at return |
| --- | ---: | ---: | ---: | ---: |
| Linux | 8 | 512 | 512 | 0 |
| Windows under Wine | 8 | 512 | 512 | 0 |

Each row includes GCC and Clang on both sides and both event-loop
versions. These executions test the same predicted observations.
They have real scheduling and a visit counter for instrumentation.
The source example allows a specific schedule and models the work
service as preserving its heap.

### Return to the caller of the linked completion handler

The source theorem determines a heap **before** the decrement
from the original submission and the moves on the two threads.
[`ready_job`](dispatching.hthr) recovers the owner, request,
active count and optional handler there. [`Checked::deliver`](actual.hthr)
uses that state to start a checked execution at the local
`uv__queue_done` symbol.

| From | To | What follows |
| --- | --- | --- |
| Entry with the embedded job and status zero | Indirect jump or return | [The completion code](../notify/checked.hthr) unregisters the request, then reloads the actual function pointer. |
| Null pointer | Original caller | [`resume`](invoke.hthr) needs no application code or grant to write `data`. |
| Non-null pointer | Application entry | The request, status, code address and the caller's saved return address follow from the [jump proof](../notify/route.hthr). |
| Application entry | Original caller | [`Verified::finish`](returning.hthr) writes eight zero bytes. It relates the whole resulting memory to the source heap, including untouched fields. The return restores the stack, saved registers and Windows nonvolatile vector lanes. |
| Either return | [`Readout`](readout.hthr) | Read a four-byte zero at the count address. Read zero or the address of the live token at the request. If the token address is nonzero, a zero value here is equivalent to a callback being present. |

[The application reader](../writes/handler.hthr) consumes the
entire expanded function. It binds the first parameter in a
typed assignment block and requires a separate unused integer
parameter. [`Accepted::result`](application.hthr) relates running
that full definition to the single-statement rule used by the
source proof.

[`Image::run`](image.hthr) uses the same load bias for both symbols.
It assumes sound code and data permissions, the loaded intervals,
a valid call frame and a representation of the derived source
heap at entry to the completion handler. It checks the two local
functions through return to the event-loop code. The earlier
source executions still use the specified service replies.
There is no assumption that the two compiler builds give a
symbol the same address.

A selection containing `Checked::deliver`, `Verified::finish`,
`Readout::null` and `Accepted::result` replayed 12,944 entries
in both kernels (358 ms arena and 12.03 s reference). Use the
[replay commands](#run-ordinary-jobs-from-startup-to-shutdown)
with `src=examples/c/threadpool/actual.hthr`, this selection and
`--fuel 200000000` for both replays.

```sh
d=C::Source::Links::Queue::Callback::Demo
target/release/examples/proof_slice "$src" target/history.k1 target/history-proof \
  "$d"::Checked::deliver "$d"::Readout::null "$d"::Accepted::result \
  C::Object::Delivery::Verified::finish
```

### Check the two symbols in every returning executable

Use the run directory above. This includes the application object
and the actual executables whose traces recorded those 2,048 returns.

```sh
python3 examples/c/threadpool_image.py target/uv-queues target/uv-owner target/uv-delivery \
  --out target/uv-images --controls --replay
```

[The driver](../threadpool_image.py) rechecks the trace, input hashes,
map and symbol measurements. It reads the expanded `delivered` body
and the application object separately. In each pair's `linked.hthr`,
`Before::joined` and `After::joined` each bind the source proof, the
local `uv__queue_done` and the application's `delivered`. The two
symbols in a program use one load bias. A COFF interval can include
padding after the application's eight executed bytes.

| Host OS | Host CC | Pool CC | Full arena entries | Selected entries | Arena ms | Reference s |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| Linux | GCC | GCC | 35,624 | 13,603 | 455 | 12.84 |
| Linux | GCC | Clang | 35,624 | 13,602 | 1055 | 10.77 |
| Linux | Clang | GCC | 35,624 | 13,603 | 1142 | 14.10 |
| Linux | Clang | Clang | 35,624 | 13,602 | 992 | 14.30 |
| Windows | GCC | GCC | 35,637 | 13,605 | 472 | 15.63 |
| Windows | GCC | Clang | 35,629 | 13,602 | 437 | 15.68 |
| Windows | Clang | GCC | 35,637 | 13,605 | 416 | 15.40 |
| Windows | Clang | Clang | 35,629 | 13,602 | 932 | 11.87 |

Both timing columns measure the selected replay under concurrent load.
The selection includes the complete parses of [`uv__work_submit`](../submit/README.md#check-the-whole-uv__work_submit-definition)
and `delivered`. The
[proposal](../spelling.py) supplies a split of the bytes. The
[scanner and grammar proofs](../writes/README.md#reuse-a-parse-when-editing-a-proof)
check this split and recover the typed store. The selection also
contains [`Image::run`](image.hthr), `Accepted::result`,
`Readout::null`, the [application path](../frame/immediate.hthr)
and both [library paths](../notify/README.md#check-both-machine-exits-after-a-counter-write).
The full arena check adds the remaining library parses, object and
instruction decoding, linking evidence and construction of both
`Image` witnesses. A reference replay including the general
`Program::run` dependency reached the 8 GiB process limit here.

`Image::run` returns an [`Observed` result](image.hthr) that also
relates the application text to the final machine memory. If the
callback ran, the parsed handler produces the predicted heap and
**every** heap it can return agrees with the machine representation.
Without a callback, the post-decrement state is already final.
That case needs no grant to run an application store.

Per row, four altered C claims dropped or duplicated the store,
wrote another field or used the status parameter as a pointer.
Six altered linked intervals changed the base register, immediate
or final `ret` in each version. All 80 claims failed at their stated
goals. The file and trace measurements come from the runner. The
machine theorem starts with the loaded code, permissions, call
frame and entry heap described above. The observation after
`uv_run` is a separate native test.

## Check the source

Keep the [owner build and its compiler environment](../README.md#replace-the-enclosing-loop-calculation-in-a-callback).
Use a fresh output directory for each command.

```sh
python3 examples/c/threadpool_source.py target/uv-owner \
  --out target/uv-worker --controls
```

In `target/uv-worker/thread.hthr` look for `safe`, `allow_inverted`
and `violates_both` in `C::Source::Worker::Observed::linux_clang`.
The other three inputs have their own proofs. The [reader](read.hthr)
binds local names by role and consumes the whole preprocessed
definition, including the nested loops. It recognizes the operations
and tests of this worker using the [shared statement language](../control/README.md).
It is a specialized reader. The extraction of ranges from an
expanded unit, compiler configuration, typedefs and layout probes
remain external inputs.

[The package](checked.hthr) also requires the counters, sentinel,
threshold expression, queue layout and ten inline queue routines
from that unit. It includes separate proofs of the routines'
contracts. The loop uses the following measured byte offsets.

| Build | `wq` | `wq_mutex` | `wq_async` | Mutex size | Async size |
| --- | ---: | ---: | ---: | ---: | ---: |
| Linux x86-64, GCC and Clang | 120 | 136 | 176 | 40 | 128 |
| Windows x64, MinGW-w64 GCC and Clang | 192 | 208 | 248 | 40 | 224 |

### What changes the result?

[Fourteen edits](../threadpool_edits.py) per profile all compiled.
All 56 also parsed successfully. Each classification is a positive
equality in the proof file. [A successful check](judge.hthr) gives
the trace guarantee even when the parsed program differs from the
original. A failed check by itself could reflect an unreachable path
or unsuitable loop invariants.

| Change in each profile | Check | Additional evidence |
| --- | --- | --- |
| Rename local `q` | Pass | Same parsed term |
| Initialize the detached queue node after clearing the slow flag | Pass | Different term, same lock rule |
| Invert the idle-thread test | Pass | Changes wakeup behavior. The rule cannot distinguish it. |
| Move loop lock before the work call | Fail | A trace reaches the callback with the loop locked |
| Take the pool mutex before releasing the loop mutex | Fail | A trace reaches the unlock holding both |
| Signal after pool unlock on shutdown | Fail | A trace reaches the signal holding neither |
| Move send, change wait, continue at shutdown, leak, drop initial or back-edge lock, release on the slow path, clear before acquiring | Fail | Eight additional protocol rejections per profile |

For the three rows with traces, [the proofs](broken.hthr) show that
the edited source parses to precisely the rewritten program and that
a finite execution contradicts its claimed safety. A pending call is
enough. There is no assumption of a successful reply to an illegal
call. These are counterexamples to this protocol in the monitor.

The four-profile run checked 7,019 declarations and replayed 9,201
entries in the arena kernel with no axioms or unfinished entries.
The separate slice for the three symbolic counterexamples replayed
606 entries in both kernels (89 ms arena, 1.45 s reference on one
run, excluding elaboration and selection). The 172 deliberate
rejections comprise 44 protocol claims, 52 claims of unchanged
syntax, 44 other source changes, 12 configuration changes and 20
bad layout values. Each failure must occur at its own theorem.

## Compare the linked worker

```sh
python3 examples/c/threadpool_relink.py "$LIBUV" target/uv-owner \
  target/uv-worker target/uv-linux --windows target/uv-win \
  --sysroot /usr/x86_64-w64-mingw32 --out target/uv-worker-links
```

The driver relinks only the three counterexamples above. It never runs
the altered binaries. Each of the four workers is paired with each
host compiler on its own platform. The eight original links come from
the owner run. Each of the 24 new links changed bytes in `worker`.

| Worker compiler | Original instructions | Original bytes | Unlinked bytes identical after swapping shutdown signal and unlock? |
| --- | ---: | ---: | --- |
| Linux GCC | 148 | 657 | No |
| Linux Clang | 134 | 630 | Yes |
| Windows GCC | 152 | 640 | No |
| Windows Clang | 139 | 644 | Yes |

For the Clang rows, exactly six bytes differed after linking in
each host. In the object, zero displacement fields looked identical
while the symbol references changed. A comparison that hashes only
the unrelocated range cannot detect this edit. Counts and byte
comparisons here come from the build receipts. The disassembler's
list of transfer sites alone cannot establish execution order.

## Stop before the second service replies

[The source relation](stopping.hthr) loads the globals, queue helpers
and actual body for each order. Both bodies have a complete shutdown
trace. Only the original worker follows the lock protocol. The edited
trace calls `uv_cond_signal(&cond)` with neither lock held. This
violates the worker's protocol. It need not be an error for a general
condition variable API.

[The machine relation](shutdown.hthr) begins at the instruction that
sets up the first argument. It requires arrival there with the
worker frame, live registers, image, memory rights and address
bounds in `PairSetup`. A cached address must already be present.
The theorem does not establish that the preceding branch selected
shutdown. The address book and the operating system services are
external inputs.

[`Agreement::offer`](offered.hthr) needs only the **first** provider
to return. Its contract receives the actual entry, argument, saved
frame and ownership fact. It supplies a post-state consistent with
the source action and preserves the ABI and protected stack words.
Ownership can include ghost state. No mutex representation is
assumed. The epilogue leaves that state and memory intact.

| Checked direction | First service returns | Entry reached by the jump | Pool mutex at that entry |
| --- | --- | --- | --- |
| `Offered::original` | Signal the condition | Unlock the mutex | Held |
| `Offered::late` | Unlock the mutex | Signal the condition | Free |

With both service contracts, `Agreement::run` proves that the final
return resumes the worker's original caller. The final jump has no
return instruction of its own. In a dependency slice of 714 entries,
the first call's [stack rule](../tactic/preserved.hthr),
`c_service_return` and the test for the permitted order replayed
in 43 ms in the arena and 139 ms in the reference kernel. The
[general execution proof](../../../issues/small-kernel-c-loops.md#a-direct-call-followed-by-a-tail-jump)
has a larger set of dependencies.

## Check both shutdown orders in the linked worker

Use the three directories produced above. Leave the original and
edited binaries in place until validation finishes. This step reads
them and checks proofs without executing the edited workers.

```sh
python3 examples/c/threadpool_links.py target/uv-owner target/uv-worker \
  target/uv-worker-links --out target/uv-stop --controls --replay-paths
```

In each directory name the host compiler comes first, then the
worker compiler. In `LinuxGccClang/shutdown.hthr`, for example,
`agrees` connects the parsed source order to the static objects,
called symbol and tail target in the indicated Clang worker. The
host executable came from the GCC build. `image_positions` gives
the complete list of differing byte offsets, counted from zero.

| OS | Host | Worker | Changed bytes before link | After link | Instructions per path | Full arena entries | Entries in both kernels | Arena ms | Reference ms |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Linux | GCC | GCC | 14 | 19 | 11 | 34,492 | 3,806 | 93 | 2,864 |
| Linux | GCC | Clang | 0 | 6 | 11 | 30,711 | 3,805 | 108 | 2,796 |
| Linux | Clang | GCC | 14 | 19 | 11 | 34,492 | 3,806 | 93 | 3,318 |
| Linux | Clang | Clang | 0 | 6 | 11 | 30,711 | 3,805 | 195 | 2,263 |
| Windows | GCC | GCC | 4 | 6 | 13 | 34,496 | 3,808 | 91 | 2,668 |
| Windows | GCC | Clang | 0 | 6 | 13 | 30,715 | 3,807 | 80 | 2,130 |
| Windows | Clang | GCC | 4 | 8 | 13 | 34,496 | 3,808 | 103 | 2,838 |
| Windows | Clang | Clang | 0 | 6 | 13 | 30,715 | 3,807 | 79 | 2,967 |

Each time covers the six local proofs (`layout`, `call` and
`jump` for each order) and their dependencies in one run.
The full arena column also includes C parsing, object reading,
relocations, the agreement proof and the byte comparison. All
replays in the table finished with no axioms or skipped entries.
The [general rule](identify.hthr) for reading the order from
the two relocation rows also replayed separately in both kernels
(5,518 entries, 143 ms arena, 2.57 s reference).

For the Linux GCC host with the Clang worker the two unlinked
function intervals are equal. After linking, offsets **595, 600,
601, 607, 626 and 627** differ. Bytes in the displacement of
each `lea` change, as do bytes in the `call` and `jmp`. The
[comparison proof](../object/difference.hthr) covers the entire
interval, including all unchanged positions.

* `no_classifier` proves that **any function** of just the unlinked
  instruction bytes must miss at least one order on these inputs.
  The proof applies to each Clang row.
* `order` reads the original [relocation rows and symbol table](../object/unlinked.hthr)
  at the two indices certified by `agrees`. It identifies both
  orders without the final service addresses. This uses a known
  pair of sites. Discovering them still uses a proposal.
* `objects_distinct` excludes naming either static argument as
  the other at the same item, member and source symbol. On Linux
  GCC the mutex address is retained. On Windows GCC both addresses
  are retained. Both Clang workers form both addresses in the
  checked paths. A retained address is an entry premise.

The [negative tests](../threadpool_controls.py) changed a single
claim at a time. All 304 failed at the proposed declaration.

| Change | Rejections |
| --- | ---: |
| External name, opcode, relocation row, destination or linked displacement | 160 |
| Static name, relocation field or address calculation for the object | 96 |
| Actual argument to the first call or final jump | 32 |
| Source order | 16 |

Sixteen Linux static-name tests produced only `K1 rejected
declaration`. The positive `objects_distinct` theorem independently
rules out those names. The [driver](../threadpool_links.py)
checks the proposal and file hashes, rechecks the input histories
and records the individual diagnostics and both replay results.
The checks do not cover the branch into the shutdown block, the
whole worker frame setup or the implementation of either service.
