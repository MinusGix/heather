# From libuv’s work queue back to the caller

What if a completion handler frees its own request, submits another job
and changes the event counters? On return, which pointers still have to
be usable, and which numbers should the caller see?

The [work loop](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/threadpool.c#L309-L396)
answers all three questions. The [first theorem](../../examples/c/metrics/client.hthr)
follows its compiled instructions through the return. The
[second](../../examples/c/notify/client.hthr) supplies the actual local
completion function used for `uv_queue_work`. It leaves the user's
`after_work_cb` as a contract. [Run the checks](../../examples/c/notify/README.md)
or [look up the other C features](c-features.md).

## What the caller gets

The source edit changes how `uv__work_done` finds the enclosing loop.
Each compiler builds both versions. For each linked pair the theorem
takes a common source description and **two separately loaded clients**.
It produces a registration fact and a return for each client. Each
return has its own locked state, ordered calls, post-state and machine
image. Its particular source trace and outcome are allowed by **both**
expanded definitions. A nondeterministic application can make different
choices between runs. There is no requirement that two final memory
images have the same addresses or bytes.

| Step | Established in Heather | What the environment supplies |
| --- | --- | --- |
| Register | [The stored function and its owner](../../examples/c/owner/registration.hthr) agree with the callback received by the work loop. | The event system hands off this registration while it is still valid. |
| Lock, move and unlock | [Two real calls and the inlined move](c-libuv-detach.md) leave a local ring at the first machine test. | Loaded code, stack, CPU and service contracts for the selected synchronization paths. |
| Remove and call | [The loop](../../examples/c/dequeue/client.hthr) identifies the next node, both link writes, the callee, the embedded job and cancellation status. | The initial list, live permissions and the invariant on the remaining work. The length fits a signed `int`. |
| Unregister | [The local completion](../../examples/c/notify/checked.hthr) recovers the request, loads its owner and decrements the 32-bit active count. | A registered request, the right enclosing range, the active union member and compatible pointer types. |
| Enter application code | [The two paths](../../examples/c/notify/reply.hthr) either return directly or reach the application at its actual PC, with the request and status in the ABI registers. | Only a non-null application needs a returning implementation. The next iteration needs a valid invariant and permissions in either case. |
| Finish | [The suffix](../../examples/c/metrics/finish.hthr) observes the heap after the last call. It can skip all metric reads or change one or two 64-bit counters. | For a long batch, grants for the fields the selected path actually uses. |
| Return | [The result](../../examples/c/metrics/returning.hthr) relates live C bytes to the final memory, retires the local sentinel and accounts for the stack, return PC, nonvolatile registers and clear direction flag. | The application and providers respect their return and stack contracts. |

The OS, scheduler and eventual delivery of notifications are outside
the model. So are arbitrary callbacks, absent a proof of their contract.
Inputs include compiler preprocessing and layout measurements, selected
source ranges, link placement and symbol resolution. K1 checks the
corresponding parsed definitions, object records, instruction terms
and proofs. This is conditional translation validation for these
builds on x86-64. The Windows builds use MinGW-w64 and run under Wine.

## A handler can disappear

There are three different pointers to keep straight.

| In the job or request | Meaning of null |
| --- | --- |
| `w->work` at dispatch | The cancellation marker is a particular non-null function. A null worker here takes the ordinary status path. |
| `w->done` | For a `uv_queue_work` job this must name the local `uv__queue_done`. The loop calls it even when the application supplied no completion. |
| `req->after_work_cb` | Null suppresses the application call. Unregistration still happens first. |

[One source action](../../examples/c/notify/handler.hthr) evaluates the
parsed handler. It requires the authority to step back 88 bytes from
the embedded job on Linux or 136 on Windows. Permission to access
only the embedded job [does not suffice](../../examples/c/notify/eval.hthr).
The request’s owner and application pointer live 24 and 8 bytes
before the job. The count is 32 bytes into the owner. Rereading the
application pointer after the decrement depends on separation of those
fields. All counts here are unsigned. Subtracting one wraps at zero.
An invariant about the number of outstanding requests needs a positive
count on entry to each completion.

The non-null path jumps to the application with the original return
address still on the stack. [The return rule](../../examples/c/notify/route.hthr)
proves that a reply to this tail call is a reply to the loop's indirect
call. There is no extra return instruction to invent. The rule
[protecting the remaining list](../../examples/c/queue/intact.hthr)
needs two links in the sentinel, two links in each pending node and
the worker and completion fields of each remaining job. It never
reads the removed request again. The application can release a
dedicated containing allocation via its own valid pointer.
[The source proof](../../examples/c/notify/rest.hthr) separates this
case from the more general obligation to preserve the remaining list.

## A caller-visible test

Let `n` count work items removed from the detached list. For `n ≤ 1`
the metric adjustment performs no access, even to the pointer to
internal fields. For `2 ≤ n ≤ INT_MAX` it adds `n − 1` to `events`.
Then it reads `current_timeout`. If that value is zero it also adds
`n − 1` to `events_waiting`. Both additions wrap modulo 2⁶⁴.
[Forecast](../../examples/c/metrics/observe.hthr) states the extra
hypothesis for predicting concrete readings. The relevant source
state is the one left by the handlers. [The ABI client](../../examples/c/metrics/caller.hthr)
connects these predictions to actual words in the returned image.

The [stronger observation](../../examples/c/metrics/readback.hthr)
uses an [initialized pair of counters](../../examples/c/metrics/snapshot.hthr)
at loop exit. It predicts **both** words and the timeout for every
permitted batch length. A zero or one element batch leaves the pair
unchanged. A nonzero timeout leaves the second word unchanged even for a
larger batch. The extra initialization assumption belongs to this
observation alone. The [tactic](../../examples/c/tactic/readback.hthr)
computes the prediction and checks the requested numbers.

The [native client](../../examples/c/queue/completions.c) uses two
loops and one worker. After the [ordinary event-loop experiment](c-libuv-queue.md#work-arriving-during-a-callback)
it runs a separate process that calls the installed function directly.
This isolates its changes from the poller's own accounting. The first
handler enqueues and cancels a seventh job. The sixth changes both
counters **and reverses the initial timeout choice**. All seven release
their own allocations. The driver reads the counters with `uv_metrics_info`.

| Last handler leaves (`events`, `waiting`) | Timeout | After six | After the seventh by itself | Empty after reset |
| --- | ---: | --- | --- | --- |
| 41, 9 | −1 | 46, 9 | 46, 9 | 0, 0 |
| 41, 9 | 0 | 46, 14 | 46, 14 | 0, 0 |
| 2⁶⁴ − 3, 2⁶⁴ − 2 | −1 | 2, 2⁶⁴ − 2 | 2, 2⁶⁴ − 2 | 0, 0 |
| 2⁶⁴ − 3, 2⁶⁴ − 2 | 0 | 2, 3 | 2, 3 | 0, 0 |

Every row ran with all 64 cancellation masks on each of 16 links.
That makes **12,288 direct returns** and **28,672 application calls**
in this experiment. Ordinary event delivery exercised another 7,168
application calls. Per batch the control loop also handled two normal
requests and one cancelled request with no application callback. The
client checked the active count on entry to each application, and
tested a null worker at submission separately. It got `UV_EINVAL` before
any registration. All these run counts describe tests.

## What repeated proof edits cost

The [editing experiment](../../examples/c/queue_metrics_clients.py)
changes one theorem about the outer return. It asks for registration,
each of the two outcomes, both in reverse presentation order, the caller's
PC and stack pointer, preserved registers, the account of source actions
and the reading for each counter that is updated. The library stays
open for five rounds.

| Host | Pool | Handler bytes | Instructions | Full work proof | Open (s) | First (s) | Warm median (ms) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Linux GCC | GCC | 33 | 10 | 34,247 | 64.97 | 2.78 | 39.7 |
| Linux GCC | Clang | 23 | 8 | 34,199 | 59.74 | 1.89 | 31.2 |
| Linux Clang | GCC | 33 | 10 | 34,047 | 111.35 | 4.70 | 46.9 |
| Linux Clang | Clang | 23 | 8 | 33,999 | 77.95 | 2.50 | 41.0 |
| Windows GCC | GCC | 48 | 12 | 33,993 | 70.50 | 5.82 | 57.8 |
| Windows GCC | Clang | 32 | 9 | 33,985 | 68.61 | 3.55 | 37.0 |
| Windows Clang | GCC | 48 | 12 | 33,929 | 55.29 | 2.17 | 30.6 |
| Windows Clang | Clang | 32 | 9 | 33,921 | 62.99 | 2.35 | 25.9 |

Handler sizes count whole local symbols, including any padding decoded
in those symbols. The work proof column counts arena entries for both
`uv__work_done` paths together, with an abstract completion service.
Each editor session also opens a stack proof and starts with one
checked buffer. The [editor](../../examples/c/checked_edits.py) times
checking the replacement buffers. These times exclude exporting the
whole library and independently replaying it. Concurrent checks affected
this run, especially startup. Across 320 accepted edits the median was
**35.2 ms**, the 95th percentile **134.6 ms** and the maximum **1.02 s**.
Opening took a median **66.8 s**. The first check took **2.64 s**.

Five failures interrupt each round. Reuse the wrong proof, advance
the stack incorrectly, claim a volatile register survives, use the
other image or predict one extra job. All 200 failed. Only the final
repaired buffer was exported. In each of eight sessions its K1 export
matched a freshly checked and replayed proof byte for byte.

## Check observed readings against the linked proof

The [second editing experiment](../../examples/c/notify_clients.py)
uses the actual local `uv__queue_done` in each image. The driver reads
the raw observations above, checks all 64 masks per starting state
and specializes [the caller's proof](../../examples/c/tactic/readback.hthr)
to the observed numbers. The masks give the same predictions, so each
side needs only nine cases. Four are six-job batches. Four use the
resulting counters as inputs to the singleton. One checks the empty
call after reset. The theorem is conditional on the stated heap,
the application and provider contracts and the batch length.

| Host | Pool | Entries including the client | Open (s) | First (s) | Warm median (ms) |
| --- | --- | ---: | ---: | ---: | ---: |
| Linux GCC | GCC | 34,849 | 51.43 | 2.13 | 34.3 |
| Linux GCC | Clang | 34,801 | 46.29 | 2.13 | 32.3 |
| Linux Clang | GCC | 34,649 | 48.03 | 2.70 | 36.3 |
| Linux Clang | Clang | 34,601 | 54.04 | 2.59 | 36.8 |
| Windows GCC | GCC | 34,603 | 67.27 | 3.24 | 61.6 |
| Windows GCC | Clang | 34,587 | 52.96 | 3.29 | 49.9 |
| Windows Clang | GCC | 34,539 | 62.19 | 2.57 | 55.5 |
| Windows Clang | Clang | 34,523 | 55.20 | 2.43 | 40.4 |

The 18 postconditions per pair ran for three rounds. Across **432**
accepted edits the median was **40.4 ms**, the nearest-rank 95th
percentile **76.3 ms** and the maximum **505 ms**. The median open
and initial check were **53.5 s** and **2.58 s**. Other proofs were
running on the same machine. These numbers describe this run and
give no ranking of the compilers.

We interleaved 12 wrong readings per pair per round, including
off-by-one, wrong timeout and reset errors. All **288** were rejected
by `c_readback`. Each correction succeeded. The eight final exports
matched their separately checked and arena-replayed proofs byte for
byte. The check compares what a caller observed with a prediction of
a conditional theorem. It leaves open whether the native test harness
itself meets every hypothesis of the theorem.

## Checks that connect the layers

The drivers test each boundary independently. A rejected proposal
means an intended proof failed at its own declaration. A timeout or a
missing import counts as an experiment failure.

| Driver | What is deliberately changed | Rejected claims |
| --- | --- | ---: |
| [Outer source](../../examples/c/metrics_source.py) | Threshold, arithmetic, selected counter, spelling, types and layout | 30 |
| [Removal loop](../../examples/c/queue_dequeue.py) | Marker, indirect call, branch, link, register or counter | 128 |
| [Return path](../../examples/c/queue_metrics.py) | Guard, timeout, amount, reload, stack restoration or return | 192 |
| [Handler source](../../examples/c/notify_source.py) | Owner recovery, equality test, call, decrement, union and measurements | 164 |
| [Handler instructions](../../examples/c/notify_links.py) | Displacements, branch, tail jump, return, ABI, binding or entry | 144 |
| [Combined link](../../examples/c/notify_pair.py) | Different object, section index or section placement for either local completion | 48 |

The handler check starts at a local symbol with zero skipped bytes.
The native client is a **different link**. In all 16 comparisons the
local handler's entire byte sequence agreed even though its entry
address moved. That cross-check is possible here because the handler
has no relocations. It says nothing about equality of the bytes of
the surrounding program.

The full linked proofs use arena replay. Each is checked without new
axioms or unfinished slots. Both kernels separately replayed the
11,320-entry argument discharging the internal handler service.
[The earlier release proof](c-libuv-detach.md) explains why full
reference replay is a separate resource question.
