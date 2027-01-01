# From uv_queue_work to a registered completion

Can we show where a work item's callback came from, using the C that
installed it? The [input](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/threadpool.c#L276-L395)
contains two distinct pairs of function pointers. The application passes
`work_cb` and `after_work_cb`. The thread pool stores its own
`uv__queue_work` and `uv__queue_done` inside the embedded job. Calling
one of the second pair with the enclosing request would pass the wrong
pointer.

## Run the source check

Follow the [owner build](../README.md#replace-the-enclosing-loop-calculation-in-a-callback)
and keep its trusted build directory, compiler environment and inputs.
From the Heather root, use a fresh output directory.

```sh
python3 examples/c/submit_source.py target/uv-owner --out target/uv-submit --controls
```

Open `target/uv-submit/submit.hthr`. Each of its four namespaces has the
actual expanded declarations and four definitions. Try reading `start`,
`null_worker`, `publish_job` and `application` before the byte strings.
The [driver](../submit_inputs.py) measures both the original and edited
thread pool with each compiler. It shares the [request header](../notify/layout.hthr)
with the completion. It checks that the edit to the enclosing work loop
leaves all four inputs and all measurements the same. The ordinary object
is never replaced by the layout probe.

| Measurement on x86-64 | Linux | Windows |
| --- | ---: | ---: |
| `sizeof(uv_work_t)` | 128 | 176 |
| `UV_EINVAL`, signed `int` | −22 | −4071 |
| `type` offset and `UV_WORK` value | 8 and 7 | 8 and 7 |
| Extra eight-byte clear | absent | `u.io.overlapped.Internal` at 64 |
| `active_reqs.count` in `uv_loop_t` | 32 | 32 |
| `loop`, `work_cb`, `after_work_cb` | 64, 72, 80 | 112, 120, 128 |
| Embedded `work_req` | 88 | 136 |
| Node `work_req.wq` | 112 | 160 |

The [reader](read.hthr) binds the formal parameters. It parses the
null guard, nested `do … while (0)` statements, assignments, the
arguments at both calls and each return. The [enum reader](layout.hthr)
computes the work tag and CPU kind by position. It reads the selected
negative error enumerator and compares the constants with the probe.
[Assignment resolution](../writes/README.md) records the typed field,
value source and order. The [proposed effect](program.hthr) is accepted
only if it matches this result. The preprocessor, selection of input
ranges, compiler measurements and consistency of the wider translation
unit remain outside the theorem. Windows here uses MinGW-w64, with both
GCC and Clang targeting the GNU environment.

## What survives each boundary?

| Point | Derived | Required from the caller or environment |
| --- | --- | --- |
| Null worker | [Exit](eval.hthr) with `UV_EINVAL` and the original heap. Even null loop and request arguments need no access. | The selected program parses. |
| On entry to `uv_once` | [Trace](stores.hthr) through type assignment, Windows clear if present, count increment and three request pointer assignments. | Writable, appropriately typed objects. The count is initialized and separate from the request. The two can inhabit one allocation. |
| On entry to `post` | [Trace](history.hthr) through the three embedded job stores. The argument is its queue node and the kind is CPU. | A returning initialization service. Only 24 request bytes containing three pointers need to survive. Recheck the request in the new allocation map. |
| On a worker call | [Application entry](worker.hthr) takes the enclosing request and reads the mandatory worker. | An authorized enclosing byte range, a readable slot and the stored pointer at the time of the call. A grant confined to the embedded job fails. |
| While pending | [Three slots](pending.hthr) identify the owner, application completion and internal completion. Replacing the internal worker by a cancellation marker or by null preserves all three. | Keep these slots through intervening effects. For queue link operations, separation from the writable node fields suffices. |
| At a compiled removal | [Arrival](arrival.hthr) proves the link changes preserve the slots and count. [Registration](register.hthr) identifies the job from the node and the target from the actual load. | Delivery of the submitted node, the preservation facts before unlinking, current type and access permissions, the current count and the function's address in this image. |
| Through the caller’s return | Feed `Arrival::job` into [the compiled loop](../notify/service.hthr). The [application contract](../notify/reply.hthr) is invoked only if its pointer is present. | Code and stack placement, permissions, preserved invariants and application behavior. See [the caller result](../../../docs/surveys/c-libuv-return.md). |

A request may already be running when the submitting thread returns.
The proof makes no assumption that the active count remained fixed
during that interval. Addition and subtraction are unsigned and wrap.
Showing that an overflowing count is unreachable would need a separate
invariant. No theorem here forces a worker to run, guarantees fairness or
supplies the implementation of initialization or scheduling.

## What the negative checks test

For each compiler and platform, 19 changes target the public function,
10 the internal submission, five the worker, four the enums and 15 the
extra layout measurements. The [controls](../submit_source.py) demand a
failure at every designated theorem. In the four builds all 212 failed,
including a duplicated store, exchanging two function pointers, losing the
Windows clear, moving the callback slot and changing the queue member.
An equivalent extra store can still change an **ordered trace**. A
separate equivalence argument could accept that change.
