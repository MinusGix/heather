# Prove the compiled removal loop in libuv

The loop in `uv__work_done` repeatedly removes an intrusive list node,
checks for cancellation and calls `w->done(w, err)`. The source,
[detached batch](../../../docs/surveys/c-libuv-detach.md) and the
[compiled loop](../dequeue_assembly.py) share the same function input.

## Read a proof from the middle

1. [`Trace`](trace.hthr) describes execution from the first test to
   the suffix. For every nonempty batch the machine has to reach
   the specified callee. It has to return under the supplied service,
   and each permitted reply must support the rest of the run.
2. [`Sent`](sent.hthr) identifies that callee, both arguments, the
   new heap, a readable return word and the ABI stack alignment. On
   Windows the callee also gets its home area.
3. [`Prepared::effect`](effect.hthr) checks the two writes to the
   queue. [`Reads::effect`](raw.hthr) accounts for reading the
   previous pointer twice. [`Contents::status`](job.hthr) identifies
   the cancellation marker, including the case of a null work pointer.
4. [`Answer`](answer.hthr) records the new image and the application
   action. [`Visit::back`](back.hthr) uses the return PC and reloads
   the head. It never assumes the previous job still exists.
5. [`flatten`](flat.hthr) derives a complete source execution using
   those same events and replies. The result retains the live
   machine state at the end of the loop.

The [counting argument](count.hthr) uses two interpretations of the
machine register. GCC counts up, and Clang keeps one minus the count.
At the C level only a signed `int` increment within range is allowed.
At the machine level the result also records the value the next
instructions can use to adjust metrics.

For a new build, [`Verified`](bind.hthr) states the obligations on
the actual bytes and branch destinations. An [invariant](sent.hthr)
can restrict which address maps, memory and jobs a callback provider
accepts. The [permissions](permit.hthr) allow a callback to free
its current request while the source [rest rule](../queue/visit.hthr)
protects all pending jobs. A client must prove the service contract
for its actual callbacks.
