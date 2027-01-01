# Prove the compiled removal loop in libuv

The loop in `uv__work_done` repeatedly removes an intrusive list node,
checks for cancellation and calls `w->done(w, err)`. The source,
[detached batch](../../../docs/surveys/c-libuv-detach.md) and the
[compiled loop](../dequeue_assembly.py) share the same function input.

## Check a pair

Start with the [queue build and unlock checks](../queue/README.md#check-the-instructions-between-lock-and-unlock).
Use the same `uv-owner` directory and a fresh output directory. The
proof queries cover all eight host and thread-pool compiler pairs.

```sh
python3 examples/c/queue_dequeue.py target/uv-detach target/uv-owner \
  --out target/uv-loops --controls
```

Read `LinuxGccGcc/dequeue.hthr` for an example. The two Linux policies
can be different. `checked` joins the registration and release proof
to both loop paths. `loops` applies [`Linked::agreement`](client.hthr).
Each client gets the route to the actual unlock reply, a machine
trace of the calls from there, and a final machine state related to
both C runs. They share a sequence of events. Callback effects on
the rest of memory may differ between runs.

The service contracts and the notification handoff are hypotheses.
The theorem stops at the suffix after the loop, before the optional
metrics updates. For a different compiler or register allocation,
extend [the proposer](../dequeue_assembly.py) and recheck the code
against the instruction decoder and the object symbol tables.

## Change the client

Build [proof_edit](../tactic/README.md#edit-a-proof), then use
the linked proof above. This command takes a fresh output directory.

```sh
python3 examples/c/queue_loop_clients.py target/uv-loops \
  --out target/uv-loop-clients --rounds 5
```

The [driver](../queue_loop_clients.py) checks seven different claims
under one theorem name. For example, it switches from reaching unlock
in both versions to describing all calls in the replacement. Three
mistakes interrupt every round. The editor must reject using the
other link's proof, starting the counter at one and starting at
registration instead of callback entry. Each edit immediately
following an error is its repair.

The receipt separates opening the imports, the first accepted check,
the seven sets of edit times and the rejection counts. An independent
session exports the final client after a rejected buffer. Its bytes
must match the complete proof from a separate fresh check and arena
replay. No rejected buffer can produce a file.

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

[Continue through return](../notify/README.md) to provide the linked
`uv__queue_done` service and discharge the counter and stack obligations.
