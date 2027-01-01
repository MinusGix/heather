# Check a work request through the caller's return

Start from the [queue and provider inputs](../queue/README.md#check-the-instructions-between-lock-and-unlock).
Use the same libuv source and compiler environment. Keep all three input
directories together with the referenced objects, images and linker
maps. Use trusted builds and new output directories from the Heather root.

## Choose the boundary

The [result and limitations](../../../docs/surveys/c-libuv-return.md)
explain what to look for. The direct checks can be run independently.

| What to establish | Driver | Final declaration or artifact |
| --- | --- | --- |
| Both complete outer functions parse, and the edit preserves their behavior | [metrics_source](../metrics_source.py) | `complete.hthr`, including a concrete two-job example |
| The local completion, its request layout and the active counter | [notify_source](../notify_source.py) | `notify.hthr` for four platform and compiler builds |
| The local completion alone, in each executable | [notify_links](../notify_links.py) | `linked.hthr`, `Before::verified` and `After::verified` |
| Both outer functions with an application-supplied job service | [queue_metrics](../queue_metrics.py) | `complete.hthr`, `callback` |
| Both outer functions with the actual internal request handler | [notify_pair](../notify_pair.py) | `combined.hthr`, `callback` |

For just the combined check, run this command. Add
`--executions target/uv-completions` to compare the local symbols
in the [execution experiment](../queue/README.md#enqueue-from-a-completion-callback).
The driver independently reads the two images. It checks object identity,
the symbol in its own map and the handler bytes. The addresses can differ.

```sh
python3 examples/c/notify_pair.py target/uv-queues target/uv-owner target/uv-locks \
  --out target/uv-notify-pair --controls
```

To inspect a smaller part or exercise the finer-grained negative controls,
run any of the following. Input and output directories here are independent
of `uv-notify-pair`.

```sh
python3 examples/c/metrics_source.py target/uv-queues target/uv-owner \
  --out target/uv-metrics-source --controls
python3 examples/c/notify_source.py target/uv-owner \
  --out target/uv-notify-source --controls
python3 examples/c/notify_links.py target/uv-owner \
  --out target/uv-notify-links --controls
python3 examples/c/queue_metrics.py target/uv-queues target/uv-owner target/uv-locks \
  --out target/uv-return --controls
```

## Read the combined proof

Open `WindowsGccClang/combined.hthr`. This is a Windows GCC host
linked to a Clang thread pool. The Linux variants additionally take
a policy for each provider. Work backwards from `callback`.

1. [`Pair::agreement`](client.hthr) supplies the request service for
   both [framed clients](../metrics/frame.hthr). Each has its own stack
   and address map. Each result satisfies both C definitions.
2. The outer proof in `complete.hthr` uses [the compiled loop](../dequeue/README.md)
   and the counter and epilogue proofs in `tail.hthr`. For `n ≤ 1` the
   [counter rule](../metrics/eval.hthr) needs no memory access.
3. In `combined.hthr`, `by c_same_section` checks that the completion
   and the outer loop belong to the same object and the same text
   section at the same placement. `entry` expresses the local PC in
   terms of the caller's section and the local symbol offset.
4. [`Installed::handlers`](service.hthr) turns a batch of registered
   requests into the job service required by the outer loop. Each
   [visit](binding.hthr) starts at the actual target of the indirect
   call, after unlinking the current node.
5. The [two replies](reply.hthr) differ. A null handler needs an invariant
   and permission to continue. Otherwise [`Entered`](entered.hthr) gives
   the machine state **after** the decrement. Prove the application
   returns from there. Its return counts as the reply to the outer loop.
6. If the application frees its request, try [`discarding`](rest.hthr)
   with [dedicated allocations](../queue/release.hthr). Arbitrary moves,
   aliased fields or more complicated callbacks need their own proof
   about the rest of the list.

## Edit only a caller's proof

Build [proof_edit](../tactic/README.md#edit-a-proof) and keep the
`uv-return` output above. Then run the following.

```sh
python3 examples/c/queue_metrics_clients.py target/uv-return \
  --out target/uv-return-clients --rounds 5
```

See `LinuxGccClang/frame.hthr` for the stack derivation and `client.hthr`
for the final postcondition. The [driver](../queue_metrics_clients.py)
alternates eight different theorems with five intentional errors.
[`checked_edits.py`](../checked_edits.py) checks the error class, the
request numbers, the count of accepted entries, recovery immediately
after a failure and the exact bytes of the final export. Open and
first-check costs are reported separately from the timed edits.

## Check the numbers from a real run

First run [the native client](../queue/README.md#enqueue-from-a-completion-callback).
Keep its raw output. Generate a combined proof **with** `--executions`
so that the local handler is checked against the same measurement link.

```sh
python3 examples/c/notify_pair.py target/uv-queues target/uv-owner target/uv-locks \
  --executions target/uv-completions --out target/uv-observed-pair --controls
python3 examples/c/notify_clients.py target/uv-observed-pair target/uv-completions \
  --out target/uv-observed-clients --rounds 3
```

In each directory `client.hthr` contains the last repaired proof.
The [driver](../notify_clients.py) uses all cancellation masks,
checks that their readings agree and tries 18 postconditions and
12 intentional errors per round. See the [results and assumptions](../../../docs/surveys/c-libuv-return.md#check-observed-readings-against-the-linked-proof).
