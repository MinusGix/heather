# What changes if we detach the queue first?

[libuv at 1cfa32f](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/queue.h)
splits a circular list at the first node. The [work callback](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/threadpool.c#L319-L357)
does this under the queue mutex and processes the detached list after
unlocking. The old head is embedded in the loop. The new head is a
local variable with **uninitialized fields**.

The [proposed replacement](../../examples/c/queue/client.c) changes only
the nonempty path. These are the five statements, in source order.

| ID | Statement | Why the order can matter |
| --- | --- | --- |
| 0 | `n->next = h->next;` | Save the first element before clearing the old head. |
| 1 | `n->prev = h->prev;` | Save the last element before clearing the old head. |
| 2 | `uv__queue_init(h);` | Clearing the head destroys both old links. |
| 3 | `n->next->prev = n;` | Use the first element saved by 0. |
| 4 | `n->prev->next = n;` | Use the last element saved by 1. |

**The replacement works on every valid ring.** That includes a
singleton, where `first == last`. Their two repaired fields are eight
bytes apart. Requiring all pointer arguments to differ would rule out
precisely the case that distinguishes another tempting edit.

## What the proof covers

[The producer](../../examples/c/queue_proof.py) selects the complete
expanded record, ten inline definitions and three callers. The selected
bytes agree across four builds. In Heather, [the reader](../../examples/c/links/parser.hthr)
resolves parameters, member offsets and previous definitions. It checks
call arity, result kinds and the distinction between a const object and
a pointer stored in that object. The programs used by the proofs are
[projections of that parse](../../examples/c/queue/interface.hthr).
Eight single changes to C bodies still parsed and failed their original
contracts.

| Claim | Evidence | Assumptions and limits |
| --- | --- | --- |
| A successful symbolic run is a real run of the pointer interpreter | [Simulation](../../examples/c/links/simulation.hthr) · [instance](../../examples/c/links/verified.hthr) | Input records and fields must satisfy [explicit facts](../../examples/c/links/facts.hthr). Unknown aliases block a proof when a later read depends on them. |
| A function changes only the stated bytes | [Postcondition](../../examples/c/links/post.hthr) · [local contracts](../../examples/c/queue/operations.hthr) | Every field in a summary has a value. Outside those fields every byte, even an unknown byte or an individual pointer fragment, is preserved. |
| An edit preserves the final heap | [Comparison](../../examples/c/links/cover.hthr) | Check the union of both write sets with a common initial heap. Both runs must finish. The argument assumes exclusive access to the nonvolatile fields during the call. Intermediate states may differ. |
| The old head is empty and the new list has exactly the old order | [Ring](../../examples/c/queue/ring.hthr) · [move](../../examples/c/queue/movement.hthr) | The nodes are distinct from each other and the two heads. The new head is fresh and writable. No initial link values are required for it. |
| The proof transfers to `detach_first` | [Replace](../../examples/c/queue/edits.hthr) · [frame transport](../../examples/c/links/adapt.hthr) | A pair of local comparisons suffices for every length. The proof only needs pointwise equality of heaps. |
| Testing `h->next == h->prev` gives equivalent behavior **iff the length differs from one** | [Exact condition](../../examples/c/queue/edits.hthr) · [live example](../../examples/c/queue/witness.hthr) | For a singleton the new empty test is true. The destination points at itself instead of the element. |
| Removing the first node preserves the remaining order | [Peel](../../examples/c/queue/peel.hthr) · [take](../../examples/c/queue/take.hthr) | A single element has the old sentinel as both neighbors. Removal leaves that element's fields intact until application code runs. |
| A completed traversal visits each item once and in order | [Loop](../../examples/c/queue/drain.hthr) · [proof](../../examples/c/queue/order.hthr) | Application code may change the heap and lifetimes. It must preserve the remaining ring and the chosen client invariant. For returning callbacks a traversal from count zero can complete exactly up to `INT_MAX`. This is a rule for the loop pattern. |

In particular the real empty test needs only `h->next`. On the
[partial heap](../../examples/c/queue/witness.hthr), `h->next == h`
and the eight fragments of `h->prev` are absent. The real move
initializes the destination. The alternative test attempts to read
the missing field at byte 8. This example deliberately lies outside
the ring invariant. It separates a missing read precondition from
the wrong answer on a **fully initialized** singleton.

The target is a small sequential fragment with non-null record names,
pure pointer paths, equality, stores, branches, and acyclic calls.
The concrete memory also distinguishes null, stale, torn and missing
pointer loads. The symbolic checker can refuse a defined program.
It treats distinct names as possible aliases unless the caller supplies
separation. The record profile assumes disjoint, live, typed subobjects
and two aligned eight-byte pointer fields. Extraction, preprocessing,
configuration, object lifetime and the compiler's layout probe are part
of the input boundary. There is no general concurrent C semantics here.

## All 120 orders

[Each row](c-queue-edits.csv) names a permutation of the five statements
above and the hash of the corresponding expanded function. Python
proposes a classification. Heather [reads each edit](../../examples/c/queue_schedules.py)
and proves its positive or negative claim. In the negative direction the
[concrete singleton computation](../../examples/c/queue/orders.hthr)
contradicts a necessary consequence of universal equivalence.
A failed symbolic search gives no counterexample.

| Class | Orders | Checked claim | Executions per compiler and OS |
| --- | ---: | --- | ---: |
| `same` | 16 | Equivalent on every valid ring, with identical final heap | 219,200 agree |
| `early` | 90 | On the singleton, a read needs uninitialized fragments of one of the destination fields | None |
| `wrong` | 14 | The singleton returns with an incorrect destination link | 14 empty cases agree and 191,786 nonempty cases differ |

All four builds compiled all 120 functions. The [native driver](../../examples/c/queue_orders.py)
invoked only the 30 orders with initialized reads, using every ordered
subset of seven distinct nodes. Each order saw 13,700 cases including
the empty list. Across the four builds that is **1,644,000 comparisons**.
The driver reads known nodes and compares their links directly. It
does not follow a potentially incorrect output link. Counts describe
the tests, separate from the source proofs over arbitrary lengths.

A [separate run](../../examples/c/queue_inputs.py) compared the original,
the proposed edit and the changed test. It also exercised 82,201 splits
and rejoins and 82,201 removals per build. The changed test failed on
the seven singleton choices in each build, exactly 28 disagreements
among 54,800 inputs. Both experiments used x86-64 GCC and Clang at
`-O3 -std=gnu11 -fno-strict-aliasing`, Linux and MinGW-w64 under Wine.
A run on a native MSVC toolchain remains open.

## Which calls can the callback make?

We now read the [actual function through its removal loop](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/threadpool.c#L319-L344).
The [reader](../../examples/c/queue/callback.hthr) checks the selected
owner expression and the following statements together. It stops before
the metrics code. The inputs include the expanded work record, queue
library, cancellation code and layout probe. The two owner expressions
are pointer subtraction from the embedded handle and a load of the
registered loop pointer.

| Stage | Checked result | What the caller supplies |
| --- | --- | --- |
| Find the loop and lock it | [Replacement](../../examples/c/queue/replace.hthr) preserves the set of possible triples of locked state, final state and trace, even for nondeterministic services. | A registered handle in its live enclosing object and the same services for both versions. The lock can change the initial queue. |
| Detach the batch | [Run](../../examples/c/queue/resume.hthr) uses the move proof on the queue **after** lock acquisition. [A field rule](../../examples/c/tactic/keep_field.hthr) keeps the work and completion pointer fragments intact. | The acquired queue is well formed. The local sentinel is fresh. Job fields are separated from the records being relinked. |
| Release the mutex | [Publication](../../examples/c/queue/resume.hthr) lets the shared queue change as soon as we unlock. | The private ring and pending jobs survive the release. |
| Recover a job and call its completion | [Fetch](../../examples/c/queue/job.hthr) uses the enclosing range to step back 24 bytes. [Dispatch](../../examples/c/queue/visit.hthr) selects the actual function, job and status. | A callable completion pointer and a readable work pointer. A null worker is valid. An absent worker field is a failed read. |
| Drain the batch | [Order and completion](../../examples/c/queue/result.hthr) predict the emitted events from the acquired list and bound the signed counter. | A completed trace needs preservation of the pending suffix. Existence additionally needs returning services and at most `INT_MAX` jobs. |
| Free each request | [Disposal](../../examples/c/queue/dispose.hthr) revokes the permissions for exactly the called allocations. All other allocations retain their original state. | This instance gives each job a separate allocation. The general trace rule also permits clients that keep a job. |

The [two-job instance](../../examples/c/queue/sample_test.hthr) checks
existence as well as uniqueness of the trace. The first call reports
cancellation and the second reports success. The jobs have different
completion functions and both lose their allocations. The witness rules
out a vacuous equivalence of two programs with no complete run. The
generated inputs cover both versions in eight pairs of builds. The
arena replayed 6,878 entries for the sites and 7,200 with the instance.
The reference kernel also replayed the 1,259-entry sample argument.
17 changes to the input code and five to the layout failed their checks.
[Run the experiment](../../examples/c/queue/README.md#follow-a-registered-callback).

The proof concerns the selected sequential source and supplied service
relations. A call event records entry to the application service. It
does not verify every possible implementation of that service.

## From pointer fields to machine stores

[The schedule rule](../../examples/c/tactic/link_schedule.hthr) reuses
the final field values proved by symbolic execution. Given a map from
live objects to addresses and an initial representation, it checks a
candidate ordering of pointer stores against the source effect. Both
directions matter. We need every required assignment and must justify
every extra store. Repeating the same assignment is harmless here.

For an empty ring [the result](../../examples/c/detach/bridge.hthr)
uses two word stores. For a nonempty ring it uses six. One delicate
load reads `first->prev` after writing `last->next`. Those two nodes
can coincide. [The load proof](../../examples/c/detach/loads.hthr)
works on either side of the write to `n->next` and keeps the singleton
case. Both kernels replayed the 878-entry argument. The
[instruction and provider checks](c-libuv-detach.md) also take the
registered callback through those stores and the unlock reply, to
the first test of the detached queue, in all 16 links.

[The follow-up](c-libuv-return.md) checks the machine loop from
there through the metric updates and the actual return. A second
proof opens the internal `uv__queue_done` handler, including the
case where the application supplied a null callback.

## Work arriving during a callback

The [client](../../examples/c/queue/completions.c) uses `uv_queue_work`
and `uv_cancel`. A single worker processes uncancelled jobs in submission
order. We cancel a chosen subset in reverse order before that worker can
start. The client reads every link in the shared queue and checks that
the cancelled jobs precede completed jobs in the resulting batch. It
then verifies the identities, order, execution counts, status values and
work pointers seen during dispatch.

The first callback adds a seventh job and cancels it immediately. The
next five still see that job alone on the shared queue. Only the seventh
callback sees the queue empty again. Each callback frees its own request.
Each of the 16 links tried every subset of six jobs.

| x86-64 target | Host × threadpool × owner choice | Batches | Status 0 | Cancelled | Error value |
| --- | ---: | ---: | ---: | ---: | ---: |
| Linux | 2 × 2 × 2 | 512 | 1,536 | 2,048 | −125 |
| MinGW-w64 under Wine | 2 × 2 × 2 | 512 | 1,536 | 2,048 | −4081 |

These are **7,168 application callbacks**, excluding the two control
requests per batch. The [driver](../../examples/c/queue_completions.py)
relinks the original objects with this main. The experiment exercises
one controlled schedule. It explains why the traversal proof has a
condition on the remaining detached queue and allows the shared queue
to change. It supplies no general guarantee about worker interleavings.
[Reproduce](../../examples/c/queue/README.md#enqueue-from-a-completion-callback).

## Reuse the parsed library

The [proposal generator](../../examples/c/link_proposal.py) uses Clang's
resolved declaration identities to produce ordinary Heather data. Its
Linux and Windows proposals must agree. The saved module proves the
independent reader returns exactly that value and transports the original
contracts. Tests change a field path, split argument, qualifier or member
order. All four stale proposals were rejected. The changed function
still goes through Heather's reader on every edit.

| Measurement | Direct | Saved library |
| --- | ---: | ---: |
| Median for 16 correct edits | 1,443 ms | 119 ms |
| Median for 90 uninitialized reads | 1,146 ms | 102 ms |
| Median for 14 changed results | 1,195 ms | 107 ms |
| Median across 120 distinct edits | 1,167 ms | 104 ms |
| 95th percentile, nearest rank | 1,968 ms | 161 ms |
| Maximum | 2,766 ms | 391 ms |
| One-time session startup | 8.09 s | 5.62 s |
| Complete arena replay | 6,612 entries | 6,631 entries |

Each timing covers checking one changed proof buffer after imports are
open. Both paths used [the same edit client](../../crates/k1-modules/examples/proof_edit.rs).
The values exclude the initial Clang run, proof generation, file I/O and
export. Each run checked the same 120 expanded edits once, in the same
order, on a shared machine under varying load. The speedup is a workload
measurement. Both full replays completed with zero axioms. The smaller
reference kernel separately replayed 441 entries for symbolic execution,
480 for postconditions, 375 for the ring comparison, 281 for concrete
heaps, 418 for the counterexample rule and 404 for traversal. These
overlapping slices exclude the full expanded-input computations.

[Reproduction commands](../../examples/c/queue/README.md) ·
[Feature table](c-features.md) · [Tactic guide](../../examples/c/tactic/README.md)
