# Which job does this callback belong to?

In two Windows links the worker starts at the exact address the
**completion** used in the previous executable. Both handler bodies
kept their bytes. Identifying a callee by an address copied from
the other build would therefore give a convincing wrong answer.

The [submission](../post/README.md) sets two function pointers in
the embedded job. Follow a successful enqueue into either local
handler in the **same** image. The scheduler can change unrelated
fields, the allocation map and the active count in between.

## Check one image at a time

Keep the inputs and environment from [the owner build](../README.md#replace-the-enclosing-loop-calculation-in-a-callback).
Run from the root in a fresh directory.

```sh
python3 examples/c/job_links.py target/uv-owner --out target/uv-jobs --controls
```

Open `WindowsClangClang/linked.hthr` at `Job::Observed`.
[The driver](../job_links.py) compares both slot values with the
entries from each linked image, including the object and mapping.
[The proof](bundle.hthr) checks three bodies against one source
input, ABI and relocatable object. Both handler symbols have to be
local and placed at compatible section origins. The published offsets
must name their starts. The actual placement and loading of the object
in a process remain input assumptions.

| Pool compiler and target | `uv_queue_work` | `uv__queue_work` | `uv__queue_done` | Worker and completion in the second build |
| --- | ---: | ---: | ---: | --- |
| GCC Linux | 53 | 4 | 10 | Same addresses |
| Clang Linux | 44 | 3 | 8 | Same addresses |
| GCC Windows | 51 | 6 | 12 | Same addresses |
| Clang Windows | 49 | 4 | 9 | Both 16 bytes later |

Counts include decoded padding. Each row covers two host compilers
and two versions, giving 1,012 instruction positions in 48 symbol
intervals. For example, inspect `pairs.WindowsClangClang.sites` in
`receipt.json`. Before the edit the completion was at 5368727856.
After the edit the worker starts there and completion starts at
5368727872. The 16 Windows and Linux comparisons of corresponding
handler bodies across versions all preserved their bytes.

All eight paired certificates replayed in the arena kernel with zero
axioms. Across both slots in 16 images, all 96 altered claims failed
at their intended proof. For each slot we tried a different object,
a one-byte change of the section origin and the other handler's offset.

To check just the two worker instruction paths in each full certificate
with **both** kernels, build `proof_slice` as below and add `--replay-paths`
to that command in a fresh directory. All eight slices passed here
(52–76 ms arena, 1.85–2.75 s reference). Changing the host compiler
alone preserved the proof bytes in all four comparisons, as in the
[standalone worker checks](../submit/README.md#replay-the-actual-worker-paths-in-both-kernels).
These times exclude elaboration, extraction and the
general machine execution theorem. The full arena run still checks
the mapping, submission, handler entries and completion in each image.

## Use the publication in a proof

Import `examples::c::job::deliver` and the generated `linked` module.
Use `checked.handlers.publish(d)` on the [decision](../post/outcome.hthr)
from the successful path. The snapshot is **before unlock**. The worker
could start while the submitting thread is still returning.

| Point | What the proof supplies | What the caller supplies |
| --- | --- | --- |
| [Lock entry](words.hthr) | Both native pointer words identify the loaded functions even when GCC used one packed store. | The actual lock entry view, with its return address already pushed. |
| [Publication](publish.hthr) | The old queue followed by exactly this node, the installed fields and the two symbol equations. | A checked path to the idle test, including the lock reply. |
| [Work](launch.hthr) | The parsed handler and the decoded tail jump select the original application worker and pass its enclosing request. The application inherits the return address. | Preserve the job's worker and the request's worker. Supply the dispatch from offset 0 and the current access grants. |
| [Completion](deliver.hthr) | Decrement the current count, then return for a null application completion or enter the registered completion with the request and status. | Preserve the request owner, application completion and internal completion. Supply the dispatch from offset 8, the current count, access grants and status. |

At each dispatch, `Delivery` includes the first argument, the raw
pointer read for the target, a live request, permission to recover
the enclosing object and the native representation. The handler's
address must remain stable and its bytes must be loaded. The rule
[`c_target`](../tactic/target.hthr) derives the destination from
these facts. There is no separate premise that the machine reached
the desired symbol.

These are conditional entry proofs. They do not guarantee a worker
will run, describe arbitrary application effects or enforce an order
between the two deliveries. The [pending fields](../submit/pending.hthr)
survive a write clearing the worker, even though the [two fields
needed to launch](../submit/visit.hthr) need no longer hold. The
[publication proof](visit.hthr) and the [source-level worker](../threadpool/join.hthr)
use the same waiting relation. For the distinct
loop-side proof of removal and actual dispatch, see the
[completion path](../notify/README.md).

## From the submitted queue to application code

The [selection proof](selection.hthr) uses the snapshot established
by the submitting instructions as they branch on the idle count.
This is a point **inside** `uv_queue_work`. Another thread can pick
up work before the submitter returns to its caller.

| Step | Given | Derived |
| --- | --- | --- |
| [Connect the two inputs](bound.hthr) | Loaded worker with the same post, queue definitions, globals and measurements as the verified submission | The monitor and the heap interpreter run the same parsed body |
| [Acquire the ready queue](pool_worker.hthr) | Earlier nodes and this request are ordinary, with the critical sections described [here](../threadpool/README.md#when-does-the-published-job-reach-the-head) | The list, private regions and queue layout come from the submitter's lock proof. The callback slots survive each selection. |
| [Read the work pointer](from_queue.hthr) | The final unlock preserves two slots and the current range rules allow both enclosing objects | The loaded worker offers the installed job and internal work pointer. The local handler selects the original request and application callback. |
| [Enter the handler](launch.hthr) | A delivery view, memory image, stable location for that symbol and executable body | The delivered instruction pointer equals the linked entry of `uv__queue_work`. |
| [Execute the handler](../submit/machine.hthr) | The callback slot is readable and the target callable | The linked instructions reach that application callback with the request as first argument. |

The delivery view still supplies the machine state **after** the
pool's indirect call. It requires a call frame and the target word
from the selected job. It does not stipulate that this word is the
address of the linked handler. The source observation and the
instruction proof use the same delivery heap. The selection theorem
alone does not execute the compiled pool loop or application body.

The reference checker ran out of fuel at 120 million steps on the
first specialization. Referring directly to the fields of the one
publication record kept it from repeatedly expanding the full
submitter calculation. With lock schedules included, a 12,557-entry
extraction passed at 50 million steps per declaration in 3.93 s
reference and 300 ms arena. The full imports passed in the arena.

### Check the combined input on all eight links

Build `proof_slice` as below and use a fresh output directory.

```sh
python3 examples/c/job_paths.py target/uv-owner --out target/uv-paths --controls --replay-paths
```

[The driver](../job_paths.py) reads both preprocessed units per
compiler profile. It verifies that the measured layouts and the
selected source ranges agree across the replacement. The [combined
module](../job_paths_assembly.py) binds each worker to the submission
in the same unit. Each row below covers **both** images.

| OS | Host | Pool | Full arena entries | Extracted entries | Arena ms | Reference s |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| Linux | GCC | GCC | 35,968 | 12,999 | 504 | 7.88 |
| Linux | GCC | Clang | 35,912 | 12,999 | 546 | 9.16 |
| Linux | Clang | GCC | 35,968 | 12,999 | 1,071 | 7.17 |
| Linux | Clang | Clang | 35,912 | 12,999 | 740 | 9.02 |
| Windows | GCC | GCC | 35,990 | 13,003 | 437 | 9.70 |
| Windows | GCC | Clang | 35,920 | 12,999 | 409 | 5.05 |
| Windows | Clang | GCC | 35,990 | 13,003 | 364 | 6.29 |
| Windows | Clang | Clang | 35,920 | 12,999 | 367 | 5.27 |

The timing columns cover just replay of the extraction under concurrent
load. It includes the [work jump](../tactic/jump.hthr) and
[both completion exits](../tactic/notify.hthr) in the original and edited
images. It also checks the general selection,
schedule, post identity, pointer and queue theorems. The full
arena check additionally covers the source parses, object checks
and per-image connections. Every check here used zero axioms.

All 48 changes failed at the intended claim. One control adds a
space to the end of `post`. The proof for `worker` alone still
passes, as [`other_post`](bound.hthr) establishes for any replacement
of those bytes. The requirement that the two proofs use the same
input rejects this substitution. The other two checks per image
select the opposite ABI and substitute the empty test for the
tail insertion helper.

## Replay just the handoff

The shared proof uses the checked handlers through their contracts.
To measure the cost of composing them independently of the raw
certificates, use the [theorem extractor](../README.md#replay-one-named-theorem).

```sh
cargo build --release -p heather-k1-modules --example proof_slice
h=target/release/heather
src=examples/c/job/deliver.hthr
"$h" check --root . --cache target/k1-cache --wire-out target/job.k1 --json "$src"
target/release/examples/proof_slice "$src" target/job.k1 target/job-proof \
  C::Object::Job::Handlers::publish C::Object::Job::Handlers::stored \
  C::Object::Job::Publication::worker_entry C::Object::Job::Publication::completion_entry \
  C::Object::Job::Publication::launch C::Object::Job::Publication::deliver c_target
"$h" replay --arena --json --fuel 140000000 target/job-proof/proof.k1
"$h" replay --json --fuel 140000000 target/job-proof/proof.k1
```

Here the 12,047 entries replayed in 338 ms in the arena kernel and
1.14 s in the reference kernel. This excludes elaboration, extraction
and per-build checks. An equivalent proof that opened an entire
publication to read two fields hit the reference checker's fuel
limit. Using the two original equations directly fixed this case.
