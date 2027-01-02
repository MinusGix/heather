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

## Check the whole uv__work_submit definition

Add `--replay` to the source command above. This selects `inner` for
each of the four expanded compiler inputs. Each theorem gives the
result of `ByteText::read(enqueue, source.enqueue)`, including both
callback declarators, the `uv_once` call, every intervening assignment,
the `post` call and the final brace. The ordinary [parser](read.hthr)
checks the argument order. The resolved program sets the loop pointer
at byte 16, the work callback at byte 0 and the completion callback
at byte 8 in that order.

The [proposal](../assignments.py) suggests names and the statement
boundaries. [The declarator rules](declarator.hthr) allow the same
parameter name in different callback scopes. [The block rule](../writes/call_next.hthr)
proves why parsing assignments stops just before `post`. Its name is
a valid start for a selector, but the next token is `(`. The parser
must rewind that name before consuming the full call. The [whole
function proof](enqueue_proof.hthr) then checks the same program
used by the submission proof.

The loader checks the eight parameter spellings with
[c_enqueue_names](../tactic/submit.hthr). The proof then
[selects each name by position](enqueued.hthr) from that checked list.
Expanding the identifier test in the open proofs cost more than 250
million reference steps apiece for `work_param`, `done_param` and
`Parameters::read`. The new proofs took 2,470, 5,796 and 10,451,721
respectively. Extracting a name takes a further 2,169 steps to prove
once. The generated proof uses the [numeric byte rule](../tactic/scan_codes.hthr)
for the same input.

| Check | Inputs | Entries | Arena | Reference |
| --- | --- | ---: | ---: | ---: |
| Expanded `uv__work_submit` | One Linux Clang definition | 716 | 145 ms | 3.81 s |
| Same goal with different parameter names and grouping | [Independent input](../assignment_checks.py) | 716 | 98 ms | 2.70 s |
| Four `inner` theorems together | Linux and Windows, GCC and Clang | 827 | 210 ms | 7.48 s |
| Those four plus five alternatives and the replacement rules | All six orders | 1,537 | 187 ms | 15.62 s |

For a single extracted **definition**, use a file containing just that
function, after preprocessing.

```sh
python3 examples/c/assignments.py enqueue.c --libuv-submit --out target/c-enqueue
```

These are individual runs of the selected proofs under concurrent
load, with 40 million steps per declaration for the reference replay.
They include lexing, grammar and field resolution. They do not execute
either external call. The full source check above replayed 7,907 entries
in arena and rejected 212 altered claims. The order check replayed
25,773 entries in arena and rejected 24 changes to the result. The
separate generated-input tests also rejected eight changed definitions,
including an altered queue address, a duplicate callback parameter
and an interchange of two stores. Even disjoint writes in the reverse
order would need a proof of equivalence to this ordered plan.

## Replace the stores between calls

An [edit](edit.hthr) has two obligations. Read the **whole new definition**
of `uv__work_submit` from its bytes, then prove [equivalence](../writes/replacing.hthr)
of its assignments in every environment. The second goal can use
[`c_reorder`](../tactic/reorder.hthr). Both obligations apply to the same
instruction list. A proof about an independently supplied replacement
list would miss errors in the source.

| Observation | What the theorem preserves | What the caller supplies |
| --- | --- | --- |
| [Enter](edit.hthr) | Failure, early return or the same `uv_once` with only its continuation changed | Verified original, any arguments and heap |
| [Resume](order.hthr) | Both fail or both call `post` with the same node, kind and contents at **every** address | Same new allocation map and pointwise equal heaps, even if no longer writable |
| [Publish](replaced.hthr) | Count increment, initializer arguments, reply and all six pointer slots | Successful original history and a reply from the chosen service |
| [Dispatch](replaced.hthr) | Application worker and original request | Live request, protected 24-byte prefix and permission to recover the enclosing request |
| [Represent](stability.hthr) | Exactly the same machine memories represent either source heap at `post` | Original allocation layout and a candidate byte memory |

These are ordinary nonvolatile stores with no intervening event. The
model gives another thread no observation between stores. This rule
cannot justify racing accesses or moving an operation through a call.
The representation theorem can reuse a postcondition for existing
machine code. Recompiling the edit calls for a separate code check.

## Check all six orders

From the [same owner builds](#run-the-source-check), run

```sh
python3 examples/c/submit_edits.py target/uv-owner --out target/uv-orders --controls --replay
```

Look at `order_210` in `orders.hthr`. Starting with `loop`, `work` and
`done` numbered 0, 1 and 2, this edit writes `done` first and `loop` last.
Read `parsed`, `same`, `checked` and `windows_clang_order_210` in order.
The first checks the entire changed function. The second compares its
actions with the original actions, for every choice of pointer values.
The third combines those proofs. The last applies the edit to the real
entry point, including its null-callback path.

All four compiler inputs agree byte for byte on the 355-byte helper.
There are **five** new proofs to share. Each of the four namespaces
also checks the original helper. With `--controls` the driver drops
each store or sets its pointer to null. Parsing and field resolution
must still succeed. All six comparisons failed at `c_reorder` on each
input. These 24 expected refusals cover six distinct changes.

The driver also replaces just this definition in each original expanded
translation unit, then runs the saved `-O3` compile command. Each count
below is out of five replacements. It compares the raw symbol interval
with its original counterpart in the same compiler build.

| Compiler and target | Unchanged `uv__work_submit` | Unchanged `uv_queue_work` |
| --- | ---: | ---: |
| GCC, Linux | 0 | 5 |
| GCC, Windows | 2 | 5 |
| Clang, Linux | 0 | 0 |
| Clang, Windows | 0 | 0 |

GCC used a packed store for the two callbacks inside `uv_queue_work`
in every case. Clang used separate stores in the order written. The two
Windows GCC matches in the helper were `021` and `201`. The comparison
includes any padding inside a COFF interval and excludes relocation
records. Byte equality alone cannot establish which functions the
stored pointers will call.

The initial run checked 25,555 entries in arena. The selected proof
in both kernels covered 1,436 entries, including the four original
helper parses, the five edit proofs and the generic replacement,
application and memory theorems. The complete header and public entry
parses are only in the larger arena check. All figures are for these
specific inputs and toolchains.

### Inspect every linked order

Using the same owner directory and [audit inventories](../threadpool/README.md),
run the following after `submit_edits.py`.

```sh
python3 examples/c/submit_relink.py "$LIBUV" target/uv-owner \
  target/uv-orders target/uv-linux --windows target/uv-win \
  --sysroot /usr/x86_64-w64-mingw32 --out target/uv-order-links
```

The [driver](../submit_relink.py) reconstructs every edited translation
unit, checks the proposed proof and wire against the source receipt,
then links each pool object with both hosts on its platform. The
other objects come from the matching host inventory. The original
eight links are controls. No executable is run at this stage.

| Pool object | Hosts per target | New links | Identical `uv_queue_work` bytes after linking |
| --- | ---: | ---: | ---: |
| Linux GCC | 2 | 10 | 10 |
| Windows GCC | 2 | 10 | 10 |
| Linux Clang | 2 | 10 | 0 |
| Windows Clang | 2 | 10 | 0 |

Here `LinuxGccClang` means GCC supplied the Linux host and Clang
supplied the thread pool. Open `linux/gcc/clang-order_210.json`
to inspect the final displacements and the relocation fields in
the object that produced them. The comparison covers just the
public entry. Even the matches leave open the meaning of an
indirect reference through constant data.

### Check each replacement all the way to return

Use the source and link results above. From the Heather root run

```sh
python3 examples/c/order_links.py target/uv-owner target/uv-orders \
  target/uv-order-links --out target/uv-order-proofs --controls
```

Open `LinuxGccClang/linked.hthr` in the output. At the end of
`order_210`, `certificate` combines the proofs for that exact entry,
both exits and the changed source. Follow `decision` for the null check,
initialization, job writes and insertion. Follow `exit` for the optional
signal, unlock and return. In `post.hthr`, `order_210::checked` proves
that the new text parses to the proposed store sequence and has the
same effect. [One return for both source programs](#one-return-for-both-source-programs)
explains how to use the resulting `Revision` and which calls need
a provider.

| Pool build | Linked entries | Instructions on checked paths | Padding NOPs | Entries in each arena replay |
| --- | ---: | ---: | ---: | ---: |
| Linux GCC | 12 | 624 | 12 | 35,887 |
| Linux Clang | 12 | 528 | 0 | 35,717 |
| Windows GCC | 12 | 588 | 24 | 35,905 |
| Windows Clang | 12 | 576 | 12 | 35,747 |

Each row includes both hosts and all six orders. The counts include
the original once per host. They count each instruction offset once
per linked entry, even when the two paths join. The eight arena replays
checked **48 certificates** with zero axioms. Together they account
for 10,536 bytes, 2,316 instructions on paths and 48 padding NOPs.
These are static proofs. No edited executable needs to run.

With `--controls` each group tries changes to stores, constant data,
relocations and call targets. It also substitutes the next valid
source certificate cyclically while keeping the claimed text and
lowered program fixed. This is a type error even when the six binaries
agree byte for byte. The rerun rejected all **600** changes, 552 to the
machine checks and 48 to the source certificates. The split proofs checked
the same linked sites and rejected the same changes as the earlier
unsplit proofs.

The [driver](../order_links.py) rechecks the translation unit, object,
map and image against the saved inputs. This association is external
evidence. Heather checks the program against the specification. The
same binary can correctly implement several source programs. Neither
check proves which compiler invocation produced a file.

### Replay the local paths of each replacement

Build [proof_slice](../README.md#replay-one-named-theorem). Include
`--replay-paths` in the command above, with a fresh `--out` directory.
The same option works on `submit_links.py`, `publish_links.py`,
`post_links.py` and `finish_links.py`. Each adds the local proofs for
the part of the entry it covers. `receipt.json` lists the exact theorem
names in `pairs.<build>.paths.roots`. The adjacent `linked/proof.k1`
contains those declarations and their dependencies.

| Pool | Selected theorems per host | Entries checked per host in both kernels |
| --- | ---: | ---: |
| Linux GCC | 66 | 4,279 |
| Linux Clang | 54 | 4,293 |
| Windows GCC | 66 | 4,293 |
| Windows Clang | 60 | 4,309 |

Across both hosts that gives **492 local theorems** for the same 48
entries. Both kernels checked every selected declaration, with no
axioms or unfinished entries. The selection includes the conditional
paths through the final return. Each path starts with its own state
and hypotheses. The full proofs that compose them with the source,
the shared data and the call contracts were replayed in the arena.

The split points carry [the state at the boundary](../object/checkpoint.hthr).
For instance, [the idle-thread test](../post/gate.hthr) produces
the zero flag needed by either branch. [A packed write](packed.hthr)
retains the vector before its store. [The rejection path](refusal.hthr)
retains the return value while the shared epilogue restores registers.
A proof of an instruction path can now survive an edit to another
path. The final composition still checks that the states agree.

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

## Check the public entry in the binary

With the same builds as above, run

```sh
python3 examples/c/submit_links.py target/uv-owner --out target/uv-entry --controls
```

Open `target/uv-entry/WindowsClangGcc/linked.hthr` at `verified`. This
file has two [public entry certificates](front.hthr), one per version.
Each covers the whole decoded symbol. Its execution proof follows the
branch on `work_cb` and stops at either `ret` or the first call. In this
example the Windows compiler shares the epilogue between two paths.

| Pool build | Symbol bytes | Instructions in interval | Distinct instructions on these paths | Resume offset after `uv_once` |
| --- | ---: | ---: | ---: | ---: |
| Linux GCC | 209 | 53 | 18 | 65 |
| Linux Clang | 189 | 44 | 19 | 66 |
| Windows GCC | 240 | 51 | 25 | 82 |
| Windows Clang | 240 | 49 | 23 | 79 |

The counts include any padding in the interval. Each row occurs in
four links, with two hosts and two versions. All eight comparisons
passed arena replay. The Windows entries moved forward by 16 bytes
in every pair, and their linked bytes changed. The Linux entries
and bytes stayed fixed. The 232 rejected alterations change argument
registers, branches, field offsets, widths, constants, error codes or
which symbol a reference reaches. In particular, changing `once` to
`mutex` keeps all the code bytes fixed.

* [`Public::reject`](reject.hthr) needs the ABI return conditions and
  private spill space. Windows can save registers before the null
  test. No request or loop object is required. It proves the low
  32 bits of RAX agree with the C error and all live bytes still
  represent the original heap.
* [`Public::start`](start.hthr) proves the successful branch reaches
  the linked `uv_once` with `&once` and `init_once` in the argument
  registers. Read the count out of the machine memory after the
  return-address push. It is `n + 1` modulo 2³². The rest of the
  heap and the saved caller frame are accounted for at the same
  point. See the [caller obligations](admit.hthr).

Both results are conditional on code placement, CPU features and the
entry state. The successful branch still needs a returning initializer
to make progress beyond that call.

## Follow the initializer return to the mutex

```sh
python3 examples/c/publish_links.py target/uv-owner --out target/uv-publish --controls
```

A submitter must put the **internal** worker and completion addresses
in the job. Where did the constants come from? Can the store of the
loop pointer spoil a later load? The answers depend on the compiler.

| Pool build | Source of worker address | Order relative to loop store | Handler stores | Instructions added | Next return offset |
| --- | --- | --- | --- | ---: | ---: |
| Linux GCC | Constant slot | Read after | One 16-byte store | 9 | 112 |
| Linux Clang | PC-relative address | No data load | Two 8-byte stores | 8 | 108 |
| Windows GCC | Constant slot | Read before | One 16-byte store | 9 | 135 |
| Windows Clang | PC-relative address | No data load | Two 8-byte stores | 8 | 133 |

[`CheckedPost::through`](stop.hthr) starts back at public entry.
After the call to `uv_once` the [initializer contract](service.hthr)
can return a different allocation map and heap. It must retain the
request and loop addresses, 24 bytes containing the three
application-facing pointers, the
required live storage, and the ABI and stack obligations. It can
modify unrelated state. [`c_callee`](../tactic/callee.hthr) recovers
the held arguments. [`c_resume`](../tactic/resume.hthr) uses the
proved return address even if the first instruction computes an
address from RIP.

For GCC we check the [constant slot](../object/pool_slot.hthr),
including the object relocation to it, the pointer stored there and
the linked image's rebasing information. The [load proof](reading.hthr)
requires the actual bytes on return. Only the Linux GCC case needs
separation from the loop store. The [lane proof](install.hthr) gives
pointwise agreement with the two pointer writes in the C model.

At entry to `uv_mutex_lock` we have the named mutex as its argument,
the enclosing request and the queue node in preserved registers, and
a machine heap representing the C result. Both addresses matter. The
inlined queue stores use displacements from the request, then store
the node pointer through the old tail. This point precedes acquisition
of the lock. The initializer's
execution is still a contract. Over sixteen links these continuations
add 136 instruction positions to the preceding 340. The eight paired
checks reject another 184 changes, including swapping a handler, using
the wrong half of a packed store, substituting a different mutex or
changing the linked fixup.

The [source continuation](../post/README.md) follows the lock
reply through the inline insertion, optional wake-up and unlock.

### Carry the edit into the machine proof

[`CheckedPost::edited`](edited.hthr) starts at the linked `uv_queue_work`
with an admitted request. Given an execution of the initializer that
satisfies its contract, the machine reaches `uv_mutex_lock`. There the
saved ticket names the **edited** queue node, and the same memory
represents the edited heap while preserving the caller's frame.

A [scalar schedule](schedule.hthr) records the writes in actual
instruction order. The proof of [`Held::result`](install.hthr) accepts
a new order only with a proof about every output byte. The instruction
proof still has to execute this exact schedule with the required
permissions, the correct linked addresses and the actual register
values. A packed store takes the existing lane proof instead. The
[shared tactic](../tactic/README.md#reuse-an-ordering-proof-at-two-levels)
normalizes the two lists independently before comparing them.

Both kernels checked 11,620 entries for the generic machine theorem
and [the callback theorem](replaced.hthr). The input for this check
includes the two certificates, one for the source edit and one for
the instructions. The check says nothing about a binary with no
instruction certificate.

### One return for both source programs

[`Revision`](../post/revision.hthr) combines three certificates for
one link. The first checks the original public entry, job installation
and insertion. The second checks the two branches after insertion.
The third proves the edit to the helper.

* With a null worker, `reject` preserves the error, unchanged heap
  and native return. No provider is called.
* On an admitted request, `Call::execute` gives a **single** native
  execution and [two source traces](../post/alternative.hthr).
  The traces use the same initializer reply. At the lock call, the
  edited trace supplies its own heap and we prove pointwise agreement.
  From the lock reply on, the two traces share the insertion, optional
  signal, unlock, returned heap and result. This includes the case
  where the queue changed while this submitter waited.

This [trace proof](../post/changed.hthr) keeps the actual lock reply.
One cannot assume that a service sensitive to the representation of
a heap function makes the same choice on two pointwise equal heaps.
The theorem uses the executions of the four providers supplied at
their actual machine states. It gives no unconditional termination
or scheduling guarantee.

The generic success and rejection proofs replayed together in both
kernels, 12,516 entries with zero axioms. Concrete source and image
certificates have separate checks.

## Follow the worker into the application

Use the same owner build as above.

```sh
python3 examples/c/worker_links.py target/uv-owner --out target/uv-worker --controls
```

At entry to `uv__queue_work` the first argument points at the job. The
application worker is exactly 16 bytes earlier in both layouts. Recovering
the request takes a different displacement. In each row below,
`a` is the original job address. The [proof](machine.hthr) derives
the readable slot and the enclosing argument from the C calculation.

| Pool object | First argument | New argument | Transfer | Interval including padding |
| --- | --- | --- | --- | ---: |
| Linux GCC | RDI | `a − 88` | Load `[a − 16]` into RAX and jump through RAX | 13 bytes |
| Linux Clang | RDI | `a − 88` | Save `a` in RAX and jump through `[RAX − 16]` | 10 bytes |
| Windows GCC | RCX | `a − 136` | Load `[a − 16]` into RAX and jump through RAX | 32 bytes |
| Windows Clang | RCX | `a − 136` | Save `a` in RAX and jump through `[RAX − 16]` | 16 bytes |

Open `WindowsClangGcc/linked.hthr`. The first compiler built the host
and the second built the thread pool. Each `steps` uses `by c_jump(a)`
on the actual final state of instruction execution. The two proposed
paths and all the decoding, section, ABI and symbol facts must check.
The [tail-call rule](../relay/indirect.hthr) preserves the old return
address, stack, memory and saved state. If the application returns in
accordance with that ABI, it returns to the original caller.

All eight pairs passed arena replay. The 16 symbol intervals were
identical in bytes within each pair. With a Windows Clang pool the
entry moved forward by 16 bytes in both host builds. Each link uses
its own address. We rejected 128 alterations across the pairs. One
keeps the instructions unchanged but asks for an enclosing argument
eight bytes too far forward. This fails at the argument proof even
though the jump target and loaded function pointer are still right.

This result starts at worker entry. It requires delivery of the right
job, a readable live callback slot and a valid application target. No
assumption about the worker's side effects follows from the tail jump.

### Replay the actual worker paths in both kernels

Build the [theorem extractor](../README.md#replay-one-named-theorem) and
add `--replay-paths` to the command above. Use a fresh destination.
The same option works with [both handlers in one image](../job/README.md).

| Check | What is included | Result here |
| --- | --- | --- |
| Whole paired certificate | Parsed definitions, object, decoding, both execution proofs and placement | All eight passed arena replay. |
| `steps` | The two normalized instruction lists and the obligations the actual x86 symbolic executor produces for them | All eight passed both kernels. Per pair, 3,577 to 3,580 entries, 58–108 ms arena and 2.14–2.88 s reference. |
| `path` | The same steps plus the general theorem taking a placed program to machine execution | Passed as part of the whole arena certificates. The reference run of a four-instruction path with the general theorem reached 3,800 CPU seconds in an earlier trial. |

The second row uses `proof_slice` on the exact wire from the first.
Inspect `linked/slots.tsv`, `linked/proof.k1` and `paths` in the pair's
receipt. Times exclude checking the input and extracting the slice.
For each platform and worker compiler the path proof was byte-identical
across the two host compilers. Each binary still needs its own link
and decode check.

Two details make a difference. The [symbolic executor](../../../lib/x86/Thread/Eager.hthr)
proves byte sizes once for all scalar loads, stores and stack updates.
The [jump rule](../tactic/jump.hthr) keeps the machine's effective address
until it can rewrite it to the source slot. This avoids comparing the
same 64-bit memory word bit by bit under different address expressions.
