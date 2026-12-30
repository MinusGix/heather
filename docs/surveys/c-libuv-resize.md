# What happens to the old buffer?

Two functions in [libuv 1.52.1](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/uv-common.c#L41-L130)
take the same pointer and size. Give each an eight-byte allocation, ask for
sixteen bytes and have the allocator refuse. The results look identical
until the caller tries to keep using the original allocation.

| Function | Return | `errno` | Callbacks in order | Original buffer |
| --- | --- | --- | --- | --- |
| `uv__realloc` | `NULL` | `ENOMEM` | resize | All eight bytes still readable |
| `uv__reallocf` | `NULL` | `ENOMEM` | resize, free | Lifetime ended |

**A common contract for just the return value and error would permit the
wrong replacement.** One must also account for ownership and the effects
of calls. This example connects the question to actual compiled dispatch.
If the client replaces the callbacks, which implementation gets the next
call? What if the replacement fails?

[Repeat the experiment](../../examples/c/README.md#follow-allocator-callbacks)
to build the interactive comparison, or inspect the [linked ranges](c-libuv-resize.csv).
The [main survey](c-source-survey.md) explains where this fits. These are
selected functions and a test client, separate from the counts in the
[libuv inventory](c-libuv-functions.csv).

## What the evidence covers

| Evidence | Inputs covered | End of the argument |
| --- | --- | --- |
| [Source proofs](../../examples/c/resize/verified.hthr) for the four wrappers | All modeled sizes, eligible pointers, thread states and callback policies under the stated premises | Return, thread error, events and resulting heap. The callbacks have explicit contracts. |
| [Source and linked code](../../examples/c/install/exercise.hthr) for the setter, `uv__malloc` and the client's `zeroed` | All old and proposed slot values for the setter. For the follow-up, the client's two distinct malloc addresses, any combination of nulls, every 64-bit request and any resolved lower-half import address | The null return or entry to a particular allocator, with call state. Two ABI entries are related by memory. |
| [Saving and restoring `errno`](c-libuv-errno.md) | Both compilers on both platforms, with the original getter declaration and one edited declaration per build | Wrapper through return, subject to callee contracts. On Linux we also step through the resolved jump and glibc getter. |
| [Executions](../../examples/c/resize/client.c) of real code | 64 switch cases and 80 resize cases in total across four executables | Checks include the runtime allocator and caller for **these inputs**. They do not extend the proofs to the rest of the process. |

### What the source reader consumes

We reuse the static libraries and build metadata from the [libuv experiment](c-source-survey.md#where-a-complete-translation-unit-gets-in-the-way).
All four library builds used `-O3 -std=gnu11 -fno-strict-aliasing`.
Both Windows builds kept the documented exception for a pointer-type
diagnostic in other code. The client used `-O2 -std=gnu11` with
warnings as errors. The Windows results use MinGW-w64 headers and Wine.
None is a Microsoft compiler run.

[The measurement](../../examples/c/resize_build.py) checks the SHA-256
digest of `src/uv-common.c`, regenerates the same expansion, and checks
that the archive member matches the object from the inventory. It selects
full definitions using Clang's locations or GCC's declaration catalogue
and the expansion's line markers. The client is compiled from the actual
`client.i` used to select `zeroed`. The script records both the selections
and their enclosing inputs. All source ranges are half-open byte intervals.

A [probe](../../examples/c/resize/probe.inc) appended to a separate copy
of the expanded unit checks the signatures and widths. We measured four
eight-byte function pointers at offsets 0, 8, 16 and 24 in a 32-byte
table aligned to eight. All four null pointers compiled to zero bytes
with no relocations. A second check inside the client relates `calloc`
to the header's declared pointer type. These are observations about
these targets. ISO C imposes no general all-zero representation for null.

The [reader](../../examples/c/resize/read.hthr) binds variables by name and
type. The [interpreter](../../examples/c/resize/execute.hthr) handles
uninitialized locals, consecutive unbraced guards, return, direct calls,
member calls and the thread-local error slot. It recognizes the actual
Linux `(*__errno_location())` and Windows `(*_errno())` forms, abstracting
the getter as an access to that slot. A getter with other visible effects
would need its own contract.

[The proposed terms](../../examples/c/resize/library.hthr) have to be
the result of reading **all** the selected tokens. [The links](../../examples/c/resize/link.hthr)
put the definition of `uv__free` into `uv__realloc` and that of
`uv__realloc` into `uv__reallocf`. This is why changing a guard or
bypassing a wrapper affects the result. There is a distinct outer
`None` for execution outside the fragment's contract. A successful
evaluation that returns a C null pointer has an answer carrying `None`
as its pointer.

### What survives a resize

A [pool](../../examples/c/resize/state.hthr) records block identities,
sizes, writability, allocator ownership, contents and the next identity.
An eligible argument is null or the start of a live, writable block
owned by this allocator. The next identity bounds all live ones.
The [policy](../../examples/c/resize/hooks.hthr) may choose success and
the error value from the previous thread state, arguments and call
history. A free callback may change the error, even on a null argument.
The policy specifies caller-visible effects. Metadata inside an actual
allocator is outside this heap.

* Zero size makes each resize wrapper call `uv__free` exactly once,
  including on null, then return null. The wrapper restores the error.
  There is no zero-size call to the underlying reallocator. We need no
  choice between the different C rules for `realloc(p, 0)`.
* Positive success [preserves the common prefix](../../examples/c/resize/contents.hthr)
  and gives the result a fresh identity. The extra tail is unknown.
  The frame theorem preserves the space, ownership and cells of other
  previously issued blocks. A complete pointer representation in the
  common prefix survives as fragments carrying its original identity.
  A [self-pointer](../../examples/c/resize/buffer.hthr) still refers to
  the expired object. This holds even if a numerical address is reused.
* On positive failure, [`Policy::split`](../../examples/c/resize/difference.hthr)
  proves the opening distinction for every owned buffer. Any previously
  initialized byte of the retained buffer can be loaded. For the other
  wrapper, every pointer into the old identity remains invalid after
  **any** later [sequence that preserves expiration](../../examples/c/resize/lifetime.hthr).
  The client checks callback history and a live count to distinguish
  the cases without inspecting an expired pointer.

These results use the stated ownership and representation model.
They leave the general C rules for indeterminate values, effective type,
subobjects and all permitted ways to copy pointer representations open.

## How the compiled callback is selected

In these builds `uv_replace_allocator` either rejects any null argument
and returns `UV_EINVAL`, or writes all four slots and returns zero.
It runs under the [library's usage conditions](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/docs/src/misc.rst#L254-L274).
The test is single-threaded and changes the table with no allocation
outstanding. Its recording callbacks are for this controlled client.
The proof assumes exclusive access. It gives no concurrent installation
protocol or thread-safety argument for production callbacks.

The [setter reader](../../examples/c/install/read.hthr) checks the
signature, binds each name to its slot, and retains the order of
comparisons and updates. A parameter from the wrong signature is
rejected. A missing store still gives a program, with a different
effect. [The source rule](../../examples/c/install/source.hthr)
works over four different types of callable values. The
[encoding](../../examples/c/install/pointers.hthr) only requires
non-null values to have nonzero representations. Addresses alone
cannot certify code, a type or a valid call.

| Library compiler | Setter | `uv__malloc` | Table | `calloc` import slot |
| --- | ---: | ---: | ---: | ---: |
| Linux GCC 14.2 | `0x5f80` | `0x5e50` | `0x2d680` | `0x2cfb0` |
| Linux Clang 22.1.8 | `0x58d0` | `0x57b0` | `0x29668` | `0x28fa8` |
| Windows GCC 14.2 | `0x140002290` | `0x140002150` | `0x140037000` | `0x14006d078` |
| Windows Clang 22.1.8 | `0x140001f90` | `0x140001e50` | `0x14002e000` | `0x140064080` |

These are link-time addresses in the recorded executables. Relinking
the same library with a different client can move them. In each
executable the proof checks the RIP-relative displacements against
the observed symbols. GCC kept one local table. Clang emitted four
adjacent local data symbols. We check every slot, including the three
that the next allocation will never touch.

### Very different tests for null

GCC uses four [scalar tests](../../examples/c/install/gcc.hthr) and
early exits in 62 bytes. Clang uses 101 bytes. Its [vector sequence](../../examples/c/install/simd.hthr)
needs SSE and SSE2. It packs the arguments into two pairs,
compares **32-bit** lanes with zero, shuffles high and low halves
apart, ANDs the results and extracts sign bits. One bit now
represents each original **64-bit** pointer.

The [lane proof](../../examples/c/install/shuffle.hthr) connects the
`0x88` shuffle to the even lanes and `0xdd` to the odd ones. The
[mask proof](../../examples/c/install/mask.hthr) shows that testing
the low 32 bits suffices. A set bit means both halves were zero.
All of this work is required before using the source-level guard
to justify the compiled branch.

The [return proof](../../examples/c/install/agree.hthr) relates the
result to the exact table before and after the call. Failure preserves
all memory. Success changes memory by just the four stores and keeps
the return word intact. The error is encoded in the low 32 bits of
RAX, `-22` on Linux and `-4071` on Windows. Both platforms also have
proofs of the saved registers and direction flag.

### Following the next allocation

[`TwoCalls`](../../examples/c/install/exercise.hthr) starts the setter
from any seed registers and memory, initializing the input registers,
stack, old table, code ranges and loader slot. The second call starts
at `uv__malloc` with the returned memory, the same stack depth and a
new size. Its proof applies to every setter return satisfying the first
postcondition. This supplies actual starting states for the two entries.
A [more general rule](../../examples/c/install/compose.hthr) allows a
caller to do other work in between, provided it meets the call conditions
and preserves the relevant slot when needed.

[The three outcomes](../../examples/c/install/finish.hthr) cover every
`size_t`. The proposed malloc pointer is null or `zeroed`. The other
three proposed words are unrestricted. The old malloc slot contains
the address of `allocate`, distinct from `zeroed`. The import word
ranges over addresses below 2⁴⁷, which gives a valid landing address
in this x86 model. This is insufficient to justify executing the code
at that address.

| Request | What the code does | Proof boundary |
| --- | --- | --- |
| Zero | Return null without reading an allocator pointer | Return to the caller |
| Positive, any callback missing | Load the old malloc slot and tail-jump with the original size | Entry of `allocate` |
| Positive, none missing | Jump to `zeroed`, then move the size into the second argument register, load one into the first and jump to the import thunk | Entry at the address **read from memory**, with the parsed `calloc(1, n)` arguments |

The [wrapper proof](../../examples/c/resize/binding.hthr) admits a
common load bias for the code and table. The Windows indirect jump
includes an extra REX.W prefix. The proof checks the decoding of
the actual bytes. [The replacement](../../examples/c/install/resolved.hthr)
also allows relocation. The concrete two-call examples instantiate
the proofs at link addresses. Their [memory image](../../examples/c/install/ranges.hthr)
includes the entry ranges, linkage code, table, import slot and stack.
[Separation](../../examples/c/install/imported.hthr) keeps the import binding
intact across the stores. For Linux we require an ELF `GLOB_DAT`
relocation for `calloc`, and for Windows the `__imp_calloc` symbol.

The source policy predicts an abstract malloc answer. To claim that
a **returned** machine pointer and updated heap implement that answer,
the [completion rule](../../examples/c/resize/compose.hthr) requires a
callback proof. This experiment stops at the address stated above.
It supplies neither a proof of the runtime allocator nor one for
the intervening instructions of `main`. Other trusted inputs are
preprocessing, name resolution outside these bodies, compiler probes,
the external symbol and section map, archive selection, linking,
loading, and the correspondence of the chosen source fragment to C.
The disassembly is for reading. Heather checks code bytes.

## How many times must the code find the error slot?

[The next experiment](c-libuv-errno.md) follows `uv__free` from the
imported body through the handler and the four-byte store on return.
The glibc declaration lets both compilers cache the address of the
thread-local error. Removing one attribute makes both look up the
address again. Adding it to a private copy of the MinGW declaration
has the reverse effect. The [eight paths](c-libuv-errno.csv) agree
under the stable-slot contract. A proof for the repeated Linux lookup
needs the handler to preserve three extra words of runtime state.

## What would catch a wrong result?

[The controls](../../examples/c/resize_checks.py) use the actual Clang
inputs for each platform. Each edit is local to a fresh proof input.
No modified executable is run.

| Deliberate change | Checked consequence |
| --- | --- |
| Delete the restore of `errno` | A free callback that changes the error can now make the change visible. |
| Call the allocator directly from `uv__reallocf` | The zero request is outside the hook contract. |
| Delete the inner positive-size guard | The null, zero-size case logs two free events. |
| Increase the indirect jump displacement by eight | It decodes and points at the adjacent slot. [Matching the original slot is impossible](../../examples/c/resize/offset.hthr). |
| Omit the last null test | A null free callback can pass the guard. |
| Omit the last store | Success can leave the old free callback in place. |
| Assign the malloc argument to the free slot | The reader rejects the type mismatch. |
| Replace the second argument of `calloc` with one | A 17-byte request gives arguments `(1, 1)`. |
| Change one shuffle immediate from `dd` to `88` | Four non-null inputs can produce the error return and no writes. |

For the last case, [the witness](../../examples/c/install/mismatch.hthr)
executes the entire changed function in the model. Its first opaque
label is `0x100000000`. The bottom half is all zeros. The edited code
tests that half twice, while the original checks both. The byte at
offset 47 is the only change. This is a deliberately wrong program.
We found no mismatch in the original four linked paths.

## Replaying the evidence

Each row below is **per target**, including dependencies, unless it
specifies Linux alone. The first four rows combine the two compilers.
`controls` and `changes` use Clang on each target. The last two rows
include both drivers and the changed getter declarations. All completed
arena replay with zero axioms and no unfinished or dependent entries.

| File | Declarations | Arena entries |
| --- | ---: | ---: |
| `observed.k1` | 4,937 | 5,980 |
| `dispatch.k1` | 17,925 | 25,232 |
| `registration.k1` | 22,194 | 30,089 |
| `restore.k1` | 18,468 | 26,141 |
| `controls.k1` | 17,939 | 25,262 |
| `changes.k1` | 22,199 | 30,108 |
| `linux.k1` or `mingw.k1`, getter controls | 18,489 | 26,169 |
| `connected.k1`, Linux including glibc | 18,699 | 26,525 |

The [reference replay](c-source-survey.md#replay-measurements) of the
source proof leaves five unfinished and two dependent entries at the
default budget. We did not use it to certify the x86 results. The
[offline report](../../examples/c/resize_report.py) checks recorded
inputs, wire digests, trials and linked ranges against trusted build
outputs before rendering. To check proofs again, rerun the experiment.

A useful next extension would connect a small, real allocator's storage
invariant to the policy. A bump allocator with no release would supply
too little evidence for these callers. Choose one that can fail, copy
a retained prefix and release an old block. Keep the source failure
distinction, the same indirect calls and the existing caller contracts.
