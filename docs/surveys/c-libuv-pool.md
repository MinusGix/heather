# What happens after libuv jumps into the allocator?

We used the public `uv_replace_allocator` interface of
[libuv 1.52.1](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/uv-common.c)
and a [bounded allocator written in C](../../examples/c/pool/banks.c).
The existing [callback contract](../../examples/c/resize/compose.hthr)
asks for a proof about the code installed in the slot. Here we supply
one. It follows `uv__malloc` from the first instruction through the
actual indirect jump, allocator code and return to the original caller.
On the zero path the wrapper returns directly.

The use case is deliberately small. One thread reserves two disjoint
256-byte blocks with `malloc` before installing the hooks. Its calls
allow at most one live allocation at any time. Larger and concurrent
requests cannot rely on this allocator. A spare block makes a successful
resize test both a copy and a change of ownership. The allocator returns
a genuine null on failure. No function is stubbed. Only the wrapper
client runs while these hooks are installed. The client puts back the
usual allocator before releasing the two backing blocks.

## Source and memory

The [builder](../../examples/c/pool_build.py) takes the `uv-common.c`
member from each real archive and verifies it against the original
object and inventory. It preprocesses each new C file and compiles
that very `.i`. It selects from the definition of `storage` through
the closing brace of `bank_realloc`. The [reader](../../examples/c/pool/read.hthr)
parses that interval, including the local calls. The [function check](../../examples/c/pool/functions.hthr)
requires the complete typed bodies. [Evaluation](../../examples/c/pool/execute.hthr)
checks local initialization, the guards in order and disjoint copying.
The prior [wrapper reader](c-libuv-resize.md) handles the four selected
library definitions.

The implementation has three words of bookkeeping. `used` is either
zero or the current size. `front` and `spare` point to the backing
regions. The client checks the measured type sizes, alignment and
offsets at compile time. Each successful request has a fresh logical
identity. Reusing an address after a release never brings the prior
identity back to life.

The [representation invariant](../../examples/c/pool/storage.hthr)
relates every known live byte or pointer fragment to its backing
storage. Unknown cells impose no equality requirement. Resizing copies
the first `min(old, requested)` bytes into the spare region, then
exchanges the two pointers. The [rotation proof](../../examples/c/pool/changes.hthr)
preserves the invariant. Previously uninitialized bytes of the new
allocation may have arbitrary physical values.

| Call with a live input | `uv__realloc` | `uv__reallocf` |
| --- | --- | --- |
| Size 0 | Release and return null | Release and return null |
| Size 1 to 256 | Fresh identity, retained prefix, old identity retired | Same |
| Size 257 to `SIZE_MAX` | Null, old allocation still readable | Null, old allocation released |

The [source proof](../../examples/c/pool/verified.hthr) also handles
null input, a full pool and a repeated release of **null**. Its
`both` field relates the parsed implementations to the two wrappers
for every legal input and every 64-bit request. `split` shows why a
caller cannot blindly substitute one wrapper for the other after a
failed positive request. The old pointer may only be used in the first
case. The proof of `memcpy`'s source effect uses the usual disjoint
byte-copy contract.

## Linked code

We linked each GCC 14 or Clang 22 library built at `-O3` to each
allocator built at `-Os`. This gives four ELF and four PE images.
The compiler used for the library also compiled that image's client.
For each linked image the [generator](../../examples/c/pool_proof.py)
records the relevant bytes, symbol positions and displacements.
Heather decodes the quoted code and checks the targets of its
RIP-relative loads and stores under a common load bias.

The first two bounds checks in `bank_malloc` are compiled differently.

| Provider | Reject the size when, in unsigned 64-bit arithmetic |
| --- | --- |
| GCC | `n − 1 > 255` |
| Clang | `n − 257 < 2⁶⁴ − 256` |

[Both guards](../../examples/c/pool/size.hthr) reject exactly zero
and sizes above 256. The remaining load checks whether `used` is
nonzero. On success the provider writes only the size word and
returns the front pointer. On rejection it returns zero with the
entire memory unchanged. The [proof of the completed call](../../examples/c/pool/compose.hthr)
accounts for the caller's return address, both backing regions,
metadata, preserved registers and `errno`. The [release proof](../../examples/c/pool/release.hthr)
starts at `bank_free` and covers null or the live pointer. The
[theorems for running threads](../../examples/c/pool/machine.hthr)
require loaded code, a suitable entry state and an undisturbed run.

An implication about an impossible layout would be useless. Every
image has a [concrete layout](../../examples/c/pool/image.hthr) and
a checked `client` proof. From any register and memory seed and
pointer representation, [`Checked::first`](../../examples/c/pool/exercise.hthr)
constructs an initially empty pool, caller stack and installed slot.
The resulting state supplies the invariant and memory for another
[allocation or release](../../examples/c/pool/again.hthr). The caller
sets up the next argument and instruction pointer. This witness
uses modeled memory with the measured code addresses. It makes no
claim that an operating system maps one particular address.

Each target checked 18,374 declarations and replayed 25,942 entries in
the arena with zero axioms, unfinished proofs or dependent entries.
The [five controls](../../examples/c/pool_checks.py) substitute prototypes,
reverse the minimum, copy backwards, invert the occupancy test or move a
store by eight bytes. For the last change we also update the proposed
instruction. The new bytes decode successfully. The equation requiring
the target to be `used` fails because the instruction writes `front`.

## Returning the old bytes to a real caller

The [resize proof](../../examples/c/grow/certificate.hthr) starts
inside `uv__realloc` with a live non-null input and any positive
64-bit request. It uses the two original Linux images linked to the
GCC allocator. The GCC wrapper jumps through memory. The Clang wrapper
first loads the function pointer into `rax`. In both images the proof
follows the [indirect transfer](../../examples/c/grow/tail.hthr)
through the actual 93-byte callback and back to the original caller.

For a fitting request GCC computes `min(n, used)` with an unsigned
conditional move. Then it writes the low 32 bits back to `ecx`,
discarding the high bits. [That step is exact](../../examples/c/grow/minimum.hthr)
because the full-width size check already succeeded. Heather checks
the source and destination ranges of `rep movsb` and all three stores
that publish the new state. No external copy routine is invoked.

The [result](../../examples/c/grow/outcome.hthr) relates the returned
register, ownership and new storage to the two parsed C bodies. Its
memory equation gives the exact final bytes, including the metadata.
Each index below both lengths has the old bit pattern at the new address.
If the request exceeds 256, the register is zero and **all memory is
unchanged**. This last conclusion applies to this implementation of
`uv__realloc`. The release on `uv__reallocf` failure has a different
effect. [The frame proof](../../examples/c/grow/machine.hthr) recovers
the installed hook and caller's return word.

For each pair [`Tested::exercise`](../../examples/c/grow/exercise.hthr)
constructs the call for an arbitrary seed, pointer encoding, old
length from 1 to 256 and positive request. The initialized input
can have arbitrary byte values. The [byte guarantee](../../examples/c/grow/bytes.hthr)
concerns physical memory. Reading an uninitialized or expired C object
still requires justification. The combined job checked 22,374 declarations
and replayed 30,428 entries with zero axioms or unfinished proofs.
[Controls](../../examples/c/grow_checks.py) select the wrong callback,
load `front` in place of `spare` or claim that `2³² + 1` fits.

## Independent runs and limits

In each of eight [executables](../../examples/c/pool/client.c) we
varied the old size from 0 to 256 and the new size from 0 to 257,
plus `SIZE_MAX / 2 + 1` and `SIZE_MAX`. The client checked `errno`,
ownership, the observed return and all retained byte values. On
positive failure it read the retained allocation only for the wrapper
that keeps it. It tested availability after release using a fresh call.
Each image completed 133,640 resize trials with 131,584 successes and
11,250,432 byte comparisons. The two failure policies retained and
released 768 live inputs respectively.

Each executable also ran 66,567 `calloc` cases, including three large
products. Of those, 1,466 returned a zeroed block. This is an execution
test of the fourth hook. The source proof stops before `bank_calloc`.
The Windows observations used MinGW-w64 and Wine.

The client and installation calls ran as C. The machine proof assumes
the current slot and the storage precondition. It starts at the wrapper
or callback entry, independently of the [setter proof](c-libuv-resize.md).
The trusted build observations include preprocessing, source selection,
declarations, target layout, extraction from the linked files and the
runtime environment. The kernel checks the quoted definitions, bytes
and relations. It cannot identify the checkout or process that supplied
them. The [commands](../../examples/c/README.md#run-a-bounded-allocator)
produce a separate receipt, Heather file and replay file per target.
