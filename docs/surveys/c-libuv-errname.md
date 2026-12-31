# Does a changed copy loop change libuv's error names?

The [copy edit](c-libuv-strscpy.md) changes thousands of answers for
overlapping buffers. Can we still use it in a real caller? In
[libuv 1.52.1](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/uv-common.c#L210)
`uv_err_name_r` has 85 cases after macro expansion. Each one passes a
string literal to `uv__strscpy`, discards the signed result and returns
the caller's buffer. The literal is read-only. A successful write cannot
change a later read of that literal. This fact discharges the replacement
condition in **both directions**, even for callers using the returned
pointer and examining every byte of memory.

For example, `UV_E2BIG` with capacity four yields `E2B` and a zero.
The result is the supplied pointer. The next byte is unchanged. With
capacity zero even a null buffer works in this branch. With `SIZE_MAX`
only six bytes have to be writable. The test client exercises both ends
of this range. The proof covers every 64-bit capacity.

## What changes across targets?

| Input | Linux x86-64 | MinGW x86-64 |
| --- | --- | --- |
| −7 | `E2BIG` | formatter |
| −4093 | formatter | `E2BIG` |
| −3000 | `EAI_ADDRFAMILY` | `EAI_ADDRFAMILY` |

A portable caller can map by name. Sending a raw integer across the
boundary has a different meaning. The two builds recognize the same
85 literal spellings, with 18 numbers in common, all with equal
spellings. Each build has 67 further numbers that take the other
build's default branch. GCC and Clang agree within each target.

[Comparison](../../examples/c/errname/compare.hthr) proves two distinct
properties. For any word, if the builds agree on whether it selects
a case, their selections coincide. For each recognized input there
is an input on the other target selecting exactly that text. The
certificate uses lookup in both directions, including a check that
each recovered number really selects the requested literal. The list
of numbers in `receipt.json` is a convenient external summary.

## From the build to the source theorem

Start with [the two provider builds](../../examples/c/README.md#check-an-overlapping-string-copy)
and [run the caller](../../examples/c/README.md#check-the-public-error-name-caller).
The driver reruns the recorded preprocessing command for each
`uv-common.c`, checks the original archive member, compares the
recompiled text section and compiles type probes for the caller,
copy and formatter. The [slicer](../../examples/c/errname_input.py)
selects the target typedefs, prototype, error enumeration and function.
It checks that the slices reassemble, including the expanded case list.
The [reader](../../examples/c/errname/read.hthr) checks the types,
constants, names, arguments, literals, control flow, default and returned
expression. It consumes the entire proposed pieces. The input language
is specific to this family of expansions. Changing to a concatenated
literal or to fallthrough needs more C semantics.

In `names.hthr`, `Build<i>::parsed` identifies each caller.
`Caller<i>Copy<j>` covers one pairing of that caller with a provider for
its ABI. Follow the declarations under `C::Source::ErrName`.

- [`equivalent`](../../examples/c/errname/effects.hthr) transports
  all successful outcomes in either direction with the same pointer
  and pointwise equal memory. The copy proofs start from both expanded
  C definitions. The case proof uses static storage and allows pooling.
- [`answers`](../../examples/c/errname/answer.hthr) characterizes success
  in each named case, given that literal in memory. For positive `n`,
  exactly `min(n, length + 1)` bytes must be writable. The result
  contains the prefix, a terminating zero and a frame for all other
  cells. Zero capacity preserves the entire store.
- `default_request` exposes the arguments and effects of the same
  `snprintf` relation on both sides. The theorem quantifies over the
  relation including its memory effects. It does not assert that
  formatting succeeds or prove a particular C library.

## From the public entry to the return

The [linked client](../../examples/c/errname_clients.py) explicitly
links the caller and provider objects before the caller's archive.
Each of the four callers has two original images, one for each
compiler's copy. Start at a link's `dispatch` declaration in
`printer.hthr`. Use [`Caller::on_machine`](../../examples/c/errname/caller.hthr)
to relate a run starting at `uv_err_name_r` to
[the result of the source switch](../../examples/c/errname/completion.hthr).
For **all 85 named inputs**, it proves the original linked code
returns the buffer with the source answer. The edited C provider can
match that answer. This includes calls with different caller and
callee compilers. It needs no formatter hypothesis on a hit.

For **all other 4,294,967,211 input words**, `Caller::to_formatter`
proves arrival at the measured formatting destination. The
[request](../../examples/c/errname/request.hthr) includes the
registers for `buf`, `buflen`, `"Unknown system error %d"` and the
low 32 bits of `err`, the System V vector count, the pushed return
address and the original live C memory. On Linux this destination
is `snprintf@plt`. MinGW GCC linked two local definitions named
`snprintf` and Windows Clang linked four. We look up the destination
of the particular near call and check the spelling at that address.
Symbol information and the meaning of the destination remain external.

To get a return on a miss, supply `Service`. A provider meeting that
premise returns with [these effects](../../examples/c/errname/reply.hthr).
It relates the formatter's low 32 result bits and the resulting memory
to the same source call. It protects the saved register, outer link and
ABI state while allowing volatile register changes, including the high
halves of vector registers. The caller ignores that integer result.
Heather checks that it actually reloads the buffer and returns. There
is no claim here that a particular formatter provides the service.

### What changes when we link a different provider?

Use `--mapped` in [the driver](../../examples/c/errname.py). In addition
to the fragment proofs, `installed.hthr` relates those same fragments
to the input object. The provider here is the **original** copy loop
compiled by either GCC or Clang. Switching the compiler can change
the address of the provider. Neither the C caller nor its object
file changes.

| Caller | Bytes | Instructions | Relative fields | Changed bytes from object to image | Changed bytes between the two images' callers |
| --- | ---: | ---: | ---: | ---: | ---: |
| Linux GCC | 2,220 | 481 | 174 | 437 | 89 |
| Linux Clang | 1,120 | 212 | 90 | 269 | 1 |
| MinGW GCC | 2,256 | 473 | 173 | 434 | 91 |
| Windows Clang | 1,104 | 203 | 90 | 267 | 0 |

The middle four numbers hold for each of the two original links.
COFF intervals can include padding. For each GCC caller the changed
bytes between images occupy exactly the 85 call displacements.
The Linux Clang caller changes one byte of its shared call. In the
Windows Clang pair the two providers have the same linked address,
even though their checked byte sequences are 96 and 69 bytes long.
The caller is byte-identical. Comparing only its instructions would
miss the replacement. These last-column counts are comparisons of
the actual images.

For all eight original links, [the generator](../../examples/c/errname_object.py)
proposes the complete symbol, the relocation records and the
corresponding executable bytes. Heather checks the object, all
1,054 relative fields, the bytes outside them and the decode of
2,738 instructions. [Placement](../../examples/c/errname/placement.hthr)
checks the entry, every case, every copy call and continuation,
the formatter call and all returns against that interval. It also
checks **every signed table target**, including the holes, lies
inside the caller. No assumption about each computed destination
being in the low half is needed once the entire interval is there.

In the namespace of each `dispatch`, use `installed.on_machine`.
Its [entry condition](../../examples/c/errname/relocated.hthr)
requires the [rebuilt code](../../examples/c/object/placed.hthr)
at the mapped address with one load bias. This replaces the
separate code premises for all caller fragments. On a hit, the
copy provider must also be present. The displacement table data,
literal addresses, separation from the stack, the ABI, the caller's
memory model and the service on a miss remain explicit. Section
placement and symbol resolution come from GNU ld and binutils.
Heather verifies their consequences for the actual bytes.

### How is the case chosen?

All four layouts use two sets of signed 32-bit displacements. Each
cell is relative to its table base. The index is a modular addition
followed by an unsigned bound check. A signed negative number can
therefore select a small nonnegative index.

| Range of incoming `int` | Slots | Named | Holes |
| --- | ---: | ---: | ---: |
| Linux system, −125 through −1 | 125 | 67 | 58 |
| Windows system, −4095 through −4022 | 74 | 71 | 3 |
| Resolver on either target, −3014 through −3000 | 15 | 14 | 1 |

Linux handles the four additional keys −4095, −4094, −4080 and
−4028 directly. In the GCC layout [the final comparison](../../examples/c/errname/late.hthr)
is at offset `0x860`, behind most of the cases, and can jump back to
`0x58`. [The entry proof](../../examples/c/errname_header.py) checks
each decoded comparison and jump against the captured bytes. It
follows the flags to one of the indexed loads or a direct destination.
For a [table load](../../examples/c/errname/indirect.hthr) it checks
the effective address, read, sign extension, addition and indirect
jump. The [hit proof](../../examples/c/errname/switch.hthr) covers
the parsed cases in order. The [miss proof](../../examples/c/errname/miss.hthr)
inverts the index for every in-range cell, including the holes, and
handles the complement with the direct comparisons.

| Caller | Measured copy sites | Default block | Copy epilogue | Formatter epilogue |
| --- | ---: | ---: | ---: | ---: |
| Linux GCC | 85 | `0x58` | `0x6b` | `0x6b` |
| Linux Clang | 1 | `0xb2` | `0x45b` | `0xc9` |
| MinGW GCC | 85 | `0x60` | `0x6f` | `0x6f` |
| Windows Clang | 1 | `0x425` | `0x41c` | `0x43a` |

Offsets are bytes from the public entry. Each of the 680 named
paths across the eight images must set up the selected address,
capacity and buffer at a specific call. The 344 sites in `routes.hthr`
include the five call bytes and complete original callee bytes.
[`Route::on_machine`](../../examples/c/errname/route.hthr) is the
smaller theorem starting at a call. The [whole hit path](../../examples/c/errname/machine.hthr)
also checks the argument moves, reaches that call, follows the
resume edge, restores the saved register and executes `ret`.

The entry hypotheses include a C layout that represents the live
objects, a [separate stack frame](../../examples/c/errname/input.hthr)
of 16 bytes on System V or 48 on Windows, a valid incoming return,
code and table bytes available under a common load bias, reachable
addresses, memory rights and the processor and undisturbed-run
conditions in the machine theorem. The selected literal's C address
must agree with its location in the image. The stack alignment result
requires an initially aligned call. A hit needs rights only through
the selected prefix and terminator, or the capacity if smaller.
The edited binaries are tested. The instruction proofs here are for
the originals.

## Checks and limits

The [test client](../../examples/c/errname/client.c) compares the
returned pointer and sends all 40 bytes including guards for checking.
Each executable receives every key from −4100 through 4 and both
signed extremes at capacities 0 through 32. Named cases also run
with a null buffer at zero and with `SIZE_MAX`. Each link accounts
for 2,975 named calls and 132,726 defaults. Across the two targets,
two caller compilers, two provider compilers and two versions all
2,171,216 calls matched. This includes decimal formatting in the
initial C locale. Windows here means MinGW and Wine.

With the generalized section and relocation readers, the arena kernel
replayed 6,877 entries for the source file, 36,429 through
`printer.hthr` and 38,736 through `installed.hthr` with all eight
object proofs and zero axioms.
Both kernels replayed a 1,316-entry closure of the general selection,
replacement and answer theorems. They also checked the 434 entries
needed for `Miss::find`. An earlier version of the latter used
`bv_decide` for disjunction and modular cancellation. Two of its
858 entries exhausted two billion steps apiece in the small kernel.
`Bool::or_false_iff` and `BitVec::add_sub_cancel` express the same
facts directly. Reference replay then took about 96 ms here.

The controls run on each target's GCC caller, 35 per target and 70
in all. On each target the checker rejected ten changes to the expanded
caller, eight to named arms and fourteen to dispatch or formatting.
The mapped checks also reject a change to a call displacement,
a correct call at the wrong offset and a consistent change to
one table word and its bytes that puts the target outside the caller.
[Two tests](../../examples/c/errname_refuse.py) direct a hole in
each table to the address of a real case. A third changes a Clang
comparison, the proposed operands and the generated branch predicate
together. The bytes still decode. The new bound admits one index
past the table. Heather identifies `0` on Linux and `−4021` on
Windows as counterexamples. The Windows register contains 4,294,963,275,
the same low word. These are changes to the proof inputs. The original
executables passed.

The mapping from a compiler invocation to a translation unit, slice
boundaries, archive and executable identity, addresses in a loaded image,
test oracle and measurements remain external. Use the JSON hashes to
audit those steps. The source theorem only needs the given pieces,
ordinary live objects and their static literal storage. The proofs do
not generalize these measurements to other releases or compiler flags.
