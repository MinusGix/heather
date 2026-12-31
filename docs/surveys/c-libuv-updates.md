# Can a Clang getter read a GCC store?

We linked a [two-statement caller](../../examples/c/update/roundtrip.c)
to libuv 1.52.1. It takes a timer and a 64-bit value, calls
[`uv_timer_set_repeat`](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/timer.c#L125-L127)
and returns
[`uv_timer_get_repeat`](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/timer.c#L130-L132).
We varied the compiler of **each** of those three functions independently.
That gives eight combinations on Linux x86-64 and another eight on Windows x64.

In every case Heather checks a [single call](../../examples/c/roundtrip/run.hthr)
from the entry of the wrapper to the return of the getter. For every
64-bit input, the return value equals the original argument, the field
contains that value, and all other live C storage is preserved. The
caller does not have to initialize the old value of the field. It does
have to supply a live, suitably aligned and writable timer, a valid
stack and the code and memory permissions in [the input](../../examples/c/roundtrip/input.hthr).

## What actually ran

One GCC-built caller on Linux, linked to a GCC writer and Clang reader,
had the following instructions. Addresses here precede the load bias.

| Address | Bytes | Effect |
| --- | --- | --- |
| `4f30` | `53` | Save the caller's RBX |
| `4f31` | `48 89 fb` | Keep the timer pointer from RDI in RBX |
| `4f34` | `e8 17 07 00 00` | Call `4f39 + 717 = 5650` |
| `5650` | `48 89 b7 88 00 00 00 c3` | Store RSI at RDI + 136 and return |
| `4f39` | `48 89 df` | Recover the pointer in RDI |
| `4f3c` | `5b` | Restore the caller's RBX |
| `4f3d` | `e9 8e 0f 00 00` | Jump to `4f42 + f8e = 5ed0` |
| `5ed0` | `48 8b 87 88 00 00 00 c3` | Load RAX from RDI + 136 and return to the original caller |

The return address after the first call points inside the wrapper.
The final jump leaves the outer return address in place. The checker
[decodes the bytes and recomputes both targets](../../examples/c/roundtrip/link.hthr).
Moving the image as a unit preserves both relationships.

| Wrapper | Timer | Value | Register keeping the timer across the call | Stack below the initial return address |
| --- | --- | --- | --- | --- |
| Linux GCC or Clang | RDI | RSI | RBX | 16 bytes |
| Windows GCC | RCX | RDX | RBX | 48 bytes |
| Windows Clang | RCX | RDX | RSI | 48 bytes |

The stack counts include the nested return slot and the saved register.
The additional 32 bytes on Windows are home space for the setter.
[The stack proof](../../examples/c/roundtrip/stack.hthr) checks
alignment at the call and entry points. The setter may change volatile
registers. [The register proof](../../examples/c/roundtrip/registers.hthr)
uses only what its contract preserves. In particular, RSI is nonvolatile
on Windows. The caller recovers the pointer even in the Clang sequence
that uses RSI for it.

## What comes from C

The [selector](../../examples/c/update_select.py) starts with each
actual object and proposes functions whose code writes one member.
It obtains source intervals from the compilation database and audit,
runs the original preprocessor again and checks the expansion digest.
It compiles type assertions and a layout probe with the selected compiler.
[Heather parses](../../examples/c/update/source.hthr) a record typedef,
the member declaration and the complete setter definition. The accepted
assignment stores a second argument of the same unsigned type or a
nonnegative `int` literal. The getter has to name the same record and
member and agree on the layout. The two object proofs use the complete
ELF or COFF inputs, with symbol and relocation checks.

| Actual libuv definition | Destination | Linux record size | Windows record size | Offset | Bytes written |
| --- | --- | ---: | ---: | ---: | ---: |
| `uv_timer_set_repeat` | `uv_timer_t.repeat` | 152 | 160 | 136 | 8 |
| [`uv_stop`](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/uv-common.c#L638-L640) | `uv_loop_t.stop_flag` | 848 | 472 | 48 | 4 |

All four builds agree on the two field offsets. They disagree on how
much storage a caller must supply for each record. A successful prefix
load or store would miss this difference. The loop function writes the
literal 1 and has no second argument. Its proof ends at return from
`uv_stop`. The subsequent reset in `uv_run` is a runtime observation.

The three other candidate stores in each build, `uv_handle_set_data`,
`uv_req_set_data` and `uv_loop_set_data`, already have
[pointer proofs](../../examples/c/pointer/readback.hthr).
The scalar rule leaves those proofs separate. A bit pattern alone does
not recover the allocation identity of a stored pointer.

The [heap operation](../../examples/c/update/heap.hthr) changes only the
member bytes, preserving the rest of the heap including pointers and
unknown bytes. [The source relation](../../examples/c/roundtrip/source.hthr)
checks the entire expanded caller and passes the post-state of the
assignment to the return expression. It admits precisely one result
and post-state. For a different caller one can instead use the
[separate call rule](../../examples/c/update/pair.hthr). It permits
different register states, code and return addresses as long as the
caller supplies the same object and preserves live allocations in between.
For this specific wrapper Heather [derives the intermediate facts](../../examples/c/roundtrip/forward.hthr)
from the entry state.

## How we linked two definitions from the same file

Both definitions are in `timer.c`. Selecting archive order would usually
choose both together. [The link driver](../../examples/c/update_clients.py)
checks each original object against its unique archive member. It
makes two copies. It renames all the other exported definitions in the
writer and only the setter in the reader. The two selected public names
and the wrapper source stay unchanged. GNU `objcopy` preserved every
original byte of the text section. It appended 11 zero bytes to
Clang's Windows section for alignment. The driver checks the permitted
end padding and compares the two linked bodies with the original bytes
again. The rest of the archive comes from the reader's build.

We used CMake Release, GNU C11, `-O3` and `-fno-strict-aliasing` for
libuv. The wrapper is a separate translation unit at `-O2`. Its compiler
consumes the same preprocessed file that supplies its proof. The Windows
builds used MinGW-w64 GCC and Clang targeting `x86_64-w64-windows-gnu`,
with the [same diagnostic choice](../../examples/c/README.md#repeat-the-libuv-experiment)
as the inventory. Windows executables ran under Wine.

The [runtime client](../../examples/c/update/client.c) initializes the
loop and timer through libuv, exercises 0 through 65,535 and seven
boundary or mixed-bit values including `UINT64_MAX`, and checks that a
separate data pointer survives. It observes the stop flag change from
0 to 1 and back to 0, then closes the timer and loop. All **1,048,688**
round trips passed. The machine theorem covers every 64-bit value.
Initialization, cleanup and the sequence in `main` were tested only.

## Which mistakes would this catch?

[Object controls](../../examples/c/update_checks.py) change the member
declaration, its offset, the assigned literal while retaining the old
machine store, and the getter name. [Caller controls](../../examples/c/roundtrip.py)
pass zero instead of the input, move the getter by one byte, and change
the register used to restore the pointer. The positive object
certificates are kept for the caller controls. Each control requires a
rejection at its intended declaration. We saw all seven rejections per
target. The complete caller files replayed with **29,993** arena entries
on Linux and **30,013** on Windows. Each contains all eight combinations,
the two setters per compiler and the corresponding timer getters.
Both replays had zero axioms and no unfinished or dependent entries.

[Run the comparison](../../examples/c/README.md#follow-a-store-through-a-linked-caller).
The generated `service` theorems state `RAX = incoming RSI` or
`RAX = incoming RDX` and the [complete postcondition](../../examples/c/roundtrip/result.hthr).
The trusted observations include preprocessing, selection of intervals,
agreement of external declarations, record membership, type and layout
probes, placement of the ranges in the linked file, actual loading and
the choice of ABI. The result uses Heather's model of sequential C for
these expressions and its x86 thread model. It makes no claim about
concurrent access, interrupt handlers or all of libuv.
