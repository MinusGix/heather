# Carry a record through two C functions

[`describe`](packet/before.c) fills a packet. [`advance`](packet/advance.c)
takes the packet under a new name and increments the length. We want
to know the contents after **both** calls.

| After `advance` | x86-64 Linux | x86-64 Windows | Reason |
|---|---|---|---|
| `packet->kind` | first `kind` | first `kind` | First write, second frame |
| `packet->data` | first `data` | first `data` | Same pointer, including null |
| `packet->length` | first `length` + 1 modulo 2⁶⁴ | first `length` + 1 modulo 2³² | The first write supplies the second read |
| Register for the record | RDX then RDI | R8 then RCX | Third argument then first |
| Offset and width of `length` | 8 and 8 | 4 and 4 | Ordinary field placement |

## Try it

Use the [record importer setup](README.md#check-the-compiled-files) and
a fresh output directory. Start with just the source files.

```sh
python3 examples/c/record_chain.py examples/c/record/packet/before.c \
  examples/c/record/packet/advance.c --out target/advance-proof
```

Add `--compile all` to check the two functions under five compilers and
target configurations. The program checks every combination with the
same ABI, including mixing GCC with Clang. It always requires both
kernels for every selected object.

```sh
python3 examples/c/record_chain.py examples/c/record/packet/before.c \
  examples/c/record/packet/advance.c --compile all --out target/advance-builds
```

To mix old objects with fresh compiles of both files, repeat
`--first-object` and `--second-object`. For example, use two existing
Linux objects from the run above without recompiling either one.

```sh
python3 examples/c/record_chain.py examples/c/record/packet/before.c \
  examples/c/record/packet/advance.c --model lp64 \
  --first-object target/advance-builds/first/linux-gcc-before.o \
  --second-object target/advance-builds/second/linux-clang-before.o \
  --out target/advance-existing
```

Try [`resize.c`](packet/resize.c) as the second file to replace the
length with the **second** function's argument. The environments are
independent even when parameter names coincide. Or try two increments.

```sh
python3 examples/c/record_chain.py examples/c/record/begin/before.c \
  examples/c/record/begin/after.c --out target/begin-twice
```

The last command calls each file once in sequence. For a comparison of
replacements starting from the same heap use [`record_edits.py`](README.md#infer-the-effect-of-a-replacement).

## What the proof establishes

See `chain.hthr` in the output. The generator proposes a proof from
the [two single-file contracts](../record_infer.py). Each file has its
own parser, declaration proof, typed inputs and object certificates.

* [`c_share`](../tactic/shared.hthr) uses the two parsed programs.
  Check a common list of declarations, a common struct tag, the entire
  leaf layout and an equality of actual C addresses. Derive write
  permission for the second call. Equal sizes alone are insufficient.
* [`c_follow`](../tactic/follow.hthr) checks that the second call gets
  **every** old value it needs. Selection looks up a typed field,
  including its path within the struct. The root may be renamed.
* [`c_chain`](../tactic/chain.hthr) checks the inputs and all the
  surviving results in one invocation. Each survivor needs a proof
  of its value in the first postcondition and separation from every
  second write.
* [`Chain::execute`](chain.hthr) runs the two parsed programs in order.
  The first output heap is the second input. The caller supplies a
  writable record and any counter values the **first** call reads.
  The [outcome](sequence.hthr) includes both successful evaluations,
  final typed reads and frames for all disjoint memory.

For the packet example, the proof of the common record and a single
application of `c_chain` work for all entry values. They mention no
numeric offsets and require no case split on the counter.

```heather
by c_chain(share(a, b, same),
    First::LP64::old.signature_of(First::LP64::declared),
    Second::LP64::old.signature_of(Second::LP64::declared))
```

## At a machine call site

The generated `Object0_then_Object6` connects Linux GCC's `describe` to
Linux Clang's `advance` in the `--compile all` example. Each
[call](stage.hthr) records the x86 instruction data requests, return,
and correspondence with the C heap. [`Chain::join`](handoff.hthr) uses
the first return's memory representation, propagates it through the
caller, then derives the second entry's C preconditions.

There is a concrete **caller obligation**. Starting from every first
return, the caller must reach the second entry with that code loaded,
its arguments in the correct registers, valid stack and write rights,
and all live allocation bytes unchanged. This allows changes to stack
space outside those allocations. The result includes both returns,
the surviving machine words and a projection back to the source
outcome. The two-object command leaves the intervening instructions
as a premise. [Read a third file](../two_calls/README.md#read-the-caller-too)
to derive both argument lists. To discharge the instruction-level obligation,
[supply the caller](../two_calls/README.md#link-the-three-files).
The conclusion then includes the return to `deliver`'s caller.

## Scope and tests

Use the straight-line [record subset](README.md#infer-a-contract-from-one-file)
with the same declarations and one destination per function. The
current automatic rule needs every counter in the second function to
have been written by the first. It conservatively declines unrelated
declaration lists even when the relevant definitions could be
compatible. No disjointness of distinct arguments is assumed.

[Seven negative proofs](../record_chain_checks.py) change the address,
declaration list, tag, selected member, starting counter, returned
pointer or preservation claim. The control checks the diagnostic at
the intended theorem and rejects a timeout or fuel limit as evidence.
Run `python3 examples/c/tactic_checks.py` with the proof tools built.

| First then second | Pairs | Named results | Entries in both kernels | Full arena |
|---|---:|---:|---:|---:|
| `describe` then `advance`, all builds | 13 | 187 | 15,421 | 30,206 |
| `begin` then the reordered `begin`, source | 0 | 33 | 1,890 | 7,384 |
| `begin` then the reordered `begin`, all builds | 13 | 191 | 15,451 | 30,260 |
| `describe` then `resize`, four first objects and two second objects | 4 | 122 | 15,077 | 30,002 |

All replays had zero gaps and axioms. Each 13-pair run consists of
2 × 2 Linux and 3 × 3 Windows target combinations. The Windows builds
use MinGW GCC, MinGW Clang and Clang targeting the MSVC ABI. The
`resize` test used fresh Linux and MinGW Clang builds of both files
and the existing Linux GCC and MSVC-target Clang `describe` objects.
