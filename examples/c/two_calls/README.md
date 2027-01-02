# Follow a pointer through a compiled caller

Consider a caller that runs `describe(kind, length, p, data)` and then
`advance(p)`. Why can the second function increment the length the first
just stored? A [pair of C proofs](../record/chain.md) connects the two
heaps. We still have to show that the machine actually gets to that
second call with the right pointer and bytes.

[`Chain::drive`](drive.hthr) takes one [initial setup](setup.hthr) and
two checked machine implementations. Its conclusion is `Eventually`
from the outer entry to `Completed`. That includes the outer return PC
and stack pointer, nonvolatile state, both C results, both machine access
lists, the retained fields and a representation of the final heap.
The first call can clobber the incoming argument register.

| Caller form | Incoming third argument | Kept across `call` | Outgoing first argument | Bytes reserved below the saved register |
|---|---|---|---|---:|
| System V | RDX | RBX | RDI | 0 |
| Windows x64 | R8 | RBX | RCX | 32 |
| Windows x64 | R8 | RSI | RCX | 32 |

1. [Prepare](prepare.hthr) and [enter](enter.hthr) execute the spill, register transfer and direct `call`. The first function sees the incoming argument list. Its return slot holds the address of the next instruction.
2. [Access](access.hthr) derives separation for each written field from a proof about [live C bytes](../record/mapped.hthr). The first function returns with the saved register and outer return address intact in memory. Only bytes in the two exact field footprints need C data write permission.
3. [Restore](restore.hthr) uses `c_resident` for registers kept in place and reads the spilled word back. The [tail jump](tail.hthr) preserves the first result in memory. [`c_forward_record`](../tactic/forward_record.hthr) checks the source argument against the first signature and constructs the second function's entire argument list.
4. [Resume](../record/handoff.hthr) passes the actual first output heap into the second function. Its `ret` returns to the original caller. There is no second return-address push.

### Load the three functions together

[`Driver::load`](library.hthr) turns this into a theorem about one
executable text region at an arbitrary load bias. A static
[`Placed`](placed.hthr) proof checks the bytes of the caller and both
object slices, the decoded instructions, the return offset and both
destinations. At run time `Start` supplies the presence of that region,
the entry PC, the ABI, stack and code permissions, CPU features, valid
inputs and the C memory map. The two callee addresses and the saved
return address then follow from the placement proof.

The proof uses the particular instruction forms in [program.hthr](program.hthr).
It makes no claim about exception unwinding, a generic calling convention
or all possible compiler schedules.

## Read the caller too

The source-only command needs three preprocessed files. It checks the
caller from the first declaration to the closing brace. No machine
code is necessary. Use the [record setup](../record/README.md#check-the-compiled-files)
and a new output directory.

```sh
p=examples/c/record/packet
python3 examples/c/record_chain.py "$p/before.c" "$p/advance.c" \
  --caller "$p/deliver.c" --controls --out target/packet-outer
```

Open `caller.hthr` in the output directory.

| Proof | What it checks |
| --- | --- |
| [`c_scan_codes`](../tactic/README.md#check-each-byte-as-a-number) | The bytes give exactly this token sequence, including both prototypes. |
| [`c_route`](../tactic/route.hthr) | The [parser](../record/applications.hthr) reads the shared declarations, two prototypes, the wrapper signature and two calls. The [route](../record/route.hthr) checks both calls against the two definitions. |
| [`c_calls`](../tactic/calls.hthr) | The outer signature resolves to the first interface under the new name. The two inputs refer to the same typed record. |
| [`c_relabel`](../tactic/relabel.hthr) | Reuse the first callee's [checked parameters](../record/rename.hthr) and collected declarations. Test the wrapper's name against the parameters, typedefs and enum constants. |
| [`Forward::Run`](../record/forward.hthr) | One input environment and heap suffice. `advance` receives the address of the third formal in the caller. Its input heap is the actual output of `describe`. |
| [`Returned::source`](execution.hthr) | With a compiled caller, the outer machine return projects to the same source judgment. Both returns share their results with this projection. |

The caller proof is specialized to this calling pattern. The known
callee signatures make it possible to reject a reordered argument
list even if the argument types happen to match. The unary function's
parameter may have a different name. Its only argument is bound by
`Forward::single`. The proof takes no second environment or pointer
agreement from the user.

The two-model source run checked 34 named results with 1,977 entries
in both kernels at 40 million reference steps per declaration. The
arena checked all 7,460 entries. [The rejection
tests](../record_driver_checks.py) change a prototype, change the
signature, reorder arguments, redirect the pointer, reverse the
calls, omit or repeat a call, drop the closing brace or append an
extra token. Both models also reject a proof that supplies a separate
argument environment in place of the one derived from the caller.
They also reject a proposed wrapper name equal to the first callee's
record parameter. In the packet example `c_relabel` cuts the reference
cost of `calls` from 56,435,482 steps on LP64 and 53,843,275 on LLP64
to 1,109,626 steps on each model. This rule reuses the proof that a
parameter is a record pointer and that its layout has been resolved.

### Where the reference steps went

These are the same three C files and the same parser judgments.
The new [scan rule](../tactic/README.md#check-each-byte-as-a-number)
reuses numerical byte values. [`Keyword::checked`](../source/keywords.hthr)
proves that discarding words of unequal length gives the same
reserved-word test. The original grammar and its list of keywords
are unchanged. The new name rule uses one successful type check of
the callee. Both the old and new declarations checked without axioms.

| Declaration | Earlier steps | New steps |
| --- | ---: | ---: |
| `describe` declarations | 61,619,393 | 24,615,184 |
| `describe` scan | 116,687,350 | 7,057,972 |
| `describe` parse | 51,637,620 | 15,462,064 |
| `advance` declarations | 40,316,645 | 15,279,783 |
| `advance` scan | 70,155,655 | 3,783,045 |
| `advance` parse | 11,596,707 | 4,308,838 |
| `deliver` scan | 179,215,650 | 12,170,451 |
| `deliver` declarations and call arguments | 79,285,430 | 27,832,408 |
| `deliver` interface, LP64 | 56,435,482 | 1,109,626 |
| `deliver` interface, LLP64 | 53,843,275 | 1,109,626 |

The rows count reference checking steps per declaration. The entire
source selection including the generic lemmas used 383,746,987 steps.
For the smaller limit, run the following on the output of the
source-only command. Set `HEATHER` if the CLI is elsewhere.

```sh
CPU_SECONDS=1200 scripts/capped "${HEATHER:-target/release/heather}" \
  replay --json --fuel 40000000 target/packet-outer/caller/proof.k1
```

## Link the three files

Run from the repository root after the [record setup](../record/README.md#check-the-compiled-files).
The Linux link uses `ld.lld` and the Windows link uses `lld-link`.
Set `LD_LLD` and `LLD_LINK` for versioned executables. Start with one
`--compile linux-gcc` for a smaller experiment.

```sh
p=examples/c/record/packet
out=target/packet-linked
python3 examples/c/record_chain.py "$p/before.c" "$p/advance.c" \
  --caller "$p/deliver.c" --compile all --controls --out "$out"
```

The [caller](../record/packet/deliver.c) passes all four parameters to
[`describe`](../record/packet/before.c), then passes its third argument
alone to [`advance`](../record/packet/advance.c). The result is the
original `kind` and `data` and the supplied `length` plus one, modulo
2⁶⁴ or 2³². See [field widths and locations](../record/chain.md).
Choose one definition per file with common declarations. Use ordinary
external functions and repeat the two prototypes exactly. The caller
has the first function's parameters and the second takes just the
record pointer. The two functions may give the pointer different names.

The [builder](../record_driver.py) varies all three compilers independently
within an ABI. LLD binds local calls in the Linux shared object. The
Windows DLLs have no entry point and export all three functions. The
Windows choices are MinGW GCC, MinGW Clang and Clang targeting the MSVC
ABI. None of these runs uses Microsoft's `cl.exe`.

| Target | Triples | Distinct files | Caller forms | Returns observed | Rejected changes |
| --- | ---: | ---: | --- | ---: | ---: |
| Linux | 8 | 8 | 8 use RBX | 768 | 48 |
| Windows | 27 | 8 | 9 use RBX, 18 use RSI | 2,592 | 162 |

Look in `report.json` under `driver.libraries` for the three object IDs,
link command, file hash, text bytes, export addresses, relocations and
name of the theorem. In `driver.hthr` the proof for each library uses
the same [two tactics](../tactic/placed.hthr).

```hthr
by c_placed(caller0_decoded)
by c_linked(placed, chain(a, b, same), runObject0(a), runObject5(a, b))
```

A [negative check](../record_driver_checks.py) changes either
displacement, either destination or the first byte of either callee.
Each case has to fail at its own declaration with the expected reason.
Two builds of the text-region proof reproduced all 35 library hashes
and both proof files. After adding the caller parser, the 35 hashes
remained identical. They also matched after adding the library readers.

### Start at the library file

The theorem named `installed` takes the complete linked file and all
three C inputs. It [ties the names](installed.hthr) of the two
definitions to the parsed files, their PCs to the actual call and
jump, and their extents to the callee bodies. The outer definition
uses the caller's parsed name and the decoded routine's size. The
result includes `placed` and `returned`. The latter starts at the
[caller signature](interface.hthr) and proves the machine return.

In `images.hthr`, find the value of `driver.libraries[i].directory`
in the report. [Each directory proof](../directory/README.md#check-the-whole-library)
reads a single file. Identical libraries share that work. The proof
named by `driver.libraries[i].installed` in `driver.hthr` checks the
execution for that particular triple, even when two triples linked
to identical bytes.

| Check | Linux | Windows |
| --- | --- | --- |
| Directory | Executable load segment matches `.text`. Both symbol tables give the same address and size. | The name, ordinal and address tables give an RVA in `.text`. A PE export does not give a size. |
| Changes away from the instructions | Machine, segment flags, section flags, regular symbol size, dynamic value and spelling | Machine, import directory, section flags, address, ordinal and spelling |
| Rejected changes | 48 | 48 |

Each [mutation](../record_image_checks.py) includes its original
passing claim. Both kernels checked 332 named results with 16,954
entries and zero gaps or axioms, including the directories. The arena
checked all 35,161 entries. The reference limit was 250 million
steps per declaration. Checking just the 16 directory proofs and
their byte round trips took 1,264 entries in both kernels at a limit
of 40 million.

The proof assumes the specified text is present in memory. It does
not model the ELF or Windows loader.

### Check the caller object too

Find the theorem given by `driver.libraries[i].built` in
`driver.hthr`. Its [statement](built.hthr) combines three things.

* The installed library and the original machine return theorem.
* A [reconstruction of the caller](original.hthr) from the file in
  `driver.callers`. Both undefined symbols have the names of the
  parsed callees. Each relocation is on the four bytes immediately
  following its own opcode. The supplied addresses are the same two
  destinations proved in the final library.
* A [verified procedure](../record/bridge.hthr) for each callee.
  Its external entry, file, offset, length, features and decoded
  instructions have to be the ones used at the call.

In `relocated.hthr`, `original` includes an instance of
[`Reloc::Rebuilt`](../object/relocated.hthr).
`Original::changes` gives the address equation for each field and
equality to the input byte everywhere else. Compare the two fixups
in [the arithmetic proof](../object/direct_field.hthr). ELF64 uses
PLT32 and an explicit addend of −4. AMD64 COFF uses REL32, a zero
initial word and a base four bytes past the field. In both cases a
nonnegative encoded displacement must fit in 31 bits. The
[field rule](../object/replace.hthr) copies each intervening prefix
and supplies the next four bytes.

On the packet example there are five different caller reconstructions.
The two Windows Clang invocations produced the same object. The same
Linux Clang caller was placed at two different addresses. Both kernels
checked the five proofs together with their byte round trips and
`Original::changes` in 4,724 entries with a limit of 40 million
steps per declaration.

[Negative tests](../record_input_checks.py) leave the final library
alone and change each unresolved name, offset, relocation type,
symbol index and addend in the input. Both transfers are tested.
All 50 changes failed at their own declarations. Every changed
claim has a passing original.

The result checks these files together. It does not certify the
compiler, linker or provenance of the files. In particular the
inputs are preprocessed C. Exception unwinding, indirect calls,
import stubs, interposition and general linker relaxations remain
outside this example.

The combined run checked 378 named results in 17,456 entries with
both kernels, including both source-to-object proofs and the caller
object. The arena checked all 35,487 entries. Both had zero axioms
and zero unfinished declarations. All 35 library hashes matched
the earlier run.

## Check a saved build

Supply three object files and a library to skip compilation and linking.
For example, after the [full build](#link-the-three-files), check the
Linux GCC caller with two Clang functions.

```sh
python3 examples/c/record_chain.py "$p/before.c" "$p/advance.c" \
  --caller "$p/deliver.c" --model lp64 \
  --caller-object "$out/linux-gcc.o" \
  --first-object "$out/first/linux-clang-before.o" \
  --second-object "$out/second/linux-clang-before.o" \
  --library "$out/link3/driver.so" --out target/packet-reopened
```

Use `--model llp64` for Windows. In the same run, `link27/driver.dll`
uses `clang-msvc.o`, `first/mingw-gcc-before.o` and
`second/mingw-clang-before.o`. See `driver.libraries` and the object
labels in `report.json` for the pairing in your run. Clang still
checks source layouts, and the importer still uses objdump. No code
from the library runs during the proof. The output records hashes for
all seven files. The command rechecks the contents before writing the
receipt.

With both linkers unavailable, both kernels checked 67 named results
per example in 16,061 Linux and 15,967 Windows entries. The image
hashes, decoded caller forms and both destinations matched the builds.
A library needs exactly one compatible triple. Omit `--library` to
link new combinations of the supplied objects.

What if the object is different? The two Linux compilers emitted the
same instructions for `deliver` with equivalent fixups. Substituting
the Clang caller for the GCC caller still gave a checked proof for
`link3`. On Windows the other caller saves a different register.
Pairing the MinGW GCC caller with `link27` failed after relocation.
These checks establish compatibility with the selected code. They
cannot identify the producer of a byte sequence.

## Check a field on return

[Ask the live checker](../record/ask.md#ask-about-a-whole-caller)
to prove `p->length == length + 1` or `p->data == data` on the
selected builds. The answer concerns both the final C heap and the
bytes in machine memory after the two calls.

[Try a different callee](../record/ask.md#try-a-replacement-inside-the-caller)
with `replace first examples/c/record/packet/after.c`. This compares
the full C results and proves that memory at the existing machine
return also represents the edited result.

## Compare two linked versions

Keep the same caller and compile the [original](../record/packet/before.c)
and [reordered](../record/packet/after.c) definitions separately. Can the
two builds use different compilers, place their code at different
addresses and still return with the same C memory?

```sh
p=examples/c/record/packet
for version in before after
do
  python3 examples/c/record_chain.py "$p/$version.c" "$p/advance.c" \
    --caller "$p/deliver.c" --compile all --out "target/link-$version"
done
python3 examples/c/record_pair.py target/link-before target/link-after \
  --controls --out target/link-comparison
```

The last command works on [saved builds](#check-a-saved-build) too.
It checks the receipts and input hashes. It copies the generated
modules to two directories, renaming private declarations of the
second build and checking the quoted literals for equality before
and after renaming. It rechecks both sets of proofs together. Read
`pairs.hthr` and its two `all` theorems.

| Layout | Original links | Revised links | Pairs proved |
| --- | ---: | ---: | ---: |
| LP64, Linux x86-64 | 8 | 8 | 64 |
| LLP64, Windows x64 | 27 | 27 | 729 |

Each side independently chooses its caller, first callee and second
callee from the supported compilers. These counts include different
builds that produced identical bytes. An inductive type indexes the
links on each side. Theorems quantify over both indices and all
argument values. The work to construct the two families grows with
the **sum** of their sizes. There is no code-generation loop emitting
793 proofs.

1. [`Artifact`](artifact.hthr) carries the actual input object, linked
   image, placements, two certified callees and proof of the whole
   build. Each execution has its own machine entry conditions, including
   the load bias, stack, permissions, address map and representation of
   the initial C heap.
2. [`Edits::same`](paired.hthr) uses `c_reorder` proofs of the two
   revisions. When the input heaps agree pointwise on the same allocation
   space, both C evaluations fail together or their results agree at
   **every cell**. The second call gets the output of the first. Neither
   a second fresh heap nor a second unconstrained pointer is an input.
3. [`Edits::pair`](paired.hthr) uses the two machine entry proofs. It
   yields two `Eventually` results. For any two exits satisfying their
   respective postconditions, the C heaps represented on return agree.
   Pointers in those heaps may have different machine encodings.
   This does not equate all registers, traces, padding or stack contents.
   Comparing Linux and Windows to each other would need a separate
   relation for layout and integer width.

The two-kernel replay selected 18,809 entries with zero gaps or axioms.
The arena checked 37,369 entries in total. `--controls` separately
changes the first argument environment, the forwarded pointer and
the caller file on each layout. For a stronger negative case, remove
`p->data = data;` and check the new program on its own. This remains a
valid program. Comparing it to the original fails at `first_revision`
on both layouts. The [live prompt](../record/ask.md#prove-three-facts-at-one-return)
can instead prove `keep p->data` there.

In a separate execution check of the two full build sets, every
like-for-like rebuild changed the linked bytes inside `describe`.
The caller and `advance` objects remained identical. The export test
below observed 3,360 returns per set on Linux and Wine.

## Call the exports

Use the [packet test](../record/packet/observe.c) with these freshly
built libraries. On a Linux host, run the Windows half with Wine.

```sh
gcc -std=c17 -O2 "$p/observe.c" -ldl -o "$out/packet"
"$out/packet" "$out"/link*/driver.so
x86_64-w64-mingw32-gcc -std=c17 -O2 "$p/observe.c" -o "$out/packet.exe"
wine "$out/packet.exe" "$out"/link*/driver.dll
```

Each library runs 96 times. Four kinds, six lengths and four pointer
values include unsigned wraparound, null, a self pointer and a pointer
to a neighboring record. The three fields start with different values.
The harness checks the result and both neighbors after every return.
The execution sample is finite. The heap and argument proofs quantify
over all inputs satisfying the stated hypotheses.

## Replay cost

The direct [call-site rule](../object/call_step.hthr) uses `Mirrors::push`
to evaluate the stack write once. On the same reference kernel the
original declaration exhausted 250,000,000 steps. The replacement took
926,840. These are declaration checks, excluding imported dependencies.
The target and postcondition stayed the same.

Both kernels replayed the 13,581-entry dependency closure of `Chain::drive`,
`Joined::source` and `c_forward_record` with no gaps or axioms at a
40,000,000-step reference limit per declaration. The arena also checked
all 30,757 entries of that aggregate. [Regression tests](../record_chain_checks.py)
reject seven incorrect register claims and seven broken connections between
callees.

With the placement lemma and `Driver::load`, both kernels checked
13,641 entries at the same limit. The arena checked all 30,795 entries.
