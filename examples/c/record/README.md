# Read declarations before comparing field updates

[syntax.hthr](syntax.hthr) reads a small preprocessed C17 translation unit.
Keep the specifiers, declarations, parameter names and statements together.
[Build the catalog](catalog.hthr) in source order. [Derive the inputs and
root objects](function.hthr) from the one defined function. The data model
belongs to the build. The source need not contain hardcoded offsets.

Each [schema](schema.hthr) has a computed layout equal to
[ordinary struct placement](layout.hthr). The proof checks alignment,
order, fit, stride, member identity and member count. Embedded records
keep their full extent including tail padding. Only the paths to scalar
leaves enter the assignment table. Accesses still need the
[resolver's](../writes/resolve.hthr) width, alignment and bounds checks,
and execution checks permissions on the actual heap.

For instance, the [two layout tests](schema_tests.hthr) compute these
positions from the same declarations. Offsets are in bytes.

| `struct Request` | x86-64 LP64 | x86-64 LLP64 |
|---|---:|---:|
| `status` (enum) | 0 | 0 |
| `active.count` (`unsigned long`) | 8 | 4 |
| `notify` (`void (*)(void)`) | 16 | 8 |
| `data` (`void *`) | 24 | 16 |
| Size | 32 | 24 |

The tests start from declaration trees. They exercise the checks on
incomplete types, type names and duplicate declarations separately from
the token reader. `advance` lets one proof reuse a checked prefix of
the catalog. [Stride](stride.hthr) proves a padding countdown computes
the same layout as the ordinary remainder calculation for **any** field
list, cursor and incoming alignment.

## Infer a contract from one file

If you already have an import, [ask a new question](ask.md) such as
`p->active.count == old + 1` or `keep p->data`. One session can check
several claims against the same files and objects.

To [pass the result to a second C function](chain.md), use
`record_chain.py`. It checks the shared record, the values read by
the next function and which earlier writes survive its return.
Add [`--caller`](../two_calls/README.md#link-the-three-files) to link
and execute the forwarding instructions in the proof as well.

Start with a preprocessed C function in the [supported fragment](#scope).
For example, [`describe`](packet/before.c) stores its arguments into
three fields of a packet. Run from the repository root with the
[usual tools](../README.md). Use a fresh output directory.

```sh
python3 examples/c/record_edits.py examples/c/record/packet/before.c \
  --infer --out target/packet-one
```

This reads one file and proves its effects for both data models
and arbitrary arguments and heaps. It creates no replacement claim.
Open `contracts.hthr` to see the typed values, the preconditions
and theorems. The report gives a short version under `contracts`.
The four-byte `kind` and eight-byte pointer have the same widths on
both models. `length` takes eight bytes on Linux and four on Windows.

To include actual machine code, give the compiler or an existing
object. The first command builds five objects. The second checks the
selected function in one of the same objects without recompiling it.

```sh
python3 examples/c/record_edits.py examples/c/record/packet/before.c \
  --infer --compile all --require-both --controls --out target/packet-builds
python3 examples/c/record_edits.py examples/c/record/packet/before.c \
  --infer --model lp64 --object target/packet-builds/linux-gcc-before.o \
  --require-both --out target/packet-existing
```

| File | What to look for |
| --- | --- |
| `comparison.hthr` | The input bytes, declarations, proposed layouts and `loads`. In a single-file proof `Old` names the only program. |
| `contracts.hthr` | [The proposed field values](../record_infer.py) and `Inferred::original`. [`c_named`](../tactic/named.hthr) checks every field against the loaded actions. `old_result` proves success and typed final reads under the stated premises. |
| `objects.hthr` | Object directory, bytes, instructions, request traces, effects and ABI proofs when an object is supplied. |
| `inferred.hthr` | [`c_dispatch`](#find-the-destination-from-the-c-signature) applies the contract to each object. `InferredCall::old_call` gives actual data requests and a return proof. |
| `report.json` | Input hashes and configurations, suggested field values, the names of the selected theorems, both replay results and rejected controls. The `entry` field identifies the final module. |

Python proposes the contract from the first body. Heather checks that
proposal against the file. A caller can inspect a proposed answer
before deciding whether it specifies the behavior they want. To check
an independently written expectation, use a [caller proof](#write-a-contract-with-no-offsets).
A successful run does not establish that the function satisfies an
unstated requirement.

The inference step supports distinct scalar fields of one destination
record. It handles arguments, callback and data pointers, record
addresses, enum constants, zero and unsigned increments or decrements.
Only counters require the old value of a field. The caller supplies a
live writable record. The compiled case also needs the ABI arguments,
loaded code, matching memory, stack separation and permissions described
[below](#find-the-destination-from-the-c-signature).
The general comparison still works independently of inference.

## Infer the effect of a replacement

```sh
python3 examples/c/record_edits.py examples/c/record/before.c \
  examples/c/record/after.c --infer --compile all --require-both --controls \
  --out target/inferred-edit
```

Now the file proof includes both loads, a [revision](#replace-the-body-of-a-complete-file)
and a shared contract. `Inferred::edited` transfers the first contract
to the second file. `InferredCall::new_call` applies it to the same
object as `old_call`. In the example the inferred prior value is
`prior1`, the input for the second assignment in the original body.
The returned count is `prior1 + 1` modulo 2⁶⁴ on LP64 or 2³² on LLP64.

| Experiment | Objects | Applications | Roots | Entries checked by both kernels | Rejected controls |
| --- | ---: | ---: | ---: | ---: | ---: |
| `describe`, original only | 5 | 5 | 82 | 14,810 | 91 |
| `activate`, original and edit | 10 | 20 | 186 | 15,311 | 172 |
| [`finish`](finish.c), original only | 5 | 5 | 82 | 14,993 | 91 |
| [`uv__queue_init`](#ask-only-for-the-two-links), original and edit | 10 | 20 | 184 | 15,349 | 154 |

For `describe` and `activate` these tests include 12 and 16 changes to the inferred contracts.
They omit one effect, replace one assigned value with an arbitrary
value of the same type or reverse a counter update. The original C
input remains fixed. All four selected proofs replayed with zero axioms
or gaps.

## Check a decrement through the third argument

```sh
python3 examples/c/record_edits.py examples/c/record/finish.c \
  --infer --compile all --require-both --controls --out target/finish
```

[`finish`](finish.c) takes two pointers to the same type of node. It
writes through `head`, the third argument, and installs `tail` as the
new `head->next`. It stores the enum argument in `head->state` and
decrements `head->pending` modulo 2³². Only the count needs an initial
value. If that value is zero the final count is 4,294,967,295.

The Windows address comes from `r8`. [GCC and Clang](../decode/README.md#separate-an-offset-from-an-immediate)
use different instructions for the decrement. The return contract
does not use either compiler's choice of instruction or store order.

## Ask whether the counter increased

The generated contract also updates a status, callback and pointer.
Suppose only the counter matters to this caller. [A source client](count.inc)
asks for the typed value `x + 1` in the output of `old_result`.

```heather
by c_result(Inferred::old_result(a, x, s, m, live, ⟨known, Triv⟩))
```

[`c_result`](../tactic/source_result.hthr) finds the matching selector
and typed value in the final reads. `known` supplies the old counter.
There is no need to count how many assignments come before it. The
following command tests both widths with no machine objects.

```sh
python3 examples/c/record_edits.py examples/c/record/before.c --infer \
  --client examples/c/record/count.inc --out target/count-source \
  --prove C::Source::Records::Comparison::LP64::count \
  --prove C::Source::Records::Comparison::LLP64::count
```

For [the compiled case](count_call.inc), supply the declared arguments
and call conditions. The whole proof body is

```heather
have call := InferredCall::old_call(a, x, v, s, map, interface, old.signature_of(declared), args);
by c_read_return(call.returns(own, m, start, live, ⟨known, Triv⟩))
```

[`c_read_return`](../tactic/read_result.hthr) keeps the full return
guarantee. Its `observed` component contains both a typed source read
and the same word in the returned machine memory. Use `c_observed(h)`
directly when you already have the final state and a proof `h` of
`Named::Finished`.

```sh
python3 examples/c/record_edits.py examples/c/record/before.c --infer \
  --compile all --require-both --out target/count-call \
  --client examples/c/record/count.inc \
  --client examples/c/record/count_imports.inc \
  --prove C::Source::Records::Comparison::LP64::count \
  --prove C::Source::Records::Comparison::LLP64::count \
  --each-object examples/c/record/count_call.inc --prove-each count_at_return
```

Both kernels checked the claim at both widths and on all five
objects. Changing `x + 1` to `x + 2` in the conclusions failed in all
seven cases. The [source regression](../record_checks.py) also tests
an incorrect argument, base object, field width and member name.

## Prove that a field survives a call

[`resize`](packet/resize.c) writes `p->length`. Does a caller retain
the packet's kind and its data pointer? State the request using the
names in the C declaration. Quote each selector so that the shell
leaves the arrow alone.

```sh
python3 examples/c/record_edits.py examples/c/record/packet/resize.c \
  --keep 'p->data' --keep 'p->kind' --compile all --require-both \
  --controls --out target/resize
```

`--keep` implies `--infer`. Omit `--compile all --require-both` to
check only the source. A preservation claim is conditional. If the
caller had a typed read of this field on entry, it gets the same read
on exit. No initial value is assumed for any other untouched field.
In particular this rule cannot manufacture an initialized pointer.

| Claim | LP64 position | LLP64 position | Result |
| --- | --- | --- | --- |
| `p->kind` retains its value | 0 to 3 | 0 to 3 | Proved |
| `p->data` retains its value | 16 to 23 | 8 to 15 | Proved |
| `p->length` retains its value | 8 to 15 | 4 to 7 | Rejected because the field is written |

Offsets in this table are inclusive. The proofs check the placements
from the file. A store of the original value could also leave a field
unchanged. That case requires reasoning about values. The rule here
proves disjointness from all writes.

* [`c_untouched`](../tactic/untouched.hthr) resolves the requested
  field and every destination against the same interface. It checks
  the field fits in the live record and avoids each written byte.
  [`Untouched::source`](untouched.hthr) uses the frame carried by
  [`Named::Done`](certified.hthr). Look for `old_keeps_0` in
  `contracts.hthr`.
* [`c_keep_return`](../tactic/keep_return.hthr) takes that same proof,
  the initial field, a writable source object and a machine return.
  The final memory representation gives the corresponding word in
  the returned machine state. [`Named::Keeps`](../tactic/keep_dispatch.hthr)
  retains the original call and its exact data accesses. Look for
  `old_keeps_0` in each object namespace of `inferred.hthr`.
* With a second C file the [revision proof](transfer.hthr) transports
  the disjointness proof. Both files have to agree on the interface
  and on the effects of the body. Each `new_keeps_0` uses the same
  caller premise as `old_keeps_0`.

The automatic rule works within the destination record. In
[`finish`](finish.c) the names `head` and `tail` might denote the same
node. `--keep 'tail->next'` would require a separate argument about
their relationship. [The tests](../record_checks.py) also try this
without the command-line guard. Heather refuses the proof.

### Keep a callback across an edit

The [original](begin/before.c) and [replacement](begin/after.c)
both set a status and increment the nested counter. The order differs.
The caller wants to keep both the handler and its context.

```sh
python3 examples/c/record_edits.py examples/c/record/begin/before.c \
  examples/c/record/begin/after.c --keep 'p->notify' --keep 'p->data' \
  --compile all --require-both --controls --out target/begin
```

| Check | Objects × sources | Preservation claims at return | Roots | Both kernels | Rejected controls |
| --- | ---: | ---: | ---: | ---: | ---: |
| `resize` | 5 × 1 | 10 | 96 | 14,833 entries | 80 |
| `begin` | 10 × 2 | 40 | 234 | 15,369 entries | 168 |

The controls include a false preservation claim for each written
field on each model. In the second example, the caller has to supply
the old counter. It needs the prior handler or context only when
asking to recover its value. No test for a particular pointer value
is built into either contract.

## Read the whole source file

[before.c](before.c) and [after.c](after.c) contain the two assignments
to pointers, an enum assignment and a postfix increment. The source
contains no includes. Save the common declarations and parameter names
as a `Header`. A proposal may include parentheses around the base or
the right-hand operand. It must account for every source byte, including
the whitespace around each token.

`by c_record_header(h := decls)` checks the forms of the declarations
and signature. The [rules for repeated phrases](../source/series.hthr)
prove where both fields and parameter lists must stop. The
[typedef rule](aliases.hthr) proves when the parser can retry a
`void *` after attempting to parse a function pointer.

For each file, [c_scan](../tactic/scan.hthr) proves the token stream.
Then [c_record](../tactic/record.hthr) uses the header and token
proofs to establish the result of the original parser.

```heather
theorem parsed: parse(Expanded::file) = Some(decls.define(Init::Phrase::statements(statements))) {
    by c_record(checked, scanned)
}
```

This is a syntactic claim. The following checks still matter.
`collect` resolves aliases and evaluates the explicit enum literals,
`Header::resolve` selects an interface for
the data model, and the [assignment compiler](../writes/resolve.hthr)
checks the body against that interface.

## Replace the body of a complete file

[Revision](edit.hthr) relates two **files** at one data model. Its
constructor requires the same declarations and function signature.
Both inputs must parse, and every assignment must resolve for every
choice of the scalar arguments. [prepare](../tactic/revision.hthr)
extracts the instructions from a successful compilation. With `old`
and `new` in hand, the proof for these two examples is

```heather
theorem same(a: Args): Store::Writes::Equivalent(old.actions(a), new.actions(a)) {
    by c_reorder
}
```

* `Revision::loads` proves both reads return instructions. Rejection
  of both inputs cannot prove a replacement.
* `Revision::result` allows the same arbitrary list of modeled actions
  before and after the function. For every space of allocations,
  argument binding and starting heap, both runs fail or both succeed.
  On success the final heaps agree at every address, including typed
  pointer fragments. A following action may depend on the edit.
* This relation observes heap contents and failure. It does not
  preserve the order of intermediate stores. It grants no permission
  to rearrange concurrent, atomic or volatile accesses.

[The alignment test](../writes/aligned.hthr) in the field resolver is
proved equal to the ordinary remainder check. Reducing division at
offset 24 was expensive enough for the Linux proof to exceed 200
million steps per declaration in the reference kernel. The countdown
also works when varying the field offset or type width.

## Compare two files

From the checkout root, use Clang with support for the selected x86-64
targets. Set `CLANG` if it has a version suffix. Use a fresh output directory.

```sh
cargo build --release -p heather-k1-cli
cargo build --release -p heather-k1-modules --example proof_slice
python3 examples/c/record_edits.py examples/c/record/before.c \
  examples/c/record/after.c --out target/record-edit --controls
```

Give the [driver](../record_edits.py) two preprocessed C files in the
fragment below. Keep the declarations and function signature, including
the parameter names. Use `--model lp64` for Linux or `--model llp64`
for Windows. The default runs both. The Windows measurements use Clang
with the GNU and MSVC target triples. This command needs no Windows SDK
and does not run Microsoft's compiler.

| File under `target/record-edit` | What to inspect |
|---|---|
| `comparison.hthr` | The exact inputs, inferred interfaces, declarations, layouts and proofs. `by c_record_body(w)` checks the assignments and reports the first unresolved assignment. `by c_reorder` proves the change legal. |
| `comparison/proof.k1` and `comparison/slots.tsv` | The declarations needed for the selected theorems and their positions. The driver replays this proof in both kernels. |
| `report.json` | Input hashes, Clang version, targets, layouts, theorem names in `replay.roots`, replay results and rejected claims. |
| `wrong.hthr` | With `--controls`, a false theorem for every size, alignment and member offset. Each changes one number by one. The example rejects nine per model. |

The [layout reader](../record_layout.py) proposes numbers from both files.
For every defined struct, [`Header::observe`](observe.hthr) checks its
size, alignment and the name and offset of each immediate member in
order. This includes untouched members and padding in nested structs.
Heather derives those answers from the declarations it read. A mismatch
stops the proof. The proof concerns the supplied text and the two data
models. Compiler output and the preprocessing step need separate checks.

## Prove a return for either source

The [calling convention](arguments.hthr) uses the declared parameter
order. On SysV the first six integer or pointer arguments arrive in
RDI, RSI, RDX, RCX, R8 and R9. On Win64 the first four arrive in RCX,
RDX, R8 and R9. These are the limits of this rule. A narrow parameter
constrains the low bits. The same record pointer supplies an address
and the value that the function can copy.

The [machine certificate](bridge.hthr) connects the name and
linkage of the declared function to the symbol in the object.
`Procedure::Entry` requires the first instruction at that symbol,
with no skipped bytes. `Verified::returns`
starts with a successful interpretation of the complete source file.
Give it an initial byte memory representing the source heap, the
register arguments, a valid call, the loaded bytes and the required
machine permissions. It proves that the function returns to the
caller and its new memory represents the entire resulting heap.
The proof also determines every machine write and checks the saved
registers. It makes no promise about a failed source execution.

`Machine::reuse` permits one more step. A machine proof for the new
body also serves the old file if every successful run of the old body
has a matching run of the new one.
[`c_schedule`](../tactic/README.md#move-an-increment-before-a-store)
relates the fields to the actual store order. The
[return tactic](../tactic/README.md#check-a-straight-line-return)
handles the instructions. A second application of `c_reorder` can
justify the source edit without rerunning the instruction proof.

## Check the compiled files

Use the [same build](#compare-two-files) with GNU binutils and the
compilers you want to test. This invocation builds both files at `-O2`
with five toolchains and checks each of the ten objects against **both**
source files.

```sh
python3 examples/c/record_edits.py examples/c/record/before.c \
  examples/c/record/after.c --out target/compiled-edit --compile all --require-both --controls
```

| `--compile` | Compiler | Calling convention | Bytes through `ret` for `activate`, before / after |
|---|---|---|---:|
| `linux-gcc` | GCC | SysV | 24 / 24 |
| `linux-clang` | Clang | SysV | 23 / 23 |
| `mingw-gcc` | MinGW GCC | Win64 | 23 / 23 |
| `mingw-clang` | Clang, GNU target | Win64 | 22 / 22 |
| `clang-msvc` | Clang, MSVC target | Win64 | 22 / 22 |

For this pair the [grouped instruction rules](../decode/README.md#check-a-change-to-a-field)
and [symbol proofs](../directory/README.md#a-name-can-fill-eight-bytes)
cover all ten objects. Both kernels replayed 158 named results including
20 source/object certificates, with 14,828 reachable entries, zero axioms
and no unfinished proofs. The full arena replay checked 29,490 entries.

Repeat `--compile` with individual names to select a subset. `all`
respects `--model`. The [builder](../record_build.py) accepts `GCC`,
`MINGW_CC`, `CLANG` and `--opt O1`, `O2`, `O3` or `Os`. The lengths above
are observations. A different compiler can produce a different schedule,
length or unsupported instruction.

For `clang-msvc`, the builder passes `-mno-incremental-linker-compatible`
(the effect of `clang-cl /Brepro`). This gives up incremental linking so
Clang can leave the COFF timestamp zero. The proof includes **every**
byte of the object. With Clang 22.1.8 on `finish.c` the four timestamp
bytes were the only difference between the two modes. To check an
existing build with any timestamp, provide one or more paths even if
their build history is unknown.

```sh
python3 examples/c/record_edits.py examples/c/record/before.c \
  examples/c/record/after.c --out target/existing-edit \
  --object target/compiled-edit/linux-gcc-before.o \
  --object target/compiled-edit/mingw-clang-after.o
```

The [instruction reader](../record_x86.py) proposes a straight line
of argument-relative stores or unit increments and decrements, followed
by `ret`. It also recognizes a register broadcast into a pair of
eight-byte fields. The [generator](../record_object.py) supplies each instruction
and the corresponding machine and source updates. Look for `old_file`
and `new_file` in `objects.hthr`. These are the two certificates to
which `Verified::returns` applies. They use the same machine proof.

Add `--require-both` to a command with `--compile` or `--object` to
require the two full certificates for **every** object in both kernels.
The command stops if it lacks a directory or instruction reader for
any object, or if either replay fails. The libuv example below always
requires this. Otherwise the driver reports the coverage per object.

* The full `objects.k1` replay in the arena kernel includes lookup of
  the named function, equality to the literal object bytes, decoding,
  the two certificates and the return theorem. ELF supplies a symbol
  size. For ordinary COFF the checked interval ends at `ret` within
  a symbol bound. For example, nine bytes after the MinGW GCC return
  were outside the proof.
* Both kernels check `objects/proof.k1`. The selected theorems cover
  the source comparison, calling convention capacity, field schedules,
  instruction paths, `Machine::reuse` and `Verified::source`. For a
  [fused store](../tactic/README.md#check-two-stores-fused-into-one)
  look for `placed` through the vector write and
  [`Straight::finish`](../writes/report_ret.hthr) for the return.
  The [program rule](#replay-every-call-with-one-program-rule)
  supplies execution from the checked path. On functions
  covered by [the block tactic](../decode/README.md#check-a-function-with-a-vector-store),
  `indexed_decode` is true and both kernels check the `assembled` and
  `decoded` theorems. Other instructions keep their direct arena proof.
  For [ordinary directories](../directory/README.md), `directory_read`
  is true. Both kernels check `index` and `named`. When both methods
  apply they also check `checked`, including the symbol interval,
  relocation clearance and body bytes. They also check `Program::rule`,
  `Verified::returns` and that object's `old_file` and `new_file`.
  See `replay.roots` in `report.json` for the exact list.
* `--controls` changes the claimed last byte, then moves the first
  destination by one byte in the proposed machine updates. Heather
  rejects that displacement independently against the instructions
  and against the source. For `activate` this gives 30 rejected
  claims in addition to the 18 layout checks. There are also 58
  rejected changes to object metadata with identical instructions,
  including a one-bit change to the final letter of `activate`.

The report records each object hash and, when building, the compiler
and command. An existing object needs a matching definition, with no
fixups in the checked instructions. The theorem concerns those bytes
under the stated load and call conditions. It cannot establish which
compiler or source text produced them.

### Check every data access

Each object's `accesses` in [the report](../record_build.py) lists
the direction, entry register, byte displacement and byte width of each
data request in order. The list is a [proposal](../record_access.py).
Use the `requests` theorem in `objects.hthr` for the checked statement.
For example, these were the results for the original files at `-O2`.
`R8(+8)` means an eight-byte read at offset eight from the first argument
(`rdi` on SysV, `rcx` on Win64). Every row ends with one more read,
`R8(rsp)`, for the return address.

| Source and ABI | GCC | Clang |
|---|---|---|
| `activate`, SysV | R8(+8), W8(+8), W4(+0), W8(+16), W8(+24) | W4(+0), R8(+8), W8(+8), W8(+16), W8(+24) |
| `activate`, Win64 | R4(+4), W4(+4), W4(+0), W8(+8), W8(+16) | W4(+0), R4(+4), W4(+4), W8(+8), W8(+16) |
| [`uv__queue_init`](#ask-only-for-the-two-links), both | W16(+0) | W8(+0), W8(+8) |

GCC lifted the increment above the status assignment. The change of
`unsigned long` width on Windows moves that increment by four bytes.
Swapping the two pointer assignments in the queue source reverses
Clang's stores and leaves GCC's one vector write unchanged.

[`c_requests`](../tactic/requests.hthr) computes a
[straight-line execution](../object/straight.hthr) using the x86 library's
instruction semantics for every stream of undefined values. It checks
[the data projection](../object/requests.hthr), including the return
read. The [path theorem](../object/accounted.hthr) keeps the full
obligations, including instruction features and the landing address.
The generated [`report`](../writes/reported.hthr) supplies the execution
used by the source-to-object certificate.

These are architectural memory requests in this semantics. The proof
says nothing about cache lines, speculative loads, bus transactions or
atomicity. It permits different orders and widths in different builds.
The 20 objects rejected 100 altered traces. Examples include hiding a
counter read, changing a displacement or width, swapping two operations
and describing one vector store as two scalar stores.

### Local functions

`static void`, `static inline void` and `inline static void` require
a **local** symbol. The parser retains the exact specifiers and both
files must use the same spelling. A plain `void` requires an external
symbol. The `inline` hint makes no promise about what a particular
optimizer will do at a call site.

An unused local function may vanish from the object. To keep a
callable copy, `--compile` appends a file-scope constant pointer to
it. The report gives that declaration in `suffix` and the hash of
the full compiler input in `input_sha256`. The source proof reads
the two original files. The extra declaration is outside the source
theorem. `--object` needs no such declaration if the symbol is
already present. In either case the machine proof covers a call
to the selected body. Inlined copies need their own checks.

## Write a contract with no offsets

For a complete single-record update you can start here. List each
effect once in [`Request::fields`](activate.hthr). The specification
chooses the names and values. The declaration supplies the layout.
For instance, these two entries have different input requirements.

```heather
(b"p->active.count", Named::Change::adjust(model.long_bytes(), true, x)),
(b"p->notify", Named::Change::set(Init::Input::pointer(b"void(void)", a.pointer(b"done")))),
```

Only the counter needs an old value. The [initial reads](initial.hthr)
take it from the exact member selected by the parser. A member on
another object cannot supply the input. The [final reads](final.hthr)
include the counter increased by one at the target width, the callback
argument, status 7 and a null data pointer.

[One proof](activate.inc) for the original body is

```heather
theorem activate_before: Request::Activates(model, Old::Expanded::file) {
    λ a x => by c_named(old.signature_of(declared), loads(a).left)
}
```

[`c_named`](../tactic/named.hthr) resolves each selector and checks
its type. [`Resolves`](named.hthr) pairs **every** entry with one
typed change in order. `c_contract` then proves that the actual
program implements those changes, even if independent writes were
scheduled differently. The rule also proves that one writable record
of the [declared size](writable.hthr) covers all these updates.
[`Request::execute`](activate.hthr) requires that region and one
initialized field. It gives a successful execution of the file and
the specified reads on the resulting heap.

The proof for the second file can use the first directly.

```heather
theorem activate_after: Request::Activates(model, New::Expanded::file) {
    λ a x => revision.certified(activate_before(a, x))
}
```

[`Revision::certified`](transfer.hthr) transports the field placements
and writable region along the common interface. It composes the first
contract's effects with the checked edit. Both files still have to
parse and load. There is no second search for a permutation of stores.
Use `revision.both(by c_named(old.signature_of(declared), loads(a).left))`
when the goal asks for both contracts together.

To try it with the two files on both data models, use the
[build instructions](#compare-two-files) and run

```sh
python3 examples/c/record_edits.py examples/c/record/before.c \
  examples/c/record/after.c --out target/named-source \
  --client examples/c/record/activate.inc \
  --prove C::Source::Records::Comparison::LP64::activate_before \
  --prove C::Source::Records::Comparison::LP64::activate_after \
  --prove C::Source::Records::Comparison::LLP64::activate_before \
  --prove C::Source::Records::Comparison::LLP64::activate_after
```

### Resolve a field once

When you supply a client, [the importer](../record_proof.py) collects
the distinct assignment targets in both bodies. For each one it proposes
a proof of the canonical spelling, for example `p->active.count`.
[`c_selector`](../tactic/selector.hthr) checks the bytes, tokens and
parse. Both files and both targets can use that theorem.

Then `c_located` checks a separate placement per interface. In this
example `p->active.count` has offset 8 and width 8 on LP64, offset 4
and width 4 on LLP64. The same spelling cannot by itself establish
either placement. [Tests](../record_checks.py) change the root, field,
offset, width and kind one at a time. Each proposed proof fails.
Other valid spellings, such as `(p) -> active.count`, can still be
resolved directly by the [ordinary selector rule](../tactic/member.hthr).

In a check of the ten objects and both bodies, the 20 caller proofs
took 774 million reference kernel steps between them, down from
2.97 billion when each repeated the lookup. Including all dependencies
and the new lookup proofs, the selected replay fell from 5.67 billion
to 3.13 billion steps. These counts measure the change to selector
lookup alone. They came from metering declarations with
`Draft::check_metered`. The two ordinary kernel replays check the
exported proof independently of those measurements.

### Check the same contract on a compiled object

```sh
python3 examples/c/record_edits.py examples/c/record/before.c \
  examples/c/record/after.c --out target/named-calls \
  --compile all --require-both --controls \
  --client examples/c/record/activate.inc \
  --client examples/c/record/activate_imports.inc \
  --each-object examples/c/record/activate_call.inc \
  --prove-each before --prove-each after
```

The [caller theorem](activate_call.hthr) refers to the same list
of changes and uses the same live record and initialized counter.
The first argument must address that record, and the second must
encode `done`. [`Ready`](ready.hthr) states the usual conditions on
the loaded code, stack, permissions and memory representation.
Its extra write permission and stack separation concern just the
[bytes of the named fields](field_bytes.hthr). They need no hand-written
list of addresses.

```heather
theorem before: Request::ByName(target, Old::Expanded::file, selected) {
    λ own v s a m map x start live init p done =>
        by c_named_call(old_file, activate_before(a, x), start, live, ⟨init, Triv⟩,
            ⟨p, Option::some_inj(done), Triv⟩, p)
}
```

[`c_named_call`](../tactic/named_call.hthr) proves that the complete
list of writable ranges exists. It checks that every logical update
fits inside one of them. The [return](service.hthr) relates
all four typed source values to the final machine words. It retains
the full [heap and ABI guarantees](fulfill.hthr). Use `Finished::keeps`
to read any machine range separate from all the named fields.
No callback runs in this function.

In the ten-object experiment the arena checked 29,901 entries. The
[20 applications](activate_call.inc) were among 178 roots selecting
15,195 entries. Both kernels checked those with zero axioms, unfinished
declarations or dependent gaps. The [object controls](#check-the-compiled-files)
rejected 156 changes. These proofs assume the actual argument and
loading conditions above. The operator `adjust` here describes one
unsigned increment or decrement. Multiple writes to the same field
need a sequential postcondition.

### Match the machine requests to the C fields

Here is the [entire check](activate_inspect.inc) for the first file
once the source contract and the compiled function are available.

```heather
theorem inspect_before(a: Args, x: BitVec(8 * model.long_bytes()), v: View):
    Named::Inspected(old_file, a, b"p", Request::fields(model, a, x),
        target.first(v), v, observed.events(v))
{
    by c_inspect(old_file, activate_before(a, x), observed.requests(v))
}
```

[`c_inspect`](../tactic/inspect.hthr) checks the [data trace](#check-every-data-access)
against the same decoded code as `old_file`. It derives the offsets and
widths from the C file. It checks **both inclusions** for each byte set.

| Data requests before the return read | Exact bytes relative to the first argument |
|---|---|
| `activate` reads | The nested `active.count` field, four or eight bytes depending on the ABI |
| `activate` writes | That field, `status`, `notify` and `data`. No byte of the four-byte gap after `status` on Linux |
| `uv__queue_init` reads | None |
| `uv__queue_init` writes | `next` and `prev`, even when one instruction writes both |

The [result](inspected.hthr) keeps the exact ordered trace. Only the
comparison with selectors forgets order, multiplicity and how stores
are split or combined. [`ExactBytes::physical`](inspected.hthr) transfers
a property of every selected byte to every requested byte.
`ExactBytes::fields` transfers facts in the other direction. A separate
`c_named_call` proof binds the first argument to the live object and
establishes the value and frame postconditions at return.

```sh
python3 examples/c/record_edits.py examples/c/record/before.c \
  examples/c/record/after.c --out target/inspected --compile all --require-both --controls \
  --client examples/c/record/activate.inc --client examples/c/record/inspect_imports.inc \
  --each-object examples/c/record/activate_call.inc --prove-each before --prove-each after \
  --each-object examples/c/record/activate_inspect.inc --prove-each inspect_before --prove-each inspect_after
```

This run selected 198 roots and their dependencies, 15,283 entries in all.
Both kernels checked them without axioms or gaps. The full arena replay
checked 30,001 entries. The [libuv command](#check-libuvs-queue-initializer)
also runs both checks by default.

### Prove that a wider store would cross padding

Suppose a replacement wanted one write covering `status` and
`active.count` up to the end of the counter. Would the caller's
[named permissions](#write-a-contract-with-no-offsets) cover it?

| Data model | Proposed write at the first argument | Result in both files |
|---|---|---|
| LP64 | 16 bytes | [`c_field_gap`](../tactic/field_cover.hthr) proves coverage impossible. Byte 4 is the first byte of padding. |
| LLP64 | 8 bytes | `c_field_cover` proves coverage. The counter starts at byte 4. |

[The four proofs](activate_prefix.inc) use the same source declarations
and field contracts as the return proofs. Neither the counter offset
nor the structure size is an input. The disputed offset `4` in the
negative proof is a checked witness. The conclusion rules out
[`Named::Includes`](includes.hthr) for every base address. It says
nothing about whether the caller might also authorize the padding
or whether this hypothetical instruction would compute the right values.

```sh
python3 examples/c/record_edits.py examples/c/record/before.c \
  examples/c/record/after.c --out target/record-prefix --controls \
  --client examples/c/record/activate.inc --client examples/c/record/activate_prefix.inc \
  --prove C::Source::Records::Comparison::LP64::activate_before \
  --prove C::Source::Records::Comparison::LP64::activate_after \
  --prove C::Source::Records::Comparison::LLP64::activate_before \
  --prove C::Source::Records::Comparison::LLP64::activate_after \
  --prove C::Source::Records::Comparison::LP64::old_prefix \
  --prove C::Source::Records::Comparison::LP64::new_prefix \
  --prove C::Source::Records::Comparison::LLP64::old_prefix \
  --prove C::Source::Records::Comparison::LLP64::new_prefix
```

Both kernels replayed 1,862 entries for the source proofs and the
coverage results. See [the interval argument](../tactic/README.md#find-the-missing-byte)
for the address bounds needed to turn a missing offset into a proof.

## Find the destination from the C signature

The [packet setter](packet/before.c) takes four arguments. Its
destination pointer is **third**. The [edit](packet/after.c) reverses
all three assignments. The [caller](packet_call.inc) writes the
following line once per source, with no register names, offsets, store
order or field widths.

```heather
by c_dispatch(old_file, describes(a), observed.requests(v))
```

The [contract](packet.inc) specifies the final values of `p->kind`,
`p->length` and `p->data` from the arguments. It uses the width of
`unsigned long` in the selected model. There is no premise on the
previous contents of any of those fields. The caller supplies the
argument binding for the declared parameters.

| What the compiler must implement | Linux x86-64 | Windows x64 |
| --- | --- | --- |
| `p` | RDX | R8 |
| `p->kind = kind` | 4 bytes from EDI at offset 0 | 4 bytes from ECX at offset 0 |
| `p->length = length` | 8 bytes from RSI at offset 8 | 4 bytes from EDX at offset 4 |
| `p->data = data` | 8 bytes from RCX at offset 16 | 8 bytes from R9 at offset 8 |
| Bytes following `kind` | Four padding bytes outside the write grant | Start of `length` |
| Return | Read 8 bytes at RSP | Read 8 bytes at RSP |

In particular the upper bits of a register holding a four-byte
argument are unconstrained. On Windows the instruction `4d 89 48 08`
[extends both registers](../decode/README.md#decode-an-argument-store).
It transfers R9 to the slot beginning at R8 + 8. The first two
arguments cannot supply the address of that slot.

```sh
python3 examples/c/record_edits.py examples/c/record/packet/before.c \
  examples/c/record/packet/after.c --out target/packet --compile all \
  --require-both --controls --client examples/c/record/packet.inc \
  --client examples/c/record/dispatch_imports.inc \
  --each-object examples/c/record/packet_call.inc --prove-each before --prove-each after
```

[`c_parameter`](../tactic/position.hthr) pairs the parameters with the
ABI registers in order. It checks that the chosen name designates a
record root. [The controls](../record_checks.py) put two parameters of
the same pointer type into the same signature. Selecting the register
for the other one fails even though their pointee types agree.

[`c_dispatch`](../tactic/dispatch.hthr) uses that address for two
different proofs. To apply [the result](dispatch.hthr), give it the
allocation space, the memory representation, the interface, a proof
that the source declares it and the actual argument binding.

* `accesses` describes the ordered data requests. The field reads
  cover the named counters exactly. The writes cover the named fields
  exactly, and the final stack read is separate. For `describe` the
  counter set is empty.
* `returns` needs the usual [entry conditions](ready.hthr), including
  loaded code, a valid call, a live writable C object, a matching
  memory and the named byte rights clear of the return word. Supply
  old values only for counter updates. It proves an eventual return,
  the typed values, the corresponding machine bytes and preservation
  outside the write set.

A single proof can therefore accept different instruction counts and
orders. Access order itself remains visible in `observed.events(v)`.
These examples concern sequential, ordinary memory and arguments
passed in registers.

We checked each object against both C files. The Windows builds use
MinGW GCC, MinGW Clang and Clang targeting the MSVC ABI. The Linux
builds use GCC and Clang. Two of the ten queue objects use the
[extracted definitions](#check-libuvs-queue-initializer).

| Function | Source and object pairs | Arena entries | Selected roots | Entries in both kernels | Rejected controls |
| --- | ---: | ---: | ---: | ---: | ---: |
| [`describe`](packet_call.inc) | 20 | 30,010 | 176 | 15,118 | 148 |
| [`activate`](activate_dispatch.inc) | 20 | 30,045 | 178 | 15,308 | 156 |
| [`uv__queue_init`](../queue_return.py) | 20 | 32,602 | 277 | 15,533 | 166 |

These are three runs with shared dependencies. The roots include the
applications along with their source and object certificates. Both
kernels checked the selected proofs with no axioms, unfinished
declarations or dependent gaps. All five compiler configurations for `describe` wrote
the fields in source order for each input, so all five machine traces
reversed the three writes after the edit. The same return contract
held for both orders.

## State a caller's contract once

Suppose a caller knows only the old count `x`. After `activate(p, done)`,
can it read all four fields? Does the gap after the enum change? Can it
depend on this when it replaces the old C body with the new one?

Start with the [field list](request_fields.hthr). Its widths depend on
the target. The order is the caller's choice. The [two source
proofs](contract.inc) use the parser and resolver for both files.
Adding a claim does not require modifying the importer.

```sh
python3 examples/c/record_edits.py examples/c/record/before.c \
  examples/c/record/after.c --out target/activate-source \
  --client examples/c/record/contract.inc \
  --prove C::Source::Records::Comparison::linux \
  --prove C::Source::Records::Comparison::windows
```

Next add the [return statement in Heather](request.hthr). The
[client](client.inc) imports it. The [two proofs](request.inc) see
the selected ABI as `target`, the exact code interval and features as
`selected`, and the two checked certificates as `old_file` and
`new_file`. This works for all five compiler choices above.

```sh
python3 examples/c/record_edits.py examples/c/record/before.c \
  examples/c/record/after.c --out target/activate-calls --compile all \
  --require-both --controls --client examples/c/record/client.inc \
  --each-object examples/c/record/request.inc --prove-each before --prove-each after
```

| What the caller supplies | What the proof gives back |
|---|---|
| A live writable `Request` with the counter initialized to `x` | Successful evaluation of the selected file and the resulting typed heap. The other three fields can be uninitialized. |
| Pointer to that record and `done` in the two ABI argument registers | Status 7, count `x + 1` modulo 2⁶⁴ on Linux or 2³² on Windows, the original second argument in `notify` and zero in `data`. This includes a null callback. |
| Sound permissions, loaded instructions, a valid call, and an initial byte representation of the heap | A machine execution through return, the ABI preservation facts and a representation of the new heap. |
| Write rights on the enum and on the counter through the end of the record, clear of the return slot | Memory outside those two ranges agrees with the input. On Linux bytes 4 through 7 keep their contents in both heaps. On Windows those bytes hold the counter. |

The initial conditions are quantified in `Request::Returns`.
[`c_contract` and `c_fulfill`](../tactic/README.md#state-what-a-caller-can-read)
discharge the layout, schedule, store and range obligations. The
postcondition reads the memory in the **return state**. Nothing here
executes a callback or establishes that an arbitrary callback is safe.

`--client` supplies common imports and declarations. Give `--prove` a full
declaration name. `--each-object` supplies declarations within each
object's namespace. Give `--prove-each` a local name. Both selections
are repeatable. Inspect `client.hthr` and `client.roots` in `report.json`.
The driver checks that the requested roots belong to the supplied client modules,
includes them in the two kernel replays, and records the input hashes.
Read the statements too. A root can be any client declaration.

### Ask for fields by their C names

A caller can ask for the expressions it intends to read. For example,
the [same list](request_names.hthr) works on both layouts, even though
each pointer is at a different offset. Here `k` is the target's size
of `unsigned long` in bytes.

```heather
fn questions(k: ℕ, a: Args, x: BitVec(8 * k)) → Questions {
    [
        (b"p->active.count", Init::Input::unsigned(k, x + 1)),
        (b"p->notify", Init::Input::pointer(b"void(void)", a.pointer(b"done"))),
        (b"p->status", Init::Input::tag(b"state", 7)),
        (b"p->data", Init::Input::pointer(b"void", None)),
    ]
}
```

The [four proofs](names.inc) each take one line. For example,

```heather
theorem names_before: Request::Selects(model, Old::Expanded::file) {
    λ a x => by c_fields(old.signature_of(declared))
}
```

[`c_fields`](../tactic/select.hthr) checks the selectors against the
file's own declared interface. It proves that every requested location,
type and value occurs in the field contract. The [same resolver](../writes/resolve.hthr)
checks names on assignment targets and reads, including nested fields.
The underlying contract still needs its own proof, here `c_contract`.
[`Projects::read`](projections.hthr) turns this selection and a
successful contract into all the typed reads on the source heap.

To reuse the [previous return proof](request.inc), add the following
[step](answer.inc) for each object.

```heather
theorem read_before: Request::Ensures(target, selected, Request::Answer(target, Old::Expanded::file)) {
    Request::answer(names_before, before)
}
```

[`Request::answer`](request_answer.hthr) keeps all the earlier
guarantees. For each query, [`Observed`](readback.hthr) ties the
typed value in the final C heap to the word read from the final
machine memory at the mapped address. The pointer case uses the same
allocation map as the call, including its null encoding.

```sh
python3 examples/c/record_edits.py examples/c/record/before.c \
  examples/c/record/after.c --out target/activate-names --compile all \
  --require-both --controls --client examples/c/record/names.inc \
  --client examples/c/record/readback_imports.inc \
  --each-object examples/c/record/request.inc \
  --each-object examples/c/record/answer.inc \
  --prove-each read_before --prove-each read_after
```

Each `--client` gets its own module. The last one imports the earlier
ones and includes the `--each-object` bodies in order. Here the list
proofs live in `claims1.hthr`. Both kernels checked the 20 answers
among 158 selected roots and 15,096 reachable entries, including the
proofs for both source files and all ten objects. The full arena
replay checked 29,763 entries. All three replays had zero axioms,
unfinished declarations or dependent gaps.

[Compiler-free checks](../record_checks.py) also use two roots of
the same type. They distinguish `head->next` from `tail->next`, reject
a different pointer target and catch an enum substituted for a
four-byte unsigned field. To see a single query in isolation, try
[`c_member`](../tactic/member.hthr) with the signature and the
established source contract. A read can be a subset of the contract.
Reads of an untouched member need a fact about its initial contents
and a preservation proof.

### Time a proof edit

Build the [edit command](../tactic/README.md#edit-a-proof) and use the
two directories above. Each session loads its fixed dependencies once.
The source session needs no machine model.

```sh
cargo build --release -p heather-k1-modules --example proof_edit
python3 examples/c/record_trials.py target/activate-source --out target/try-source
python3 examples/c/record_trials.py target/activate-calls --out target/try-calls
```

[The experiment](../record_trials.py) times checks after one warm-up.
Each edit replaces all declarations in the client. The time covers
elaboration and arena checking. Startup, file I/O, export, negative
controls and the reference replay are separate. Both sessions end by
resubmitting the whole original client and comparing its export **byte
for byte** with the standalone proof.

One run with the release binaries gave the following wall times.
Other checks were running on the same machine.

| Edit | Shared entries | Startup | Successful edits | Median per edit | Rejections | Final repair |
|---|---:|---:|---:|---:|---:|---:|
| One order of all four field claims for both files on both models | 7,080 | 2.22 s | 24 | 63.5 ms | 12 | 85.7 ms |
| One file and one compiled object through return | 29,634 | 22.45 s | 20 | 201.2 ms | 50 | 1.34 s |

The source controls change one of the four values, omit the last change
or repeat the first. Each runs on both models. The machine controls
shift the entry, shorten the interval, supply the other file's
certificate, use the wrong register proof or omit the initialized
counter. Each runs on every object. The repair restores **all** claims
in the original client, including both files for all ten objects in
the second run.

The two kernels also checked the 48 combined source theorems (96 file
applications) in `orders/proof.k1` and the 20 machine applications
in the original `client/proof.k1`. The second replay selected 15,008
entries. These measurements concern edits to a contract or a proof.
Changing C or object bytes requires rechecking the affected imports.

### Time the named contracts

Use the outputs of [the named source](#write-a-contract-with-no-offsets)
and [object](#check-the-same-contract-on-a-compiled-object) commands.

```sh
python3 examples/c/record_trials.py target/named-source --out target/try-named
python3 examples/c/record_trials.py target/named-calls --out target/try-named-calls
```

The [same driver](../record_trials.py) identifies the client by its
contents, checks each module and object against the saved hashes,
and uses the same warm-up and repair checks. One run gave

| Edit | Shared entries | Startup | Successful edits | Median per edit | Rejections | Final repair |
|---|---:|---:|---:|---:|---:|---:|
| Order four named updates, both sources, both layouts | 7,211 | 2.00 s | 24 | 94.7 ms | 24 | 234 ms |
| Apply the named contract to one object and source | 29,787 | 23.90 s | 20 | 160.5 ms | 50 | 1.17 s |

For every ordering, `Revision::both` gives the two claims from one
search on each layout. Both kernels replayed all 48 paired proofs.
The named source controls change the spelling, type or value, reverse
the increment, drop the counter, duplicate a field or ask for the
wrong writable object. Each has to fail in the proof of the contract.
The machine controls are the same five per object as above. The final
repair exported the same bytes as a standalone build in each session.
These times include other activity on the machine and vary across runs.

### Time the access proofs

Start from [the four claims per object](#match-the-machine-requests-to-the-c-fields).

```sh
python3 examples/c/record_trials.py target/inspected --out target/try-inspected
```

In one run, the editor loaded 29,941 shared entries in 21.23 seconds.
After a warm-up it checked 40 separate buffers, each containing the
target, selected program and one theorem. The median was 139.7 ms.
The table separates the two operations in this run.

| Check one source against one object | Original, median of 10 | Edit, median of 10 | All 20, median |
|---|---:|---:|---:|
| Return and read back the fields | 148.5 ms | 153.2 ms | 150.4 ms |
| Compare the read and write sets | 103.9 ms | 98.3 ms | 102.6 ms |

These measure warm elaboration and arena checking. The loaded source,
objects and machine proofs stayed fixed. [The inclusion checks](../tactic/README.md#find-the-missing-byte)
share the calculation of each address relative to a common origin. On a one-byte shift of the claimed record,
the four Linux cases identified a read at byte 8 from the argument
register. The six Windows cases identified byte 4.

The trial verified the error for all 80 bad edits. In addition to the
five changes per object above it shifted the base, removed all events,
and supplied the other source's contract to the inspection. The repair
with all 40 theorems took 1.08 seconds to check. Its export matched
the standalone proof byte for byte. Export and reference replay are
outside these timings.

### Time a complete caller proof

The [packet example](#find-the-destination-from-the-c-signature) and
the [counter example](activate_dispatch.inc) use identical
[`c_dispatch`](../tactic/dispatch.hthr) rules. To compare their costs,
build `target/packet` above and run the following commands.

```sh
python3 examples/c/record_edits.py examples/c/record/before.c \
  examples/c/record/after.c --out target/dispatch --compile all \
  --require-both --controls --client examples/c/record/activate.inc \
  --client examples/c/record/dispatch_imports.inc \
  --each-object examples/c/record/activate_dispatch.inc --prove-each before --prove-each after
python3 examples/c/record_trials.py target/dispatch --out target/dispatch-edits
python3 examples/c/record_trials.py target/packet --out target/packet-edits
```

Each [trial](../record_trials.py) checks that the two source files have
distinct hashes and reversed lists of field destinations. The editor
keeps the source, object and contract proofs loaded, then checks one
application at a time. Each application proves both exact access sets
and the return. These are warm arena measurements. The full reference
replay is a separate check.

| Example | Shared entries | Open | Applications | Median edit | Rejected edits | Repair and export |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `activate` | 30,005 | 20.18 s | 20 | 161.5 ms | 70 | 1.15 s |
| `describe` | 29,970 | 21.71 s | 20 | 107.9 ms | 70 | 0.46 s |

The controls change the offset, extent, source file, parameter, event
list, field list or source certificate. Both final exports matched the
original standalone checks byte for byte. The edit counts are separate
from the incorrect layout, metadata and trace checks above.

## Check libuv's queue initializer

Run at the repository root with a fresh output directory. Set `LIBUV` to
a checkout of libuv. The [driver](../queue_init.py) needs GCC and Clang,
plus MinGW GCC and headers for Windows. Use `--model lp64` to run the
Linux part alone. Set `CLANG` and `MINGW_CC` to select the executables.

```sh
python3 examples/c/queue_init.py "$LIBUV" --sysroot /usr/x86_64-w64-mingw32 \
  --out target/queue-init --controls
```

The client includes `uv.h` and `queue.h` and takes the address of
`uv__queue_init`. The compiler checks size, alignment and both field
positions. Preprocess with each compiler, exchange the two statement
lines, check that exchanging them again restores every byte, then compile
both **complete preprocessed files** at `-O2`. The report records exact
spans. Every build must supply identical node and function definitions
for a given order. Heather reads those two definitions, joined by
whitespace, and checks **each object against both orders**.

| x86-64 target and compiler | Input | Objects | Local function including return |
|---|---|---:|---|
| Linux GCC 14.2 | Full | 2 | 13 bytes, one vector store |
| Linux Clang 22 | Full | 2 | 8 bytes, two scalar stores |
| MinGW GCC 14 | Full | 2 | 13 bytes, one vector store |
| MinGW Clang 22 | Full | 2 | 8 bytes, two scalar stores |
| Clang 22, MSVC target | Extracted definitions | 2 | 8 bytes, two scalar stores |

These results use libuv `1cfa32ff59c076ffb6ed735bbc8c18361558661f`.
The last row uses neither Microsoft's compiler nor its SDK. See
[the fusion proof](../tactic/README.md#check-two-stores-fused-into-one)
for the relation between one 16-byte write and two pointer updates.
The result concerns final contents in sequential execution. It makes
no atomicity guarantee.

`report.json` ties the saved compiler inputs to `proof/report.json`.
The offsets into the preprocessed headers, compiler commands and hashes
are external evidence. The source theorem begins at `before.c` and
`after.c`, the object theorem at the saved ELF or COFF bytes. The
selected local symbol is checked even when other uses are inlined.
See [the queue proof](../queue/README.md) for actual inlined code in
the worker.

### What the caller gets

Open `proof/client.hthr`. For each of the ten objects, `before` and
`after` prove the same [call specification](../queue/initialized.hthr)
for the two source files. The 20 applications include a Linux binary
called with its argument in `rdi` and Windows calls using `rcx`. A
compiler that eliminates or merges stores must still establish the
actual updates and their ordering.

| Caller supplies | Proof gives on return |
|---|---|
| The ordinary call and processor conditions, the checked interval loaded at the PC, and the required CPU features | Execution reaches the saved return address with the stack advanced by eight, preserved registers and direction flag clear |
| A live writable queue record, queue layout and matching address in the first argument register | The [loaded C definition](../queue/initialize.hthr) succeeds. The exact output heap satisfies `Ring(w, out, q, [])` |
| An initial machine memory representing the source heap, with arbitrary old link values | The two 64-bit words at `q` and `q + 8` both equal `q`. The new memory represents the output heap |
| A writable 16-byte machine region separate from the return slot | Every separate source region and every separate machine range retains its prior contents |

There is no hypothesis that the two links already agree, that a source
execution succeeds or that the machine will return. The
[source tactic](../tactic/README.md#prove-a-useful-postcondition-for-both-files)
checks the proposed effect independently of the comparison between files.
The [machine tactic](../tactic/README.md#keep-the-return-slot-and-other-memory-intact)
checks the bounds of every issued write.

### Ask only for the two links

A second proof of each of those same calls uses the
[one-argument initializer contract](initializer.hthr). Its
[entire field list](../queue/empty_links.hthr) is

```heather
let link := Records::Named::Change::set(Init::Input::pointer(b"uv__queue", Some(a.base(b"q"))));
[(b"q->prev", link), (b"q->next", link)]
```

The caller does not name a layout, a size or an initial value for
either link. `old_links` checks this specification against the first
file. `new_links` transfers it through the revision. For each object,
`old_call` and `new_call` prove the two source reads and corresponding
machine values after return. [The generated proofs](../queue_return.py)
use [the same tactic as the four-argument setter](#find-the-destination-from-the-c-signature).

```heather
by c_dispatch(old_file, old_links(a), observed.requests(v))
```

I also ran [`--infer`](#infer-a-contract-from-one-file) separately on
each file with its own five objects. Both runs produced exactly these
two assignments, in opposite orders. The two kernels replayed 82 roots
for each file, covering 15,026 and 15,041 entries respectively. The
controls rejected 85 changes per file. The paired run above proposes
the contract once and proves that it transfers to the other file.

The caller specializes this rule to the declared interface and the
argument `q`. Its `accesses` component relates the two logical pointer
updates to the bytes the instructions write. For GCC, the separate [instruction proof](../tactic/fuse.hthr)
combines their permissions for the vector store. The ring proof above
gives the abstract data structure invariant.

### Replay every call with one program rule

Both kernels check all 20 calls through the saved return address.
Each result starts with a literal source file and the bytes of an
object. The proof checks [symbol lookup](../directory/README.md),
linkage, extent, relocation clearance, the [instruction bytes and
decoding](../decode/README.md), and the execution path. There is no
assumption that the compiler was correct or that the program rule holds.

The generated files expose the steps separately. The `_with` results
let a client reuse a proof for its instruction list. The final results
discharge that premise.

| In the generated files | What was checked | Kernel |
|---|---|---|
| `objects.hthr`, `old_with` and `new_with` | The source and object certificates for any proof of [`Program::Rule(lines)`](../object/follow.hthr) for those instructions | Both |
| `client.hthr`, `before_with` and `after_with` | All 20 complete caller postconditions under that same rule | Both |
| `old_dispatch` and `new_dispatch` | Joint call and request proof with `q` resolved by name. `old_call` and `new_call` apply it to a live queue | Both |
| `inspect_before` and `inspect_after` | [Exact request bytes for both source contracts](#match-the-machine-requests-to-the-c-fields) | Both |
| `Program::rule` | Supply the rule for arbitrary code using the library theorem [`Program::follow`](../../../lib/x86/Thread/Program.hthr) | Both |
| `old_file`, `new_file`, `before` and `after` | Apply that rule, leaving only the caller premises above | Both |

The rule converts a placed, decoded program and a proof of all its
path obligations into `Eventually`. It works for every placement,
start state and postcondition. It knows nothing about queues or C.
Including the field contracts, the arena replayed 32,602 entries
in `proof/client.k1`. The 277 named results in `proof/report.json`
select 15,533 entries in `proof/client/proof.k1`. Both kernels replayed
that file with zero axioms, unfinished declarations or dependent gaps.
Inspect `proof/client/slots.tsv` to see which declarations support the
proof. The [cost breakdown](../../../issues/small-kernel-c-loops.md#the-machine-rule-for-a-complete-call)
includes a command to measure the general x86 result separately.

The 166 negative checks change one claim at a time. Eight change a
layout observation. Thirty change a code byte or displace an update
against the path or source. Fifty alter the data trace.
Fifty-eight change the file header,
section flags, symbol name or binding. Fourteen duplicate a write, use the
wrong argument or shift the function entry. Six change the named contract
on the two data models by substituting null, repeating a selector or
changing a pointer's target type while keeping its width.

## Scope

* Select LP64 or LLP64 with natural alignment, four-byte enums and
  eight-byte data and function pointers. Enums here have explicit
  nonnegative values that fit in `int`. No packed structs, bit-fields,
  unions, flexible arrays or short-enum switches.
* Declare a record tag before embedding the complete record. Forward
  declarations and self-pointers work. Typedefs can name unsigned
  integers, records, supported pointers, enums and the single callback
  type. Tags and ordinary names are separate. The grammar excludes
  shadowing and many legal C declarators.
* One `void` definition takes at least one pointer to a complete record.
  Each record pointer argument supplies an object address, also used
  when the pointer occurs as a value. Callback and `void *` inputs can
  be null. Unsigned inputs take the low bits at the declared width.
  Model an enum input with its representation on the selected target.
* The [assignment language](../writes/README.md) works on four- and
  eight-byte scalar leaves. Narrower fields can affect layout.
  The tag check distinguishes pointer targets and enum types. Unsigned
  assignments use equal widths. There are no implicit pointer casts,
  calls, concurrent accesses or observable intermediate stores.

Other files in this directory cover [record queries](query.hthr),
[setters](setter.hthr) and [zlib layouts](zlib_layout.hthr).
