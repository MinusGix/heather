# Which bytes belong to this C function?

Start with the [queue initializer](../record/README.md#check-libuvs-queue-initializer)
or [two ordinary files](../record/README.md#check-the-compiled-files).
In `proof/objects.hthr` (or `objects.hthr` for the second command),
search under `C::Object::Lift::Object0`. The input named `object`
is the entire object, including bytes outside the section.

| Step | ELF64 | Ordinary x86-64 COFF |
|---|---|---|
| Read the directory | [Parse the header and all section rows](elf.hthr). Check the section bounds and string-table index. | [Read the header and all section rows](coff.hthr). Check the section number, file bounds and string-table length. |
| Select code | [Prove the executable section, symbol table and both string tables](position.hthr). Read the associated relocation table when present. | Check the eight-byte `.text` name and the [four flag bits](bit.hthr) for code, COMDAT, extended relocation count and execute permission. Check the relocation bounds. |
| Identify the function | Parse all symbol entries. Check *every* offset where the name and its terminating zero match, even inside another string. Require exactly one matching function, with the requested binding, start and exact size. | [Check the primary symbols](search.hthr), skipping auxiliary rows. Check the function type, storage class, start and a **bounded interval**. The next symbol or section end is only an upper bound. |

Both use [the same certificate](../object/lift.hthr). Check for interfering relocations, the selected bytes and their [decoding](../decode/README.md). A [call](../record/bridge.hthr) additionally requires the declared binding and zero skip at entry.

[Python](../directory_proof.py) proposes byte groups for the existing
readers. `index` still concludes `Tables::read(abi, object, tables.index)
= Some(tables)`. `named` reads the section label at its recorded offset.
`position` checks the symbol. `untouched` checks relocations.
`contents` ties the instruction bytes to the object. `checked` joins
those facts with the actual instruction list. Look in `replay.roots`
and `slots.tsv` for what the second kernel checked.

## A leaf in a larger translation unit

Other functions in the same `.text` can contain calls and data references.
For [CN's range map](../select/README.md#check-two-functions-from-one-file),
`patches_read` reads every relocation row from the quoted file. The
[range check](../object/leaf.hthr) requires every supported four-byte patch
to lie outside the chosen interval, with an additional 15-byte margin
before an ELF REX_GOTPCRELX patch for instruction rewriting. It rejects
unrecognized relocation kinds. The controls try to claim that one byte
at the beginning of the first patch and at the end of the last is clear.

For a longer string table, [the search proof](candidates.hthr) checks the
first octet at **every** offset, then compares the complete name including
its terminator at each candidate. It proves equality to `Names::points`.
An ELF name may start inside a longer name. Starting only after NUL bytes
would miss suffixes and could hide a duplicate. The grouping of the
file into named pieces of 64 bytes changes neither the table nor its offsets.

## Keep the checks small

One [column proof](word.hthr) establishes little-endian reading for
any list of digits less than 256. [Rows](row.hthr) add the width
check for each column. A [block](rows.hthr) also requires the exact
row count and equality of the file suffix to the concatenated rows
and the remaining bytes. An out-of-range digit cannot stand for its
truncated byte. A missing section cannot disappear by moving the
start of the next block.

The [bit lemmas](bit.hthr) drop one low byte at a time or inspect a
bit within that byte. A quotient and remainder for a small digit
can be checked by multiplication, addition and bounds. This avoids
normalizing large constants in the reference kernel. The
[mask regression](masks.hthr) compares the new section predicate
for **all flags** and the label with the earlier hexadecimal constants
in the arena kernel.

### A name can fill eight bytes

Ordinary COFF puts a short name in two little-endian fields. The
name `activate` fills all eight bytes, with no terminating zero in
the record. [The name proof](name.hthr) uses each digit's bounds to
recover the quotient and remainder for writing the two fields back.
The existing reader appends a zero before looking for the end of
the name. If the first field is zero it follows the second field
into the string table instead. The queue initializer takes that path.

[Search](search.hthr) proves the result equal to
[`Binding::owners`](../object/inside.hthr) for every checked table,
section, name, binding, byte range and initial auxiliary count. The
proof accounts for all rows, including a label in the requested
interval, multiple matching symbols, or an auxiliary count that runs
past the end. The generator must still show that exactly one result
remains and that its start matches the claim.

The grouped ELF proof covers ordinary 64-byte section headers in
relocatable files with no program headers or patches to the text section.
The COFF proof handles ordinary `.text`. The existing direct reader
handles other supported layouts, including packaged functions separately.
`directory_read` identifies the grouped method. It says nothing about
the correctness of the proposed instruction effects. Those get their
own [schedule and execution checks](../record/README.md#what-the-caller-gets).

## Leave the code intact

With `--controls` the [metadata test](../directory_checks.py) flips
one bit at a time in a copy of the object, outside the checked instructions.
It demands a rejection at each intended theorem. A timeout or import
error fails the experiment.

| Changed fact | Four Linux objects | Six Windows objects |
|---|---:|---:|
| Machine, execute permission, symbol binding | 12 | 18 |
| Code, COMDAT and extended relocation count flags | – | 18 |
| Last byte of the function name | 4 | 6 |
| Total per ten-object experiment | 16 | 42 |

The tests use the direct readers against the changed files. They
would catch an omitted check even if the generator normally declines
to propose a proof for the altered object.

## Check the whole library

The [three-file example](../two_calls/README.md#link-the-three-files)
also supplies the final shared library. In `images.hthr`, open
`C::Object::Images::Image0`. Each different file appears once.
`recover` [proves](file.hthr) that converting back to natural numbers
recovers every octet, including bytes the parser never examines.
`intact` connects that file to three definitions and a text region.

| Question | ELF64 | PE32+ |
| --- | --- | --- |
| What file is it? | [Parse the header and both header tables](dynamic.hthr). Require a shared object or PIE for x86-64. The page [alignment proof](segment.hthr) uses the file-to-virtual difference in pages. | [Read the DOS pointer, AMD64 header and optional header fields](portable.hthr). Require a DLL with no entry point. |
| Which bytes can execute? | [Match](../object/resolve.hthr) the selected `.text` to the sole executable load segment in address, offset, file and memory sizes. Require RX and no REL, RELA or RELR section. | [Read](section.hthr) `.text`, `.rdata` and `.pdata`. Check flags, bounds, file and page alignment and nonoverlap. Only exports and the exception directory may be present. |
| How do names become addresses? | [Look up](exports.hthr) a unique global function with default visibility in **each** of the regular and dynamic tables. The [offset search](offsets.hthr) includes suffixes inside strings. Both rows must agree on section, start and nonzero size. | [Follow](../identity/exports.hthr) each name pointer to its zero-based ordinal index, then to an address table entry. Check each requested name occurs once and every target is inside text. |
| Where does a function end? | Check its [symbol extent](shared.hthr) against the caller form or the corresponding callee body. | The export gives a start. Require space for the [decoded extent](../two_calls/placed.hthr) at that start. The export supplies no size. |

The [ELF](../record_elf.py) and [PE](../record_pe.py) generators
propose values. Each [test](../record_image_checks.py) repeats a
successful judgment after changing a byte outside `.text`. For example,
changing a PE ordinal leaves the code and the ordered list of names
intact but can redirect the call. On ELF, changing just the dynamic
symbol value leaves the ordinary symbol table intact.

These checks concern the directories the proof uses. They do not
validate all file contents or show that a loader or a dynamic symbol
resolver follows the checked tables. The execution theorem assumes
the specified bytes are present at a common bias. Windows unwind
records are located but their effects are outside the model.
