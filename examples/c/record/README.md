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
`Translation::declare` selects an interface for
the data model, and the [assignment compiler](../writes/resolve.hthr)
checks the body against that interface.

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
