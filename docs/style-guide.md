# Heather style guide

Run `heather fmt --write <file-or-directory>` before submitting Heather code.
Its output is authoritative. Use `heather fmt --check` with the same paths
to check without writing.

## File layout

Start with a short `//` module header explaining the file's purpose. Group
imports together, then leave one blank line before the first declaration.
Separate declarations by one blank line, including inside namespaces.
End the file with a single newline.

```heather
// A table entry pairs a natural key with its stored value.
import std::num;

struct Entry {
    key: Nat,
    value: Nat,
}

namespace Entry {
    fn empty(k: Nat) → Entry { Entry { key: k, value: 0 } }

    fn read(e: Entry) → Nat { e.value }
}
```

Indent four spaces per level. Give each field, variant or method of a
`struct`, `inductive`, `codata` or `class` its own line. Empty bodies can
use `{}`. Use `→` for return types and function types. Use a colon before
a theorem's goal. Skip manual alignment padding. The formatter has no
line-width limit.

## Names and construction

- Use `UpperCamelCase` for types, inductives, structs and classes.
- Use `snake_case` for functions, methods, values and locals.
- Use lowercase `true` and `false` for `Bool`. Write `False` or `⊥` for
  propositional bottom. Avoid raw `Empty` as a proof target for falsehood.
- Put constructors and methods in `namespace Type { ... }`. Prefer
  `XorFilter::empty`, `SwissTable::has`, `Bool::xor` and `Nat::pred` over
  `type_foo` free functions.
- Construct structs with `Type { field: expr }` or `Type::mk`. Avoid
  `MkFoo` names. Spell out the first field's colon even for one field.

## Proofs and comments

Try `by decide` for closed decidable goals and `by grind` for facts that
follow from the local context. Use `by omega`, `by ring`, `by abel` or
`by linarith` for the corresponding arithmetic or algebraic reasoning.
Prefer these to repetitive `match` or `J` proofs. Give intermediate facts
meaningful names and keep each proof block focused on one step.

Use brief `//` comments above key types and public APIs. State invariants,
preconditions and surprising choices. Use a trailing comment for a detail
specific to one field or step. Omit comments that repeat the code.
