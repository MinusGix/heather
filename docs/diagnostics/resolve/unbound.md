# resolve/unbound

A name that nothing in scope declares: "unbound name `nth`", "unknown type
`Bool`", or an operator such as `+` that no constraint binder or
`designation` covers at this carrier.

## Usual causes

- A missing `import`: the declaration is in a module this file does not
  import. `import tactics;` brings the tactics into scope bare
  (`docs/proof-guide.md` §1).
- A method spelled as a free function: `xs.len()` is `List::len`, not `len`.
- A name declared later in a `section` or under another owner.

## What to do

- Search the library for the declaration and import its module.
- Qualify it: `List::nth`, `Nat::add_comm`.
