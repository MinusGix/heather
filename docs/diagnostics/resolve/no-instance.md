# resolve/no-instance

No instance answers a class constraint (`Add<Nat, …>`, `DecEq<T>`,
`Decide<P>`). The message prints the search: each candidate it tried and
why it was refused.

## Usual causes

- The instance is in a module this file does not import.
- The type has no instance yet: `generate decidable_eq(T);` (`import derive;`)
  gives a new type `DecEq<T>`, and a type with parameters needs instances
  for them (`docs/proof-guide.md` §2).
- An argument's type is not what it looks like (an unreduced alias, a
  different carrier), so no instance's head matches.

## What to do

- Read the last refused candidate in the search: it is usually the one you
  meant, with the reason it did not apply.
- Classes: `docs/language/classes/README.md`.
