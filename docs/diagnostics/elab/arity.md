# elab/arity

A declaration was given more or fewer arguments than it takes: "`Pair`
takes 2 argument(s), found 3", "`Vec` takes 1 type argument(s), 2 given",
"`Fin` takes exactly one index". The count is of the kind the message
names: value arguments, type arguments (`<…>`), indices, or fields given by
position.

## Usual causes

- A type argument written where it is inferred, or left out where nothing
  determines it (`Nil<Nat>` is one type argument, `List<Nat, Nat>` two).
- A constructor applied as if it had the fields of another, after a field
  was added or removed.
- Arguments meant for the result of a call given to the call itself:
  `f(a)(b)` against `f(a, b)` (`lint/nested-call` offers the merge when it
  is the same function).

## What to do

- Read the declaration's signature at its definition and count against it.
- An implicit argument is not counted: write it with `<…>` only where the
  declaration takes type arguments.
