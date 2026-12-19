---
title: A declaration path's owner must be a type: no namespaces of their own
status: open
labels: [frontend,naming,ergonomics]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A declaration's path has at most one qualifier, and the qualifier must be a
type, a type former or a function in scope. There is no namespace that is
only a namespace. Lean has one, and the x86-64 model uses it: of its 7,798
names, about 3,100 sit under a prefix that is not a type. Most are `X86.Insn` (2,332)
and `X86.Decode` (373). Others are a namespace inside a type's
(`X86.Vmcb.Save.start`, where `Vmcb` is a type and `Vmcb.Save` is not) and
one of its own (`X86.VectorOf.debug`, `X86.Ieee.round`).

```heather
record Vmcb { a: Nat }
fn Vmcb::Save::start() → Nat { 0 }
// error: `Vmcb::Save::start` has more than one qualifier
fn VectorOf::debug() → Nat { 0 }
// error: `VectorOf` is not a type, a type former or a function in scope, so
// `VectorOf::debug` attaches to nothing
```

What the copy does now (`scripts/lean-import/translate.py`,
`heather_path`, and `lib/x86/README.md` §2):

- `X86.Insn` is not written at all. That works only because no name under it
  is also a name directly under `X86`, which `model_types.py` checks.
- In any other name, the longest prefix that is a type is the owner, and the
  rest is joined into one name with `_`: `Vmcb::Save_start`,
  `VectorOf_debug`, `Ieee_round`. The source's grouping is still there, but
  it is spelled into the name, and a reader cannot `open` it.

What would remove the workaround: a module-local namespace, or letting a path
have more than one qualifier when the qualifiers name no type. Either has to
say how a qualified name resolves when a type and a namespace share a prefix.
The Lean source's own rule is that a namespace may share a type's name and
its members are found by dot calls on values of the type.

## Log
