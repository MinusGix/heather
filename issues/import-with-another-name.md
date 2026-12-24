---
title: Import a module under a short name
status: open
labels: [modules, syntax, lost-in-cutover]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Two modules with the same long path, or one name that is taken in both, need a short name for a module:

```heather
import std::core as c;
fn yes(b: c::Bool) → c::Bool { b }
```

```
error: unknown name `c::Bool`
```

The import is read, the `c` is dropped, and all names come in as without it. So a file that imports with
a name to avoid a clash gets the clash. The old checker had the form, and
`docs/kernel/k1-language-cut-list.md` keeps it: "Plain `import path [as alias];`".

- `import m as c;` brings in the names of `m` only as `c::name`.
- `c` is known in this file, and isn't exported.
- Instances of `m` are found as with any import.
- Until then the form is an error ([[forms-that-are-read-and-ignored]]).

The parser keeps it as `Surface::ImportAlias`. The names are resolved in `crates/k1-modules` and
`crates/elab-v2-arena/src/names.rs`.

It was used once in the old library. Files that import the x86 model beside `std` would use it, since both have a `Move`, an
`Add` and a `Nat`.

## Done when

The example checks, and `Bool` alone is an unknown name in it.
