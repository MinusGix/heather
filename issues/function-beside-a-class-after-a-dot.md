---
title: A function beside a class can't follow the dot of a value
status: open
labels: [frontend, elaboration, ergonomics]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

A class field can follow the dot of a value: `disk.open(name)` with `D: Files<R>`. A function that is built from the
fields can't, although it stands in the namespace of the class:

```heather
fn Files::found<R: Fetch, D: Files<R>>(disk: D, names: List<Text>) → List<Found> { … }

theorem t<R: Fetch, D: Files<R>>(disk: D): len(disk.found([])) = 0 { Refl() }
```

```
error: `D` has no `found`
```

`D.found(disk, [])` works, and so does `Files::found(disk, [])`. In Rust both kinds are called the same way, since a
trait has methods with a body.

The caller is [cat.hthr](../examples/world/cat.hthr): its theorems say `Files::found(disk, names)`, and
[the sketch](../docs/library/cat-after.hthr) says `disk.found(names)`.

## Where

- `Elab::bound_receiver` and `instance_receiver` (`crates/elab-v2-arena/src/bounds.rs`) find the class already, also by the
  functions in its namespace. `operation_of` then takes only fields.
- The value goes to the first written parameter whose type is the class's first parameter. For `Files::found` that is
  `disk: D`.
- If that parameter is `&mut`, the call changes the value before the dot, as `log.write(3)` does (`member_of` in
  `lend.rs`).
- What a type has itself goes first, and two classes with the same name are an error, as for fields.
