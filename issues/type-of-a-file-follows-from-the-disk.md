---
title: The type of an open file follows from the disk, so programs don't have to name it
status: open
labels: [library,ergonomics]
area: library
milestone: [none]
created: 2026-12-25
updated: 2026-12-25
---

`class Files<D, R>` has the type `R` of an open file as a parameter, so every program that opens a file names two types, and the reader has to find out that the second one follows from the first:

```heather
fn main<R: WholeLines, D: Files<R>, O: Write, E: Write>(args: List<Text>, out: &mut O, errors: &mut E, disk: &mut D) → Result<u8, Error>
```

With `impl` it is `disk: &mut impl Files<impl WholeLines>`. It could be `disk: &mut impl LineFiles`:

```heather
fn main(args: List<Text>, out: &mut impl Write, errors: &mut impl Write, disk: &mut impl LineFiles) → Result<u8, Error>
```

## What it takes

No change of the language. The type becomes a field of the class, and one instance says that it can be read. This checks today (tried on 2026-12-25, with the disk of `std::world::pretend`):

```heather
class Files<D: Type> {
    Opened: Type,
    read: Read<Opened>,
    open: &mut D → Text → Result<Opened, Error>,
    close: &mut D → Opened → Unit,
}
inst fn opened_reads<D: Files> → Read<D.Opened> { D.read }

fn the_read<A>(inst r: Read<A>) → Read<A> { r }
instance Files<Disk> { Opened := Input<Text>, read := the_read(), open := Disk::open, close := λ disk _ => disk }

// What `hgrep` asks for: files that come in whole lines.
class LineFiles<D: Files> { whole: WholeLines<D.Opened> }
inst fn opened_whole<D: LineFiles> → WholeLines<D.Opened> { D.whole }
```

- A `file` from `disk.open(name)` then has `next`, and a function with `impl LineFiles` can call one with `impl Files`.
- `read := the_read()` finds the instance. `read := _` doesn't, since a hole in a value isn't looked up as an instance.
- `LineFiles` can't be `extends Files<D>`: inside of the class, the instance for `D.Opened` isn't there yet.
- `Files<…>` is in 66 places in `lib/std/world`, `lib/x86/Thread` and `examples/world`. Theorems about a disk whose files are `Input<R>`, such as `Files::finds`, need another way to say that.

The other way is `class Files<D, out R>`, where the search for an instance finds `R`. A program still names two types then, unless it writes `impl Files<_>`. `out` is refused today ([closed issue](class-out-parameters.md), for the toolchain before this one).

## Done when

`main` of `examples/world/hgrep.hthr` names no type of a file, or the reason against it is written here.
