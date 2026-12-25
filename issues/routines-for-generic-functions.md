---
title: heather build can't make a generic function a routine
status: closed
labels: [native,optimizer]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-25
---

`heather build` makes a function a routine of its own if the proof about its caller would be too long. It can't do that for a generic function, and then the program is refused, although the reader takes all of it.

**The smallest example.** This is what the choice writes, and it is no statement about one function, since `W` is open:

```heather
fn twice<W: Write>(out: &mut W, t: Text) → Result<Unit, Error> {
    out.write(t)?;
    out.write(t)
}

fn twice::native → Native(twice) { by read }
```

    two instances fit here, one from `std::world::output` and one from `std::world::terminal`,
    because nothing says yet which type is meant in `Write::<?0>`. Write the type

**What it would have to write,** tried by hand: the function with the types of this call, and an equation by which the reader finds it.

```heather
fn twice_out(out: &mut Output, t: Text) → Result<Unit, Error> { twice(&mut out, t) }

fn twice_out::native → Native(twice_out) { by read }

register native twice_out::native;

theorem twice_is(out: Output, t: Text): twice(out, t) = twice_out(out, t) { Refl() }

register native twice_is;
```

Then `twice` is called, and not written into its caller. `Errors::digits` and `Errors::told` in [routines.hthr](../lib/native/routines.hthr) are made in the same way.

**Where it matters:** `cat` with `print_file<R: Read, D: Files<R>, O: Write>`, as in [cat.hthr](../examples/world/cat.hthr). With its message in pieces it is read completely, and the proof takes more than 100 million steps. With this equation for `print_file` at `StandardDisk` and `Output` it compiles, to 4991 bytes. With `print_file` for these types from the start, the choice does it alone.

**Which types?** Those of the calls in the program after `main` got its things. A function that is called with two kinds of types gets two routines.

## Done when

`cat` of `examples/world/cat.hthr`, with `write_error` in place of the joined text, compiles without a word about routines.

## Closed on 2026-12-25

It does, to 4924 bytes. No wrapper and no equation is needed: the reader takes a generic function with its types, `Native(twice<Output>)`, also if it calls itself, and `heather build` finds the types in the elaborated program. How is in [compiler-design.md](../docs/native/compiler-design.md#which-functions-are-routines). The tests are `a_generic_function_is_a_routine_for_each_of_its_types` and the program `cat` in `crates/k1-cli/tests/objects.rs`.
