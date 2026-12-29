# Getting started

Heather runs on x86-64 Linux. You need stable Rust, GCC and the mold linker.
From the repository root, build the checker and check a file:

```console
$ cargo build --release -p heather-k1-cli
$ target/release/heather check examples/first-steps/add.hthr
examples/first-steps/add.hthr: checked 4 declarations in 1 file (1.93 ms)
```

`heather --help` lists the commands, and `heather check --help` the options.
This page uses the files of the repository. To write your own, start
[a project](#a-project-of-your-own).

## A first file

This is [`add.hthr`](../../examples/first-steps/add.hthr):

```heather
fn add(m: Nat, n: Nat) -> Nat {
    match m {
        Zero => n,
        Succ(k) => Succ(add(k, n)),
    }
}

fn double(n: Nat) -> Nat {
    add(n, n)
}

// Both sides compute to 4.
theorem two_plus_two(): add(2, 2) == 4 {
    Refl()
}

// `n` is a variable, so this needs induction: the `Succ` case uses the
// theorem on the smaller number, and `rw` rewrites with it.
theorem add_zero(n: Nat): add(n, 0) == n {
    match n {
        Zero => Refl(),
        Succ(k) => {
            have step: Succ(add(k, 0)) == Succ(k) = by rw(add_zero(k));
            step
        },
    }
}
```

`fn` declarations are transparent and may compute. `theorem` declarations are
checked and then kept opaque. `Refl()` proves an equality when both sides
compute to the same value. A declaration can use the ones above it and, in a
`match` on its own argument, itself on a smaller value.

[`language_tour.hthr`](examples/language_tour.hthr) also shows lists, generic
functions and structs.

## Using the library

`import std::num;` loads arithmetic on numbers. Every file can import `std`,
wherever the file is. `omega` proves linear arithmetic from the hypotheses in
scope. Here one is missing:

```heather
import std::num;

// Does not check: nothing says that `lo <= hi`, so `omega` has no proof.
// `omega_fixed.hthr` adds the missing hypothesis.
theorem middle_is_inside(lo, hi, mid: Nat, h: 2 * mid <= lo + hi): mid <= hi {
    by omega
}
```

The error gives numbers that satisfy the hypotheses but not the goal:

```console
$ target/release/heather check examples/first-steps/omega_broken.hthr
examples/first-steps/omega_broken.hthr:6:5: error: omega: counterexample to mid <= hi [hi = 0, lo = 2, mid = 1]
    by omega
    ^^^^^^^^
```

With `ordered: lo <= hi` as a hypothesis, it checks:

```console
$ target/release/heather check examples/first-steps/omega_fixed.hthr
```

While writing a proof, put `?goal` where you are stuck. Heather prints what
is left to prove and what you can use:

```console
$ target/release/heather check examples/first-steps/hole.hthr
examples/first-steps/hole.hthr:5:5: error: unsolved hole `?goal`
    ?goal
    ^^^^^
goal: a < b + 1
context:
  a: Nat
  b: Nat
  h: a < b
```

[`sums.hthr`](../../examples/first-steps/sums.hthr)
shows that twice 0 + 1 + … + n is n(n + 1), by induction and `ring`.

```console
$ target/release/heather check examples/first-steps/sums.hthr
```

## Imports and names

Imports come before every declaration. A module is a `.hthr` file, named by
its path. `std::num` is `std/num.hthr` in Heather's library. In a project,
`shapes::circle` is `src/shapes/circle.hthr`. For a file that is in no project,
paths start from its own directory. `self::helper` is a file next to the
importing one, and `super::helper` is one directory up.

An import makes the module's declarations available by name. If two imported
modules declare the same name, using that name is an error that lists both.
Write the full path, such as `std::num::bounded::fits`, or choose one with
`import std::num::bounded::{fits};`. Your own declarations take precedence
over imported ones.

## A program

A file with a `fn main` is a program. This is [`hello.hthr`](../../examples/first-steps/hello.hthr):

```heather
import std::world;

fn main(out: &mut impl Write) → Result<Unit, Error> { out.write(b"Hello!\n") }
```

```console
$ target/release/heather run examples/first-steps/hello.hthr
Hello!
```

`write` says whether it worked, and `main` passes that on. If it didn't, the program says why, `hello: no space left`, and its exit status is 1.
`main` can also take the arguments, an input and more, such as `fn main(args: List<Text>, input: &mut impl Read, out: &mut impl Write)`
([all of it](../../crates/k1-cli/README.md#building-a-program)). `heather build hello.hthr` keeps
the program as a file, `hello`.

The compiler is written in Heather and proved correct, so the machine code does what the function says.
The first time, Heather checks the compiler's own proofs. That takes a minute or
so, and is kept in `~/.cache/heather` for all your projects.

## Calling a function from C

`heather build` also compiles functions to an object file with a C header, with a
proof for all arguments. `sum.hthr` adds up a list of `u64`:

```console
$ mkdir -p target/first-steps
$ target/release/heather build examples/first-steps/sum.hthr --export sum --obj target/first-steps/sum.o --header target/first-steps/sum.h
$ cc -Itarget/first-steps examples/first-steps/main.c target/first-steps/sum.o -o target/first-steps/sum
$ target/first-steps/sum
sum = 42
```

The
[CLI guide](../../crates/k1-cli/README.md#building-a-c-callable-object) describes
the types an exported function can use, and what can't be compiled yet.

## Formatting and editor support

```console
$ target/release/heather fmt examples/first-steps/add.hthr
$ target/release/heather fmt --check lib/std/core.hthr
```

`fmt` prints the formatted file, and `fmt --write` replaces it. The repository
contains a Zed extension under `editors/zed`. Comments begin with `//` and
continue to the end of the line.

## A project of your own

Let your shell find `heather`, leave the repository, and make a project:

```console
$ export PATH="$PWD/target/release:$PATH"
$ cd ..
$ heather new hello
Created hello. Next:

  cd hello
  heather check
  heather run main::sum 10,20,12

The program and its proof are in src/main.hthr.
$ cd hello
$ heather check
$ heather run main::sum 10,20,12
42
```

`src/main.hthr` has a loop that adds up a list, and a theorem that it is right for
all lists. Change either one, and `heather check` shows whether they still agree.
It finds the project from any folder in it, checks every file under `src`, and
keeps what it checked, so the next check is quick. `heather run` compiles the
function to machine code and calls it, and needs no other compiler. `heather watch` checks again
whenever you save. `heather init` makes a project of a folder you already have.

`heather build` compiles the functions that `heather.toml` lists, for C:

```console
$ heather build
Compiling for x86-64 (x86-64-v1), which every 64-bit x86 processor since 2003 can run.
Proved: the function in the object file does what the one in Heather says, for all arguments, and the header matches the C99/System V ABI.
docs/trust-base.md lists what is assumed about the C compiler, the linker and the system.
Assumed about the caller:
  sum: xs points to xs_length items that can be read, or xs_length is 0
wrote target/hello.o, target/hello.h (export sum)
```

Machine code needs values that a processor has: words such as `u64` and `u8`,
`Bool`, and lists of words. A `Nat` can be larger than any register, so a function
on `Nat` can be checked and proved, but not compiled. A function can also be
proved correct and still be one that Heather can't compile yet. The message then
says what stands in the way.
