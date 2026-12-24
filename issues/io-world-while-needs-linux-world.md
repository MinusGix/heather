---
title: A while over io::World needs import linux_world to recover the world's type
status: closed
labels: [ownership,io,elaboration]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-24
---

`io::World` is `def World: Type = Io` (lib/lang/ownership/io.hthr). A
`while` in an `owned fn` that assigns the world (any loop calling
`io::read(&mut w, …)`) fails in a module that does not also import
`linux_world`:

    error: the type of `w`, which this `while` assigns, could not be recovered: annotate it, `let mut w: T = …;`

The loop lowering recovers each assigned local's type after unfolding,
reaches `Io`, and cannot name it where `linux_world` is not imported. The
parameter's own spelling (`io::World`) is in scope. Workaround:
`import linux_world;` beside `import io;` (examples/owned-native/filters.hthr,
lib/_tests/lang/ownership/io_tests.hthr).

Wanted: the recovered type keeps the parameter's spelling, or is named
through the module that defines it whether or not it is imported.

## Log

- 2026-12-24: Closed: done. A while over a lent writer of any type checks; there is no world type to import. examples/compiler-sketch/world.hthr; tried `while i < n { w.write([1]); … }` with `W: Write`
