---
title: "An exported `memcmp` replaces the one of the C library, and a static program can crash before `main`"
status: open
labels: [native,cli,testing]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`crates/k1-cli/tests/objects.rs`, test `a_c_program_links_and_calls_proved_code`, exports `memchr` and `memcmp` from `lib/native/examples/buffers.hthr`. They take other arguments than the functions
of the same name in C. In the third variant, `-static`, the linker takes them for the C library's own calls too. glibc calls `memcmp` before `main`, in `fillin_rpath`, when it reads
`LD_LIBRARY_PATH` and finds two directories whose names have the same length. Then the program reads address 98 or so and stops with a segmentation fault:

    #0  memcmp ()
    #1  fillin_rpath.isra ()
    #2  _dl_init_paths ()
    #3  _dl_non_dynamic_init ()
    #4  __libc_init_first ()

`cargo test` sets `LD_LIBRARY_PATH`, and one of its directories is in the checkout. So the test passes or fails depending on how long the path of the checkout is. It fails on `master` (`68787615`) in a folder where
`target/debug/build/heather-sat-…/out` has 97 letters, as many as the folder of Rust's library.

Two things to do:

- **The test** gives its functions other names, or starts the program without `LD_LIBRARY_PATH`. The names are better, since the first one would only hide it.
- **`heather build --export`** warns about a name that the C library has, unless the type is the same. C reserves these names, also for programs that never include a header.

## Done when

The test passes in a checkout with such a path, and `heather build --export memcmp` says what may happen.
