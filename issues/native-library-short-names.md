---
title: Importing the native compiler brings its helpers' short names into scope
status: closed
labels: [native,names,library]
area: heather-in-heather
created: 2026-12-22
updated: 2026-12-22
---

Importing `native::native` or `native::forms` to write `by read` also brings in the short names of the
compiler's own library: `left`, `inside`, `read`, `look`, `push`, `compute`, `before`, `Left`, `moved` and more.
A file that defines or imports one of them gets an error at the use, about a name that it never asked for. It
happened three times while writing the examples (`Right`, `before` and `Left`).

A user needs `Native`, `register native` and the forms. The rest should be under a namespace, or not be
exported by the module that users import.

## Done when

A file can import what `by read` needs, define its own `left`, `push` and `before`, and use them.

## Log

- 2026-12-22: Done. Everything in `lib/native` is in the namespace `Native`, except `Native` and `Linked`. A file that imports
  `native::native` and `native::forms` can use `left`, `push` or `Left` for its own. The native tests have such a file.
