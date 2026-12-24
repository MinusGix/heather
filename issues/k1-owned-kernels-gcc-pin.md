---
title: Make the owned-kernel tests independent of the installed GCC
status: closed
labels: [k1,native,tests]
area: heather-in-heather
milestone: [none]
created: 2026-12-21
updated: 2026-12-24
---

`scripts/test` cannot pass on a machine whose GCC is not 14.2.0. With GCC
16.2.0, `heather build --owned` works for `sum` only. The other 15 kernels
fail with `unsupported .text encoding`. The same happens with the binary built
from `d8e1bcc00`, before the front-door repair.
`crates/k1-owned/README.md` documents the pin.

Options are a pinned compiler in the development environment, a skip that the
suite reports when the version differs, or the planned decoder that does not
depend on the compiler version.

2026-12-23: GitHub's runner installs GCC 14.2.0 and failed all the same, `sum` included. Ubuntu builds GCC to mark
each function with `endbr64` by default. The kernels are now compiled with `-fcf-protection=none`. Whether that is
enough shows in the next run there. Machines with another GCC still fail.

2026-12-23: Minus chose the visible skip. The seven tests that need GCC 14.2.0 are ignored, with that as the reason, and the
kernels are deleted once the new compiler covers them ([[no-c-in-the-build]]).

## Log

- 2026-12-24: Closed: merged into [[no-c-in-the-build]]. The sixteen kernels go away with the C path
- 2026-12-24: The kernels and their tests are deleted
