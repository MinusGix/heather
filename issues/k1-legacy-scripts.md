---
title: Retire or port scripts that call the previous toolchain
status: open
labels: [k1,tooling]
area: infrastructure
milestone: [none]
created: 2026-12-21
updated: 2026-12-21
---

After the cutover these still call removed crates or commands:

- `scripts/fmt`, `scripts/perf`, `scripts/web-build` (`heather-cli`)
- `scripts/linked`, `scripts/lexer-probes` (`heather-linked`)
- `scripts/bench` (`heather-kernel`), `scripts/lib-closures` (`crates/cli`)
- `.heather/config.toml`, which the K1 CLI does not read

`CLAUDE.md` no longer tells anyone to run them. `scripts/capped` replaces the
`--limits dev` default that the config file used to supply.

Related gaps in the K1 CLI: it has no default cache, so a check that imports
`std` without `--cache` repeats all the work each time, and it needs
`--root lib` to find `std` from a checkout. `heather fmt` also joins short
blocks and whole `calc` chains onto one line, so most of `lib/` differs from
its output.
