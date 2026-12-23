<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/images/heather-logo-dark.png">
    <source media="(prefers-color-scheme: light)" srcset="docs/images/heather-logo-light.png">
    <img alt="Heather" src="docs/images/heather-logo-light.png" width="560">
  </picture>
</p>

**Heather** is a dependently typed systems programming language and theorem prover.
The K1 toolchain checks programs and proofs, replays serialized declarations
and builds C-callable objects. The workspace retains K0 as an independent
kernel and includes the K1-to-K0 checker.

## Try Heather

Use stable Rust with the 2024 edition, GCC and the mold linker on x86-64 Linux.
From a checkout:

```sh
cargo build --release -p heather-k1-cli
target/release/heather check examples/first-steps/add.hthr
target/release/heather check --deny-axioms lib/std/num.hthr
```

The first check covers a small [program and its proofs](examples/first-steps/add.hthr).
The second covers the [numeric library](lib/std/num.hthr).
`heather new hello` starts [a project of your own](book/src/getting-started.md#a-project-of-your-own)
anywhere, with a function and a proof about it.

Continue with [Getting started](book/src/getting-started.md), which writes a
proof, finds a mistake with `omega` and calls a Heather function from C.
[examples/first-steps](examples/first-steps) has the files. Most other
[examples](examples/README.md) need the previous toolchain.

The library is [`lib/std`](lib/std), and every file can import it. Start with
[core](lib/std/core.hthr), [num](lib/std/num.hthr), [data](lib/std/data.hthr)
and [tactic](lib/std/tactic.hthr). `heather --help` describes the commands and
the [CLI guide](crates/k1-cli/README.md) has more detail. `scripts/test` runs
the whole test suite.

## Project status

Read [what you trust](docs/trust-base.md) when Heather says something is proved.
See the [capability map](docs/research-tree-map.md), [cutover plan](docs/kernel/k1-cutover-plan.md)
and [work queue](work/README.md). The tag `legacy-final-2026-12` preserves the
previous compiler, libraries, examples and their original instructions.

## Licence

Heather is licensed under either of the [Apache License, Version 2.0](LICENSE-APACHE) or the [MIT license](LICENSE-MIT), at your option. The directories under `vendor/` are other people's work, or translations of it, and keep their own licences; [`THIRD-PARTY-NOTICES.md`](THIRD-PARTY-NOTICES.md) lists them.
