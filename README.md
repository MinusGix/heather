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

```sh
cargo build --release -p heather-k1-cli
target/release/heather check --cache target/k1-cache --deny-axioms \
  --root lib/std/core lib/std/core/when.hthr
scripts/test
```

Both `heather` and `heather-k1` run the same [CLI](crates/k1-cli/README.md).
Each library has its own import root. Use `when.hthr` for [core](lib/std/core)
and `entry.hthr` for [num](lib/std/num), [data](lib/std/data),
[tactic](lib/std/tactic), [tactic engines](lib/std/tactic_engines) and [c0](lib/c0).
For example, [num/entry.hthr](lib/std/num/entry.hthr) includes closed arithmetic
checks and a proof of `mul(2, 3) == 6`.

## Project status

Read [what you trust](docs/trust-base.md) when Heather says something is proved.
See the [capability map](docs/research-tree-map.md), [cutover plan](docs/kernel/k1-cutover-plan.md)
and [work queue](work/README.md). The tag `legacy-final-2026-12` preserves the
previous compiler, libraries, examples and their original instructions.

## Licence

Heather is licensed under either of the [Apache License, Version 2.0](LICENSE-APACHE) or the [MIT license](LICENSE-MIT), at your option. The directories under `vendor/` are other people's work, or translations of it, and keep their own licences; [`THIRD-PARTY-NOTICES.md`](THIRD-PARTY-NOTICES.md) lists them.
