# Agent instructions

Read [CLAUDE.md](CLAUDE.md) first, whichever agent you are. Its hard rails
(§1) hold for everyone: Rust tests only through `scripts/test`, every direct
`heather` run through `scripts/capped`, builds before the cap, no `cargo fmt`,
and no target folder shared between checkouts. Breaking the first two has taken
down the whole machine.

When a test fails, say whose failure it is. See
[CLAUDE.md §2](CLAUDE.md#2-testing-and-iteration-defaults).

Commit verified work without asking. Keep commits focused and leave unrelated
changes alone. Push only your own branch. The session that coordinates the
others reviews tested branches, merges them into `master` and pushes that.

When choosing work, run `scripts/issue queue`. Resume a named workstream
with `scripts/issue resume <id>`. Follow [the policy on practical use](docs/agent-policy.md#keeping-a-round-connected-to-use),
[craft, beauty and doubt](docs/agent-policy.md#craft-beauty-and-doubt),
and [work/README.md](work/README.md). Keep the freedom to make improvements
and aim for clear, idiomatic APIs rather than stopping at "compiles". Before
chasing more special cases, exercise a real caller and consider the shared
rule. At handoff, record evidence, remaining limitations and the next useful
step. Minus owns priority changes.

For Heather source conventions and formatting, see the [style guide](docs/style-guide.md).

For K1, start with the [CLI](crates/k1-cli/README.md) and
[proof guide](docs/proof-guide.md). Run `scripts/test` for the workspace,
including the promoted libraries. The tag `legacy-final-2026-12` preserves
the previous crate notes and authoring workflows.

For the kernel's rules see `docs/kernel/k1-spec.md` and
`docs/trust-base.md`.
