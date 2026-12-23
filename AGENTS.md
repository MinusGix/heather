# Agent instructions

Read [CLAUDE.md](CLAUDE.md) first, whichever agent you are. Its hard rails
(§1) hold for everyone: Rust tests only through `scripts/test`, every direct
`heather` run through `scripts/capped`, builds before the cap, no `cargo fmt`,
and no target folder shared between checkouts. Breaking the first two has taken
down the whole machine.

At session start, run `scripts/master-status` after fetching upstream.
Report the last verified green master commit and its age, or say when that
record is unavailable. A cache refresh alone says nothing about test results.
Put failures reproduced on master under **🔴 ALSO FAILING ON MASTER**, with
counts and the tested commit, separate from new regressions. Identify partial
checks, cold or warm caches, and incomplete runs when reporting results.

For this Heather checkout, you have standing permission to commit your
verified work locally without asking first. Keep commits focused and leave
unrelated changes alone. Ask before pushing unless the user requested it.

When choosing work, run `scripts/issue queue`. Resume a named workstream
with `scripts/issue resume <id>`. Follow [the policy on practical use](docs/agent-policy.md#keeping-a-round-connected-to-use)
and [work/README.md](work/README.md). Keep the freedom to make small
improvements. Before chasing more special cases, exercise a real caller
and consider the shared rule. At handoff, record evidence, remaining
limitations and the next useful step. Minus owns priority changes.

For Heather source conventions and formatting, see the [style guide](docs/style-guide.md).

For K1, start with the [CLI](crates/k1-cli/README.md) and
[proof guide](docs/proof-guide.md). Run `scripts/test` for the workspace,
including the promoted libraries. The tag `legacy-final-2026-12` preserves
the previous crate notes and authoring workflows.

For the living capability and research-tree map across Heather-in-Heather,
Verified Linux / drop-in `.o` replacement, Tactics, and downstream horizons,
see `docs/research-tree-map.md` — keep it updated and organized as waves and
milestones land. For the kernel's rules see `docs/kernel/k1-spec.md` and
`docs/trust-base.md`.
