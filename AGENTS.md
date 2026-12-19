# Agent instructions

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

Repository working notes live in `CLAUDE.md` (separating hard safety rails from
working defaults), with area notes beside the crates they cover
(`crates/elab/CLAUDE.md`, `crates/kernel/CLAUDE.md`, `crates/linked/CLAUDE.md`,
`perf/CLAUDE.md`).

If you are writing Heather proofs or library code, start with
`docs/proof-guide.md`.

For the living capability and research-tree map across Heather-in-Heather,
Verified Linux / drop-in `.o` replacement, Tactics, and downstream horizons,
see `docs/research-tree-map.md` — keep it updated and organized as waves and
milestones land. For the kernel's current type formers, subsumption map, and
open type-theory rule issues, see `docs/kernel/type-theory-ledger.md`.
