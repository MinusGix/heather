---
title: A perf diary and dashboard: what is slow now, and where it comes from
status: closed
labels: [tooling,performance,measurement,testing,meta]
area: infrastructure
created: 2026-09-17
updated: 2026-12-24
---

Every perf issue in the tracker opens with "re-measure first", and the
question a round asks before choosing a target — *what is slow now, and where
does it come from* — had no standing answer: the suite's per-binary timings
were an append-only file nobody read back, `--timings` tables were taken per
probe and thrown away, and the quiet-server diary (`scripts/bench-remote`)
went down with its server. Rounds picked at the slowness in front of them
([[elab-emits-normal-form-of-matched-type-argument]] is the record of where that ends, 2026-09-16).

`scripts/perf` owns the answer. `snapshot` records, in one dated JSON keyed by
environment (`local`/`furnace`): the latest suite run per lane from
`target/test-target-timings-<lane>.tsv`; a corpus of files each checked
through the release CLI **wait** (cold at the default gate width — what a
person sits through), **cold**, **warm** and **edit** (one trivial
declaration appended, restored afterwards) at width one with `--timings`; and
from those tables the run row's every phase and counter, the module rows and
the heaviest declarations. `report` prints the phase split, per-file
concentration (top-1/top-5 share, p50/p90/max) and the heaviest declarations
with deltas against the previous same-environment snapshot; `serve` is the
dashboard (`scripts/perf-web.html`: the same tables, phase stacks, and
per-file history with one line per environment). `perf/README.md` has the
rules: seconds within one environment, counts across; a diary, not a gate.

## What it assumes from elsewhere

- **[[perf-tracking-consistent-environment]]** owns where a *gate's* numbers
  come from. Assumed here: only that a dated environment-keyed diary is the
  agreed home for wall-clock numbers, and that `local` and `furnace` differ by
  a roughly uniform constant, so a family that departs from it is the signal.
- **[[perf-instrumentation-consolidation]]** owns the `--timings` columns.
  Assumed here: the column names in `scripts/timings`, read by name.
- **[[check-single-item-measurement]]** would make a per-declaration probe
  cheap; the snapshot measures whole files and does not need it.

## Open

- The furnace has no snapshot yet; the first one gives the local/furnace
  constant per family. Taking one is `furnace run -- bash -c 'cargo build
  --release -p heather-cli && scripts/perf snapshot --env furnace'`, and the
  JSON has to come back with the checkout (the furnace `/work` dir is not
  the repo).
- The suite section reads the runner's history; a snapshot taken on a box
  that has not run `scripts/test` has none, and says so.
- `wait` is the only mode at the default width. If the parallel gate's
  scaling per file becomes the question, a width sweep is a flag away.

## Log

- 2026-09-17: 2026-09-17: Landed: `scripts/perf` (snapshot / report / list / serve),
  `scripts/perf-web.html`, `perf/README.md`, a CLAUDE.md pointer; first
  desktop snapshot `perf/snapshots/2026-09-17T182332Z-local.json` (quick
  corpus: omega, nat, calc_parser; width-one attribution plus a width-8 wait).
  What the first reading says, so the next perf round starts from it:

  - **The suite** (full lane, 2026-09-16): 201 binaries, 1422 s summed at width
    one; one binary is 179 s (`showcase_calculator`) and the next seven are
    50–69 s each — the x86 shards, certgen, parser_library, the cli bin tests.
    The top eight are 42% of the sum.
  - **Cold, corpus total**: kernel gate 59%, decl_body 13%, merkle_walk 6%,
    decl_emit 5%, everything else ≤4%. The gate share per file is 55–60% for
    omega and the showcase and 21% for nat. So on today's tree the kernel is
    still the majority of a cold check and the elaborator's body walk is the
    largest single non-gate phase; the **merkle walk being 6% of cold (16% of
    a width-8 wait, 2.2 s on the showcase's root module alone)** is the
    cheapest-looking surprise and has no issue.
  - **Concentration**: the showcase's top declaration is 22% of its cold time
    and its top five are 39% (`parser_primitives::complete_post` 11.1 s of
    53.8 s, then `close_body`, `number_grammar`, `factor_body`, `expr_body`);
    omega's top five are 49% (the cutsat lemmas); nat is flat. p90 per
    declaration is 21 ms (omega) / 62 ms (showcase) against a 1–1.5 ms median:
    the cost is in a handful of items, not a constant factor.
  - **Warm is not replay for the showcase**: 12.5 s unchanged versus 0.2 s for
    omega, because its image is over the 16 M node budget and gets rejected,
    rebuilt and re-published every run — filed as
    [[semantic-image-over-budget-republished-every-run]]. Edit costs the same
    12.6 s. For omega, edit is 3.1 s of a 9.7 s cold check, and that 3.1 s is
    elaboration (decl_body 28%, omega_check 19%, decl_type 17%) with the gate
    at 3 ms: the declaration cache removes the kernel from an edit but not
    the elaborator.
  - **Width 8 buys 1.5× on the showcase and 1.7× on omega** (36.7 vs 53.8 s;
    5.8 vs 9.7 s) at 2.8× the memory (4.9 GB vs 1.7 GB).
- 2026-09-17: 2026-09-17: the merkle-walk surprise from the first snapshot has an owner: [[merkle-walk-cold-share]].
- 2026-09-17: 2026-09-17: first use as a before/after instrument: the over-budget fix ([[semantic-image-over-budget-republished-every-run]], closed) was remeasured with `snapshot --only calc_parser --only omega` and read with `report`; the delta column showed warm unchanged in seconds and the phase table showed why (re-elaboration became replay). The second snapshot is on record.
- 2026-09-17: 2026-09-17: second use as a before/after instrument, [[merkle-walk-cold-share]]: the cache_hashes counter and merkle_walk column of the raw run rows showed the deferred gate's double hashing (2122 -> 1061 renders on the showcase's wait run) where the wall column, taken on a loaded box, showed nothing. Read the counts first.
- 2026-09-17: first furnace snapshot (`2026-09-17T195048Z-furnace`, full corpus, tree bccbbe6, `--no-tests`; the box has no suite history). The furnace/local constant is ~1 for every file at width one: showcase cold 55.0 s against 57.5 s local, omega 10.7 against 9.8, warm showcase 13.4 against 12.9; the desktop's earlier readings were taken under an outside load of 30 and still agree within 10%, so seconds from the two environments can be read side by side for now and counts are identical. The full corpus changes the corpus-wide split: kernel_gate 59%, decl_body 19% (13% on the showcase, 41% on ir_v1, 28% on x86 model). The heaviest body elaborations are `complete_post` 1.9 s, `ir_v1::step_mono` 1.6 s (0.65 M steps) and `model::interpret_rr_opcode` 1.1 s (1.8 M steps). `lib/certgen/certgen_code.hthr` was in the corpus by mistake: it only elaborates after a test-only prelude, so its four rows in this snapshot are the CLI's 83 errors; removed from CORPUS. Two lessons for the runner: a furnace launch script has to live inside the worktree (the scratchpad is not synced; the first attempt exited 127), and the box has no git, so the snapshot's `commit` field came back empty and was stamped by hand.
- 2026-09-17: the body-elaboration dig the full corpus asked for: `HEATHER_CONV_MISS_TRACE=step_mono` (value-metrics build) put every one of its 13,188 misses under `elab_check_skel_slots` ← `elab_match_wf`, and a switch experiment attributed 88% of the item to the redundant-match-motive lint's probe ([[lint-redundant-match-motive]] log): a lint, not conversion. The dashboard's per-family split found it; the item trace named the site; the on/off run measured it in one afternoon. Corpus-wide the probe was 45% of ir_v1, 20% of the x86 model, 8% of function_ir, 3% of the showcase and 0 of omega.
- 2026-09-17: after the replay-verdict and review-mode rounds the full corpus reads kernel_gate 61% / decl_body 15% cold, and the `edit` mode is the largest non-kernel number (showcase 8.3 s, of which ~4 s re-elaborates unchanged declarations the verdict store then admits); the design pass for that is `docs/infrastructure/declaration-slice-replay-design.md` / [[declaration-slice-replay]]. The suite runner check found nothing to change: it already orders longest-first from its history and its 7-way bound is the wall (481 target-s / 7 = 69 s against 71 s measured); a job-count sweep is logged on [[certgen-harness-cost]].
- 2026-11-05: gardener: cites a file it shares with [[signature-rescope-multiplicity]] (`perf/README.md`).
- 2026-12-24: Closed: done. One command records and shows what is slow and where it comes from. scripts/perf writes a page with the slowest modules and declarations; perf/README.md, From the whole to one declaration; perf/history.jsonl
