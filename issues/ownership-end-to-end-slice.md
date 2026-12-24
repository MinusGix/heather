---
title: Ownership: the level-2 to bytes-level seam stated, and three programs through every layer by evaluation
status: closed
labels: [ownership,library,native]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-11-26
updated: 2026-12-24
---

Three layers of the new design exist and are proved or being proved separately: the checker with its level-2 run (`lib/lang/ownership/`, `SafeAt`), the bytes level (`lib/native/bytes_level/`), and its lowering to x86-64 with the call contract. Nothing has gone through all of them. The seam between level 2 and the bytes level (§16's package 6: layout and `placement_sound`) has no statement yet, and it is the seam that says whether `SafeAt` concludes what the back half needs. This issue writes that statement and carries three programs through every layer by evaluation, before anything is proved over it. Design note §24; §15.5, §15.9, §17.3, §18.3 and §19 are what it builds from.

## Scope, in order

1. **The statement.** A translation `place` from a checked function (this fragment: words, records of words, sequences of words and bytes; no holes) to a bytes-level routine, with each object's layout read from its code through the structures (`Strs`), and the theorem's type, `placement_sound`: under an injection of level 2's heap into the bytes level's, the bytes level's run at related arguments answers what level 2's run answers, at fuels related as stated. Then the composed statement, as a theorem that takes `placement_sound` as a hypothesis and is otherwise proved from what exists: a pinned, checked function's x86 code, run from a state injecting its arguments, returns the source function's value (`CheckSound`, `placement_sound`, the lowering's `Tracks`, `RunsAsMeaning`). If that theorem does not typecheck, the mismatch is the finding.
2. **Three programs by evaluation**, each from its reflected body: a loop over a byte buffer that only reads (`count_newlines`); a function that lends a window to write (`copy_window`); a recursion (`sum`). For each: the checker's verdict by `refl`; the pin to a source function by `refl`; the level-2 run and the bytes-level run of `place`'s output agreeing at closed arguments; `Program::lower` answering `Some`; the bytes compared with today's export row through `scripts/bytes-level-compare`.
3. **Report to the coordinating session before proving anything**: the statement, the three programs' results, and everything in `SafeAt`, the run, the body or the bytes level that had to be read differently for the seam to fit (fuel on the two sides, a `Jump` function against the bytes level's `Loop`, where a block's bytes come from, what `Lendable` and the `Loan` each ask).

## Not here

Proving `placement_sound`; the allocator and deaths (packages 6's second half and 8); objects with holes; the surface and the reflector.

## Done when

The composed theorem's type is written and checks with `placement_sound` as its one hypothesis, the three programs lower by evaluation with their bytes compared, and the findings are ruled on.

## Log

- 2026-11-26: Statement and the three programs landed (design note §25). `placement.hthr`: `place`, a checked body as a bytes-level routine, layouts from codes through `Strs`. `placement_seam.hthr`: `HeapInjects`, `value_lower`, `PlacementSound`/`PlacementSoundAll` (no hypothesis about the program: a translation theorem), `EndToEnd`/`EndToEndAll` (from `PlacementSoundAll` and `CheckSound`; it typechecks). `placement_tests.hthr`: `count_newlines`, `copy_window`, `sum`, each with verdict, closed pin, `place`, level-2 and bytes-level runs agreeing, `Program::lower` = `Some`, all by `refl`. Bytes against the export rows: count_newlines loop 273 → 219, caller 18 → 15; copy_span 217 → 123, copy_window 96 → 39 (no bounded-loop counter, no guarded load, the window tests are preconditions; paid: self-copies of references, the flag's comparison per pass, the copied tail). Thirteen findings in §25.4, the main ones: `SafeAt` says nothing of a run's internal calls, so `place` checks the written-sequence convention syntactically; level 2 has no writability, so `place` refuses a store not reaching a write-lent parameter and `WritesLent` is the premise; fuel is a bound (exact without calls inside a loop pass); the loop's exit bit must come from a comparison; `Bytes(n)` has no windows and `List<A>` a number index. Reported to the coordinating session; nothing is proved over `place` before the ruling.
- 2026-11-26: After the ruling (§25.5, §25.6): `Seq::words` with windows and its laws added to `sequences.hthr` (additive), the probes on it and lawful; `end_to_end` proved, no axioms (`safe_below`, `place_len`, then `SafeAt`, `PlacementSound` and `lower_program_tracks`; the program's functions are the list's by definition, every index checked, no primitive); `place`'s refusals sorted, a narrow index and a taken word answered back now placed, one checked in-fragment program refused (a word variable written), `Func::fragment` and `PlaceComplete` stated; the stages of `PlacementSound` stated as types, each concluding in the bytes level's claim for its form. Waiting on the run's three changes (items 2, 3, 8) before deleting `place`'s tests and proving the stages.

## Handoff (2026-11-26, end of the slice's second session)

**Done** (design note §25.8; on `claude/ownership-slice`, which has merged the coordinating branch once):
- The statement corrected by the rulings on F1–F6, in `placement_seam.hthr` itself:
  - `StrsLaws` and `Strs::Laid` are premises of `PlacementSoundAll` and `EndToEndAll`;
  - `PlacementSound` takes `ReadAll` and `Dyn::Coded`;
  - `HeapInjects` bounds each image below 2^64 bytes;
  - `StageRel` takes `next`, with the slots' codes and their ids below it;
  - `StageRet` and `StageJump` take the leave's ids apart and below `next`;
  - `LeafStage` concludes "stuck for every continuation, or steps to a named `m2`".
  `end_to_end` is re-checked.
- `Strs::Laid` (`SeqLaid`, `WinLaid`, `RecLaid`) sits in `placement.hthr` beside `Shape::layout`, stated over `Dyn::at/over/fits/len`.
- `place` compares codes at six sites. This is an interim, marked: it goes when the run is stuck at a code mismatch (F4's ruling). `codes_compared` is its test.
- `placement_inject.hthr` holds the injection's lemmas: `locate_image`, `put_image`, `window_kept`, `injects_store`, `injects_kill`, with their list and encoding lemmas. Two closed probes are in `placement_tests.hthr`.

**Next, in order**:
1. Prove `Laid` for `Seq::words` and `Seq::vec` where they are defined (`sequences.hthr`; the coordinator allowed this edit). §25.8 states that `Seq::list` does not meet `Laid`; the scratch program `first` is the example.
2. Prove the leaf stages in a new `placement_stages.hthr`, as `LeafStage` instances: `StageLit`, `StageOp`, `StageTest`, `StageDeath`, `StageTake`, `StageRead`, `StageView`.
   - Get "the codes agree" through one named lemma per site (from `place`'s test today; from the run's not being stuck later).
   - Order them so that what needs stuck-on-mismatch comes last.
   - Useful facts: `Valuation::set_other` gives a write at `next` leaving slots below it; `image_word` together with a word round trip gives a `Load`; `put_image` with `injects_store` gives a `Store`.
3. Prove `StageRet` and `StageJump`, then the packed join.
4. Wait for the coordinator on the run changes: `Back`, `Len`, writability, the referring written slot, and later stuck-on-mismatch (which deletes `place`'s comparisons). The earlier handoff's step 2 still holds. Leave `StageCall` and `StageRoutine` in the hypothesis form until then; F6 applies to them when they are proved.

**Traps**: as before (name clashes: qualify `run::Heap::store`, `x86_64_memory_contract::Loc`).
- `omega` cannot spell a let-bound λ applied or an `Exists` witness: state the step as a lemma over bare numbers (`add_eq`, `prefix_fits`).
- Recursion must match on a theorem parameter, not a λ binder.
- `Nat::mul` recurses on its second argument: state lengths as `size * k`.
- Suite: `HEATHER_PR_BASE=a7965e15 scripts/test --pr`, with no native gates (the coordinator runs those). Never run it beside a check.
- 2026-11-26: Second session: F1-F6 found and ruled (§25.8); the statement corrected in placement_seam.hthr (Strs::Laid and StrsLaws premises, arguments coded, images below 2^64, StageRel with codes and ids below next, leaf stages stuck-or-step), end_to_end re-checked; place compares codes as a marked interim; the injection's lemmas proved in placement_inject.hthr (locate_image, put_image, window_kept, injects_store, injects_kill). Suite at 4678039, HEATHER_PR_BASE=a7965e15 scripts/test --pr: == suite: 847 passed, 0 failed, 1 ignored ==. Handoff rewritten.
- 2026-11-26: Third session: Strs::Laid from numbered instances (SeqNum/WinNum in sequences.hthr, placement_laid.hthr's Strs::laid_of); F1/F2/F4 probes; F7 (StageRel vs a death of an owner) ruled (b), slot_kill; stage_lit, stage_death; merged 4bf882b and adapted place (three ownership tests gone, Back, Len at 64, word write rebinds, JCopy Yield frame defect fixed), ActWrites in StageRel, StageBack/StageLen; copy_window tests its lengths with Len (138 bytes vs 96 old). Suite at 7c2d5db, HEATHER_PR_BASE=60d3371 scripts/test --pr: == suite: 847 passed, 0 failed, 1 ignored ==.
- 2026-12-01: 2026-12-01: `owned fn` now reflects imperative loops (`while`, counted `for`, `let mut`; each loop a function of the published `f::program`), names refusals (`lib/lang/ownership/checker_diag.hthr`), and lowers placed programs to x86 with an automatic register planner (`owned::plan_program`). Three customer kernels (a lexer's identifier scan, a word-array add, an in-place byte rewrite) go through every layer by evaluation in `lib/_tests/lang/ownership/owned_customers_tests.hthr`. Blockers met on the way: [[placement-narrow-word-arithmetic]] (`u32` kernels check but are not placed), [[tactic-parameter-names]] (refusals number parameters), [[owned-for-over-list]], [[owned-reflector-let-sharing]], [[owned-loop-conjunction-tests]], and a new trigger of [[module-image-rejected-on-replay]].
- 2026-12-02: [[placement-narrow-word-arithmetic]] closed: narrow (u8/u16/u32) add/sub/mul are placed (settled by two `Resize`s) with the three top theorems still axiom-free; the `u32` customers `add_into` and `sum_words` are placed, run and lowered. Bitwise and shift operations are [[ownership-bitwise-shift-prims]].
- 2026-12-02: `heather compile-owned` (crates/cli/src/owned.rs, docs/native/owned-native-cli.md) takes an `owned fn` from the CLI through place, plan and `Program::lower_started` to a static ELF or a System V `.s`, kernel-checking a certificate (placed, lowered, the bytes, `lower_started_runs`, `lower_program_tracks`) first; crates/cli/tests/native_owned.rs runs the customer kernels natively. Residue: [[compile-owned-end-to-end-certificate]] (the composed `EndToEnd` once its premises are proved), [[owned-lifted-loop-words-past-eight]].
- 2026-12-02: `owned fn` loops: [[owned-loop-conjunction-tests]] and [[owned-for-over-list]] built (tests of several comparisons as nested joins, `break`/`continue` in `while` and counted `for`, `for x in xs` over a read-lent list as a loop over an added index word); element reads shared ([[owned-reflector-let-sharing]], partly). Scanners and kernels in that style in `lib/_tests/lang/ownership/owned_surface_loops_tests.hthr`, each checked, placed, run and lowered.
- 2026-12-04: The `compile-owned` certificate now states the composed `EndToEnd` unconditionally, at a lawful specification it builds per program (owned_spec.hthr, spec_world.hthr); [[compile-owned-end-to-end-certificate]] closed.
- 2026-12-24: Closed: this can't come up any more. It joined three old layers that are gone; the new back end works on bytes already. docs/language/ownership-k1-design.md §8, 'The old work, part by part': placement is dropped, lib/native/machine/shows.hthr does the bytes
