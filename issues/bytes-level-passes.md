---
title: The optimizer's passes over the bytes level, each proved Refines
status: open
labels: [native,function-ir,optimizer,memory,ownership]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-11-25
updated: 2026-12-05
---

Stage 2 of `docs/language/ownership-design.md` §17.5: the optimizer's passes over the bytes level (`lib/native/bytes_level/`), each proved as one statement, `Refines(p, pass(p))`: every answer of the input is an answer of the output ([[bytes-level-language]]). There is no second meaning, no definedness side condition and no bridge between forms.

## Scope

- **Word rules lift unchanged.** A rule of `function_ir_rule` rewrites `Compute` nodes. Its existing soundness (the node's equations) gives `Refines` through one lemma: a leaf whose word steps agree answers alike.
- **Memory passes** need the equivalence `Refines` compares heaps by (`Memory::Same`: the same bytes, the same entries, the same blocks writable) to be a congruence for `take` and `put`. That needs the shadow's entries apart from each other (no two overlap). Canonical memories have them apart by construction, but it is not yet stated (`Memory::Canonical` says only that a reference's bytes are zero), so it is stated and kept first. Then: store-to-load forwarding, a dead store, a load of a reference followed through, each a `Refines` theorem with its probe and control.
- **Placeless passes.** A pass that is a function of the program alone keeps `run_renames` for free, since it holds of every program. Nothing per pass.
- What the optimizer does today over FunctionIR (`function_ir_optimize`, `function_ir_pass`) is the list to cover. A pass that exists only because of buffers by number (views, lends, `placeless`) has nothing to carry over.

## Done when

The optimizer's word passes and at least forwarding and dead-store elimination run over the bytes level, each proved `Refines`, each with a probe and a control, and the list of the old passes not carried over is in the log with the reason for each.

## What it assumes from elsewhere

- **[[bytes-level-language]]** owns `Refines`, `Memory::Same` and the canonical heap.

## Log

- 2026-12-05: Direction settled with Minus (`docs/native/optimizer-design.md` header): consolidate onto `bytes_level` as the single canonical IR (retiring `FunctionIR`'s separate lowering via [[bytes-level-translation]]), build the optimizer here directly in the proved plan-replayer + `registered(RuleEntry)` shape (`Refines(p, replay(p, plan))`) rather than ad-hoc standalone passes, and prove baseline searcher properties (termination / no-rejection) alongside untrusted experimental searchers. Tracked follow-up cleanup after cutover: [[bytes-level-single-width-locals]].
- 2026-12-05: First zero-axiom slice of the plan replayer landed.
  - `bytes_level_agree.hthr`: runs compared where they are read. `Live` is a set of (width, id) views; `ConfigAgree` is words equal at live views and refs/memory/io equal. `Body::Sim`/`Routine::Sim` say a program's leaves were replaced by ones that keep agreement and every other part reads live views. `refines_of_sim : RoutinesSim(p, q) → Refines(p, q)` is the one lemma every move reduces to (`LeafSim`). Heaps are compared by equality, not `Heap::Same`: every move leaves the heap exactly as the old run did.
  - `bytes_level_replay.hthr`: `replay_with_sound : Refines(p, replay_with(entries, p, plans))` for every plan. A plan is per routine: the live views and per-leaf edits. The edits:
    - `Keep`, the node's reads live;
    - `Drop`, a total word node whose output is read nowhere;
    - `Rule(k, args)`, any `registered(RuleEntry)` word rule via `rules_with` whose `Is` premises are known facts. Facts are `NodeHolds` of nodes the old run ran, invalidated on write. It applies where the output is read only at the rule's width (`Live::only_at`): the single-width-locals wart, handled by liveness rather than funext;
    - `Forward`, an 8-byte load right after an 8-byte store of a 64-bit word, with only word nodes or loads not writing the word between, becomes `Resize(64, 64, out, value)`;
    - `DropStore`, a store overwritten by a store of the same width at the same reference with only word nodes between.
    Refused steps refuse the whole plan (the program is kept).
  - `bytes_level_search.hthr`: a baseline searcher. It computes a liveness fixpoint, then per node takes the first of drop / forward / matched registered rule (`Matchable::found_at` over the facts) / dead store that the replayer's own check accepts. `search_sound` is a corollary. `search_accepted` proves the replayer never refuses the search's plan: if the found plan is refused, it falls back to `(All, [])`, which `replay_routines_kept` proves is accepted.
  - `bytes_level_canonical.hthr` (memory congruence):
    - `Heap::Apart` (shadow pairwise non-overlapping) is kept by `placed`/`put`/`take`/`copy`/`alloc`/`Instr::step`/`run_instrs`/`SysCall::run`;
    - `Heap::Same` is a congruence for `fits`/`take`/`put`/`copy`/`read_bytes`/`load` with no apartness needed, since every shadow operation respects membership;
    - not congruent for `alloc`: block numbers come from the block count;
    - apartness is not yet lifted through `Body::run`.
  - `bytes_memory.hthr`: `put_plain_read`, `put_plain_twice`, `put_none_len`, `word_of_low8`, `low_bytes_len`.
  - Probes and controls: `lib/_tests/native/bytes_level/bytes_level_replay_tests.hthr`. Each move runs to the same answer. The rule is refused where its premise fails and where the output is read at a second width. Forwarding is refused across an aliasing store or a copy. The dead store is kept where its bytes are read between, where the second store is narrower, and where it goes through another reference. `Drop` of a live node or of a store is refused.
  - Not yet: constant folding beyond what rules give; forwarding of narrower widths; facts kept across a dropped store; dead loads; passes over `Branch`/`Loop` bodies as a whole (facts reset per leaf); wiring `optimized` into the `owned fn` pipeline; the list of old FunctionIR passes not carried over.

