---
title: The optimizer's passes over the bytes level, each proved Refines
status: open
labels: [native,function-ir,optimizer,memory,ownership]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-11-25
updated: 2026-12-18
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
- 2026-12-06: The replayer is wired into `heather compile-owned`, on by default (`--no-optimize` writes the plan that keeps every node). Every certificate stays zero-axiom.
  - Pipeline (`owned_plans.hthr`, `owned_optimized.hthr`, `crates/cli/src/owned.rs`): the probe reads the search's plan as numbers (`plans_numbers`), and the certificate writes it out as a literal, so the kernel checks `placed_replayed(place_program(..), merge, plans) = Some(q)` by `refl` and never runs the search. `owned_end_to_end_replayed` carries the composed `EndToEnd` across the replay (`RunsSame`, from `replay_with_sound`). An allocating function's arena certificate states `placed_replayed_runs_same` of its program instead. `crates/linked/generated/owned.rs` is regenerated with the optimizer on (`uf_union`'s stack peak 928 → 880 bytes, `uf_find`'s 600 → 584).
  - Leaves merged before the search (`Program::merged`, `routines_merged_sim`), so a fact or a store survives across what were separate leaves. The arena lowering refuses an allocating program merged (`echo_fresh`), so `owned_base` keeps those unmerged. Why it refuses is not yet looked at.
  - New moves, each with probes and controls in `bytes_level_replay_tests.hthr`:
    - `Fold`, constant folding of a word node whose inputs are known constants, at a single read width.
    - Narrow store-to-load forwarding at 1, 2 and 4 bytes (`narrow_load`, `low1_ext`/`low2_ext`/`low4_ext` by `bv_decide`), replaced by `Resize(8·bytes, 64, ..)`. Refused where the load is narrower than the store, or the value is read at another width.
    - Dropping a dead load whose bytes a known store gives (`load_known`): a dead byte-store reload. A load whose success is not known is kept, since `Related(None, Some _)` is false: the new run must fail where the old one did.
  - Replay cost: the facts are capped at 16 (`facts_kept`), and the live set is a Braun trie keyed by id (`ViewTable`, `Live::indexed`; its meaning is its lookups, so how it is built needs no proof). `lex_toks`'s replay fell from about 1.76M evaluator steps to under 1M, within the kernel's `refl` budget.
  - Measured, `--no-optimize` → optimized, bytes of code / instructions:

    | function | before | after |
    |---|---|---|
    | `lex_toks` (records) | 1277 / 290 | 1231 / 277 |
    | `wc_c` (filters) | 1025 / 240 | 969 / 223 |
    | `uf_union` | 451 / 110 | 439 / 106 |
    | `sort_u64` (nested) | 461 / 108 | 461 / 108 |
    | `memchr8` (dropin) | 134 / 31 | 134 / 31 |
    | `uf_find` | 224 / 55 | 224 / 55 |

    Narrow forwarding and dead reloads find nothing in these six: their loads follow branch or loop edges, not a store in the same leaf.
  - Not yet: facts across `Branch`/`Loop` edges (branch facts, which the six need next); hoisting out of loops; the list of old FunctionIR passes not carried over.
- 2026-12-06: Facts across branch edges, dead branches, CSE (round 2). Every certificate stays zero-axiom; `search_sound` and `search_accepted` stay proved.
  - Replay (`bytes_level_replay.hthr`): `replay_body` threads what is known of the old run through a body, not per leaf. Across `Seq` the next part starts from `Known::through` of the leaf before. Into a `Branch` arm the branch's bit joins the facts (`Known::when`, FunctionIR's `bit_fact`). After it the arms' facts meet (`Known::meet`: the facts both keep, the store both know). After a `Call`, `Loop`, `Sys` or `Exit` nothing is known, and a loop body starts from nothing (it runs with fresh locals). The statement is `Body::SimK(live, pre, new, post)`, proved by `Body::run_simk` and turned into the old `BodyRunsAlike` by `simk_runs_alike`.
  - Facts survive `Offset`, `Alloc`, `LoadRef`, `StoreRef` and `Copy`, which write no word (`facts_kept_holds`); only the known store is forgotten. Before this every pointer step reset them.
  - `Prune`: a plan entry `[Prune]` before a branch replaces it by the arm its bit takes, where the facts know the bit (`Known::bit`). Refused where they do not.
  - `Reuse(g)`: a word node a fact already computed at `g` (same operation, same operands) becomes a move from `g`, or its constant where the facts know `g`'s (`reuse_node`, `reuse_holds`). `learn_all` adds that constant as a fact too, so a test repeated inside the arm of the same test knows its bit, and the inner branch is pruned. A node is reused only where its own operands' definedness follows from the fact (`Node::defined_of_holds`, so a divide is reused too).
  - Leaves: `Body::Sim` re-associates left-nested sequences while merging (`seq_join`), so placement's nested `Seq`s merge into one leaf.
  - Search (`bytes_level_search.hthr`): `Body::planned` walks a body as `replay_body` does, carrying the known facts; it emits `[Prune]` where the bit is known, and `Reuse` after `Fold`. A comparison is reused only where that gives its constant: a compare beside its branch fuses (`cmp; jae`), and a move then a test does not, which measured worse. A branch first among a kept branch's entries is not pruned, since the replayer reads that entry as the outer branch's.
  - Plans as numbers (`owned_plans.hthr`, `crates/cli/src/owned.rs`): `Prune` is 6, `Reuse(g)` is `7, g`.
  - Probes and controls in `bytes_level_replay_tests.hthr`: a repeated test pruned and run on both sides, kept where the second test reads another word, and a `[Prune]` plan refused there; a sum reused after a branch; a fold past an allocation and an offset; a sum folded across two leaves without merging; a left-nested sequence merged.
  - Measured, master optimized → this round, bytes of code / instructions (`--no-optimize` unchanged):

    | function | `--no-optimize` | master | this round |
    |---|---|---|---|
    | `lex_toks` (records) | 1277 / 290 | 1231 / 277 | 1211 / 273 |
    | `wc_c` (filters) | 1025 / 240 | 969 / 223 | 969 / 223 |
    | `uf_union` | 451 / 110 | 439 / 106 | 439 / 106 |
    | `uf_find` | 224 / 55 | 224 / 55 | 224 / 55 |
    | `sort_u64` (nested) | 461 / 108 | 461 / 108 | 461 / 108 |
    | `memchr8` (dropin) | 134 / 31 | 134 / 31 | 134 / 31 |
    | `crc32` (crc) | 1086 / 284 | 1086 / 284 | 1086 / 284 |

    `lex_toks`'s gain is a bounds test repeated in the arm of the same test, pruned. `uf_find`/`uf_union` do not change, so `crates/linked/generated` is not regenerated.
  - Not yet, and why:
    - LICM, and facts into loop bodies: a loop body runs with fresh locals bound from its state, so a fact from before the loop needs a relation on the loop's state kept by every iteration (a generic `Loop` invariant lemma beside `loop_alike`). The packed-count divide in `empty_words`/`score` (`op3_64(count, 3)`) is computed in each iteration from an invariant parameter and needs exactly that.
    - Reuse modulo constants: placement gives each constant its own id, so `op3_64(v10, v32)` and `op3_64(v10, v71)` with `v32` and `v71` both 3 are not matched. Matching operands the facts know equal needs `reuse_holds` over equal operands, not equal ids.
    - The facts cap (16, `facts_kept`) drops a fact across a long arm; the meet after it then loses it.
    - Rewriting a branch's condition to an equal earlier bit (so the second compare goes dead) has no edit: a branch is not a node.

- 2026-12-06: Round 3: short jumps, immediates for known constants, and coalescing. Every certificate stays zero-axiom; `search_sound`, `search_accepted` and `owned_end_to_end_replayed` are untouched (no replayer edit this round), and `compile-x86`'s output is byte-for-byte unchanged (`scripts/linked`: only `uf_find.s`/`uf_union.s` rewritten).
  - **Short jumps** (`crates/cli/src/owned.rs`): the probe plans with `Program::plan_short` (every label whose jumps all reach takes the two-byte `jcc`/`jmp rel8`), falling back to `plan` where it does not lower and for an allocating program (lowered at the arena). The certificate reads the places as a literal, so the kernel never runs the double lowering. This was the largest single move: before it every branch of an `owned fn` took the 6-byte `jcc rel32` and the 5-byte `jmp rel32`.
  - **A known zero added is a copy** (`File::add_known`, function_ir_lower): no code where the operand is already in the destination. A reference copied by `Offset(dst, src, zero)` (placement's `copy_into`, into a loop's next state or a written parameter's answer) was an `add r, 0`; it is now nothing, or one `mov`.
  - **A known constant subtracted is the negated `ADD` immediate** (`File::sub`): `fuel - 1` was `mov r11d, 1; mov rax, rdx; sub rax, r11`, now `add rdx, -1`. The planner folds a 64-bit `SUB`'s right constant (`node_hard`).
  - **Coalescing** (`plan_coalesced`, bytes_level_plan): a copy, an offset or a 64-bit two-operand node whose first operand is read no later takes that operand's register first (unless the value is hinted elsewhere, is read after a call, or is kept out of the register). A copy chain `parent → p2 → next_parent` costs nothing, and `i + 1` into the next state is one `add r8, 1` where it was `mov r10, r8; add r10, 1; …; mov r8, r10`.
  - Probes and controls: `lib/_tests/native/bytes_level/bytes_level_coalesce_tests.hthr` (a copy and a zero added are as long as the identity, `a - 1` as long as `a + 1` and folded, `a & 1` keeps its constant in a register, a loop's count copied into its next id is as long as one written straight; each run against the meaning).
  - Measured (bytes of code; callgrind Ir inside the function on a fixed C driver, the answers identical):

    | function | round 2 bytes | round 3 bytes | round 2 Ir | round 3 Ir |
    |---|---|---|---|---|
    | `uf_find` | 224 | 143 | 4,103,300 | 3,303,900 |
    | `uf_union` | 439 | 314 | 3,249,766 | 2,896,423 |
    | `sort_u64` (nested) | 461 | 347 | 10,062,308 | 7,181,300 |
    | `lex_toks` (records) | 1211 | 980 | 6,609,980 | 6,382,880 |
    | `wc_c` (filters) | 969 | 839 | 2,648 | 2,290 |
    | `memchr8` (dropin) | 134 | 84 | 4,033,100 | 3,396,700 |

    A Briggs–Torczon `sparse_has` (four guards, each answering 0 on a miss) is 82 bytes.
  - Not yet, and why:
    - **Shared exit arms and jump threading.** `sparse_has` still writes `mov eax, 0` once per guard, each arm's `jmp` landing on the join of the arm around it, which is another `jmp`. The bytes level is a tree, so the arms cannot share code there; sharing them, or jumping straight to the outermost join, needs the structured lowering (`emit_branch_by`, function_ir_lower_calls's `branch_emits_claim`) to take a continuation label, with the arm's postcondition proved at it. Likewise an empty `no` arm still costs the `yes` arm's `jmp` to the next byte (`eb 00`): an if-then emission with no else needs its own claim beside `branch_emits_claim`, through the emits, stops and staged chains.
    - **The loop exit test.** A pass ends `cmp flag, 1; je done; jmp head` after arms that each set the flag to a constant. One `jne head`, or each arm jumping where its constant flag goes, needs `plain_close`'s claims (`plain_step`, `plain_pass_stops`) reworked.
    - **LICM / facts into loop bodies.** Still needs a `Loop` invariant lemma beside `loop_alike` (a relation on the state each pass keeps). In these six kernels coalescing already removed what the invariant state cost (the reference and length copied out and back each pass); the packed-count divide in `score`/`empty_words` is the case it would win.
    - **Constants read after a loop** stay in registers (`plan_loop_crossed`): `sort_u64`'s outer pass still materializes a zero for `Offset(.., zero)` after the inner loop.
    - A `mov r32, imm32` to RAX–RDI carries a REX byte it does not need; the encoder is shared with `compile-x86`.
- 2026-12-12: The baseline search stops when its ordered live views are unchanged. For a fixed original routine, rules and matchers, those views determine the plan. A refused candidate retains the last plan, and the next round no longer replays that plan again. The whole-program acceptance check stays in place. `same_views_sound` in `bytes_level_replay_tests.hthr` checks the stopping condition, including ids read at several widths.

  Measured with `scripts/perf ab --source-patch` (one cold pair at width one, fixed release binary) over the existing replay tests before adding the stopping-condition probes. Summing `scripts/timings --columns steps --all bytes_level_replay_tests::` gives 3,687,420 → 1,813,757 evaluator steps for that module. `after_branch_reused` fell from 201,817 to 66,467 and `chain_folded` from 32,487 to 21,163. Across the entire import closure the reduction was 2.3%. The box was busy, so there is no wall-time conclusion. The linked Myers example's object was byte-identical across the change.

  Remaining code-generation targets in `examples/owned-native/levenshtein.hthr` include the repeated index test in `stack_fill_u64`, the guard on a byte lookup into a 256-word table, and two 64-bit complements per scanned byte. The last currently materialize all ones then XOR. A proved NOT lowering must account for the difference in flag effects. A guard elimination needs evidence of the table length at the call site since `scan` alone also accepts short tables.
- 2026-12-12: The stronger theorem `stop_preserves_plan` in `bytes_level_replay_tests.hthr` now proves equality with the full-budget search for any round budget, including refusal, with no axioms. The Levenshtein driver also isolates setup by timing one pattern against many texts with and without a prepared table. The fixed cost of clearing and building the table dominates short inputs. Prioritize the fill loop there and the scan loop for longer texts.
- 2026-12-18: Per-iteration loop costs and the flag-test sink: [[owned-loop-overhead]].
