# K0 and checked arenas on K1

The 21 promoted files map **761/761 declarations (100.0%)**, including
**387 theorems**, from `legacy-final-2026-12:lib/c0/`. The self-contained
project has 25 K1 modules, 1,938 source declarations and 3,196 globals.
The denominator excludes the old compiler,
logical relation libraries and other files listed below.

The coverage test freezes the archived name and kind lists, grouped by
promoted owner. It consumes each target once. Records become structs and
the existential `K0Reduces` becomes a dependent struct. The other 1,177
source items are helpers or clients and receive no credit. The theorem
column counts only legacy counterparts.

Coverage measures declarations in the K1 model. It does not certify
equivalence to native execution. Theorems using results from outside
the 21 files take explicit hypotheses, described below. No global
inhabitants of those interfaces are supplied.

| Legacy file | Mapped | Theorems | Legacy lines |
|---|---:|---:|---:|
| k0_spec | 158/158 | 47 | 2356 |
| k0_batch | 34/34 | 27 | 803 |
| k0_exec | 40/40 | 30 | 823 |
| k0_lift | 19/19 | 19 | 253 |
| k0_subst | 13/13 | 13 | 239 |
| k0_scope | 15/15 | 12 | 250 |
| k0_primitive_levels | 9/9 | 8 | 139 |
| k0_transport | 6/6 | 6 | 79 |
| k0_weaken | 33/33 | 28 | 997 |
| k0_substitution | 39/39 | 32 | 1116 |
| k0_subst_cong | 26/26 | 21 | 379 |
| k0_inversion | 17/17 | 13 | 402 |
| k0_fund_main | 25/25 | 25 | 442 |
| k0_uniqueness | 42/42 | 37 | 1234 |
| k0_5_arena | 29/29 | 7 | 307 |
| k0_5_dag | 42/42 | 17 | 679 |
| k0_5_whnf | 77/77 | 19 | 1022 |
| k0_5_check | 52/52 | 9 | 1248 |
| k0_5_conv_sound | 22/22 | 1 | 671 |
| k0_5_elf | 42/42 | 14 | 658 |
| k0_5_check_sound | 21/21 | 2 | 576 |

## Reading the port

All declarations of each full file participate in one project. K1 module
boundaries follow the proof dependencies. In particular, using one traversal
for lift and substitution moves traversal ahead of several specification
definitions. The exact cross-file map lives in `crates/k1-corpus/tests/full_c0.rs`.

* `k0_spec` defines all 40 constructors, loose-variable bounds and environment
  slots. `k0_batch` provides the common traversal, composition, rebasing and
  scope-preservation proofs. Its constructor lemmas keep the large induction
  within the elaborator's depth and fuel limits.
* `k0_lift` and `k0_subst` reduce the commutation proofs to variable cases.
  K1 reduces addition on the left argument, so binder counts go on the left.
  Zero lift is propositional. The finite-tree substitution proof uses explicit
  endpoints at the expanded eliminator to avoid a depth error in unification.
* `judgments` defines the full typing and equality rules, validity and step-free
  judgments. Large rule premises have names so each map can reuse exactly the
  same type. `k0_primitive_levels` follows conversions and rules out overflow.
  The word maximum is the result of 64 iterations of doubling and adding one.
* `k0_exec` implements head reduction and its closure. `K0SoundnessMeta` is a
  record of hypotheses as in the original. No global inhabitant is postulated.
  `k0_scope` maps all judgment steps, proves monotonicity and prefix extension,
  and derives closure of well-typed environments.
* `rules` provides the step-free introduction rules, all four tag buckets,
  node, declaration and environment decoding, and the identity typing, beta and
  decode examples. `environment` checks levels and proves strict extension
  properties using one predicate over slots and their preceding prefixes.
* `spines` implements simultaneous substitution by processing the outer
  arguments under the head binder before removing it. Its variable action is
  the specialization to a variable. This changes the cost model from one
  traversal to repeated substitutions. The snoc, cancellation and multi-beta
  statements are proved for arbitrary spines.
* `entry` contains executable clients. The interner uses structural comparison
  of tag and two child indices, including a duplicate lookup and reversed
  children. The type inference client checks the Nat-domain fragment including
  variables, lambdas, applications, successors and literals. A separate call
  decodes an arena lambda and checks its application. Negative controls cover
  an open term, exhausted fuel on a cycle and an ill-typed argument. Neither
  client earns credit for the machine-code DAG or checker files.

### Kernel

* `k0_inversion` flattens nested existential witnesses into dependent
  records. Large eliminator views carry the rule data, equations for the
  head arguments and the original dependent premises. The conversion
  case composes type equalities. The type view retains both endpoints,
  the universe ceiling and the unsorted Pi alternative. Regularity is
  an explicit argument where the legacy proof requires it.
  All 17 inversion declarations are included.
* `k0_weaken` proves lookup through arbitrary insertion using lift
  commutation, then transports context formation, base typing and type equality steps.
  Step budgets use `n + extra` so the recursive index reduces first.
  `k0_lookup_tail` belongs to the substitution map and lives here.
  `k0_substitution` defines binder removal, lifted obligations and their
  depth budget, with both lower bounds. Lookup at cutoff zero splits the
  substituted variable from older entries and cancels the lifted type.
  `k0_ctx_domain_at` recovers a sorted domain by transporting the dependent
  witness along a context equality. `k0_id_up_subst` uses propositional
  zero lift for the fresh variable. The entry imports the kernel first to
  keep the inversion and weakening proofs within elaboration depth.
* `k0_subst_cong` packages the six expression arguments of application
  congruence as `K0CongAppData`. The existing general cancellation proof
  in `spines` now bears its legacy name `k0_eta_cancel_at`. Its cutoff
  is written `d+0`. This credits one existing helper, once, for the
  corresponding source theorem. The new delta rule uses a closed body.
  The uniqueness module covers optional conversions, strict equality
  and squash formation. Raw inversion strips conversion steps and preserves
  the final typing rule with its depth bound. Validity and uniqueness
  follow by induction, including the eliminator cases. The small equivalence
  lemmas lift the result to the step-free judgments. `uniquenessMeta`
  assembles the environment hypotheses from the fundamental results, sort
  validity and sort and empty injectivity.
* Weakening and substitution transport all judgments by induction on the
  derivation budget. Substitution carries a lookup proof for each well-formed
  context. The well-founded eliminator factors the recursive branch and its
  three-binder context into separate equality proofs. The substitution
  proof for congruence reuses the typing proof for that context, which
  depends only on the left motive, level, shape and arity. Context conversion
  inserts a binder and substitutes variable zero. The transport lemmas
  are split across the weakening and substitution modules.
* Congruence moves typing across a suffix, extends paired substitutions
  under a binder and proves type congruence for one and two substitutions.
  The legacy sort validity and regularity hypotheses remain explicit.
  In `k0_fund_main`, `consEnv_bot_eq` proves pointwise equality for any
  domain and bottom element. Context formation uses regularity and
  shares the induction from `k0_subst_cong`. The unindexed wrapper has a
  `fund_` prefix to disambiguate the two legacy declarations.
* `FundModel` and `FundLaws` describe the external domain, logical relations,
  regularity, expansion and derivation-step lemmas. The proofs in
  `k0_fund_main` induct on prefixes, constant slots and contexts, construct
  the identity substitution and derive injectivity by analyzing common
  reducts. A concrete model for those inputs remains outside this root.
* `benchDecode` supplies a parent dictionary to `@CheckedDecode::mk` and
  calls the inherited `read` method through the generated projection.

### Executable boundary

* `k0_5_arena` models Slot, Atom, Stmt, Cmd, FCmd, HExpr and HCmd. It
  lowers high-level expressions, control flow, calls and argument spills
  into FCmd. Immediates retain the natural input to the legacy word
  constructor. Overflow, byte addressing on a physical heap and the
  general x86-64 backend remain outside this model. `byteOffset` computes
  eight times the field index using transparent recursion for WHNF.
* The arena encoder handles the validator's immediate and displacement
  widths. The accumulator encoder agrees with list concatenation by
  induction. The arena and WHNF return proofs use explicit body execution,
  stack preservation and lowering contracts. They track the return word,
  register restoration and stack position across the symbolic SysV wrapper.
* The WHNF port builds the full substitution, lift and unwind program.
  The checker port includes both inference dispatchers, dependency and
  environment checking and all six lowered bodies. Legacy command lists
  expand to right-associated HSeq. Imported helper definitions from
  `c0_high`, `k0_5_core` and `k0_5_conv` receive no coverage.
* `DagNode`, `node_ok0`, `node_ok1` and `dag_nodes_acyclic` were already
  present as client helpers. They count alongside the
  `dag_nodes_at` specification. The model uses natural indices below word
  overflow and Boolean flags for 0 and 1. The memory predicate checks a
  24-byte span below 2^47 and three reads per node. The caller supplies a
  little-endian word reader. The encoder covers this program's instructions,
  with single-byte immediate values and zero extension where applicable.
  Four landing equations and byte-for-byte equality with the legacy
  194-byte node checker and 301-byte validator replay in K1. An independent
  source comparison also matched both natural byte lists to the legacy
  hexadecimal literals.
* The DAG interpreter executes the program blocks on natural words.
  The call proof tracks the stack and saved registers. The loop invariant
  relates the remaining table and accumulator to `dag_nodes_acyclic`.
  Execution assumes a readable table and a disjoint stack with space for
  the call.
* Canonical widths include displacement and base-register overhead.
  The arena frame body measures 3,938 bytes and the WHNF body measures
  23,648. The six checker functions total 64,740 bytes with their frame
  overhead. Closed upper bounds use equalities with explicit slack.
  The lowering proofs preserve the absence of reserved fills and track
  byte counts through both command trees. The SysV wrapper adds 82 bytes
  and each of the six checker functions adds 27 bytes of frame overhead.
  The resulting bounds apply to symbolic instructions.
* The arena, WHNF and six checker functions lower conditionals and loops
  to fresh labels. Straight-line commands and SysV entry and exit sequences
  remain symbolic. `check_r0` through `check_r4` expose the five intermediate
  checker prefixes. `ProgAfterCheck` records the compiled prefix and excludes
  shadowing labels in the suffix. The eight conversion bodies lower through
  the same compiler. `conv_r0` through `conv_r6` track intermediate prefixes.
  `ConvAllLocs` and `CheckAllLocs` collect the required location witnesses.
  The location proofs recover each prefix and its fresh label supply.
  The callee proofs use `BodyProof` and `CCProofs` for external body,
  compiler and core execution contracts. They derive the recursive
  dispatch by stack induction. The call graph covers 11 core, 8 conversion
  and 4 checker labels. It excludes reserved label 25 and the two
  nonrecursive checker entries at 34 and 35.
* The ELF port encodes the 232-byte header and BSS descriptor using naturals
  for bytes. Direct byte arguments are intended to be in 0–255.
  Header length and recovery of arbitrary appended code are proved.
  The serializer splits the total size into three low bytes by structural
  recursion. It is intended for small inputs. The 20-word context initializer
  emits symbolic moves, loads, stores and the substitution-fuel shift.
  A separate source check compared header fields with packed ELF64 headers
  at file sizes 232, 255, 256, 65535, 65536 and 1048575, supplying the size
  bytes directly. The symbolic startup program reads input, selects a
  format, invokes the checking or WHNF path and writes a result. Its instruction
  widths sum to 2,223 bytes. The fixed budget fits in 2^19 bytes by an
  equality in eight-byte units. The text parser compiles to 11,587 bytes,
  plus 106 bytes of SysV overhead for 26 locals. Its two helper calls
  target separate functions. The exit contract executes the final two
  symbolic instructions.
* The linker threads fresh labels from 200 through the arena, eleven core
  functions, eight conversion functions, six checker functions and three
  parser functions. Each frame carries proofs of its exact byte count and
  lack of reserved fills. Startup and functions retain separate instruction
  types. The linked code measures 198,396 bytes, or 198,628 bytes including
  the header, strictly below 1 MiB.
* `benchWeaken` looks up a shifted type after insertion below one binder.
  `benchInversion` substitutes a Pi into a variable and runs the head
  discriminator used by `K0NeedsSort`. It does not evaluate opaque proofs.
  `benchWhnf` and `benchWhnfError` interpret the actual loop guard on
  word-indexed memory and binary flags. They exercise pending substitution
  and error shutdown. `benchCheckBody` and `benchMismatch` interpret
  `check_hbody` with a decoded Nat identity application and tag equality
  as callees. The interpreter supports the operations in that body and
  fails closed on unsupported instructions. These calls do not run the
  entire WHNF program or the complete inference dispatchers.
* `d_sub_ge_conv` proves the residual stack budget after return-address
  and frame reservation. The checker interpreter's local update proof
  is a helper. The contracts do not establish native compiler correctness.

## Verification

Run from the repository root. Repeat the release check with the same cache
for a warm measurement. The syntax sweep includes all of `lib/c0`.

```sh
cargo build --release --bin heather
target/release/heather check --root lib/c0 --deny-axioms --cache /tmp/k1-c0-cache --json lib/c0/entry.hthr
cargo build --bin heather-k1
python3 crates/syntax-v2/tests/sweep.py
scripts/test -p heather-k1-corpus --test full_c0
cargo clippy --no-deps --all-targets -p heather-k1-corpus -- -D warnings
scripts/test --release -p heather-k1-corpus --test full_c0 full_c0_bench -- --ignored --exact --nocapture
```

The regular test elaborates the project, rejects proof holes and axioms,
encodes the reference declarations, calls `heather_k1::wire::replay` and checks
the closed Bool answers with `Env::whnf`. The cache harness links the workspace
module builder outside the timers. It copies sources to a temporary tree and
changes an opaque theorem in each module in turn. Each build must report
exactly that owner, one changed proof hash and unchanged interfaces.
Four workers use independent copies of the warm cache. Both
kernels verify every build and registry deltas are reloaded from disk.

Wire replay shares 400 million fuel units across the project. Module
verification retains the per-declaration budget of 100 million.

The release benchmark warms up once and reports column medians over five
samples. Cold means an empty module cache. Warm uses the same source and cache.
The timed edit changes only the proof of `k0_lift_subst`. A fresh Linux process
per phase reads VmHWM in KiB at the end of the timed operation. Build bytes
cover live segment and registry files, excluding stale cache entries. Replay
reads the generated wire file before timing and uses the independent K1 kernel.
Closed evaluations reuse the replayed environment and check each answer after
timing. The test removes temporary artifacts on completion.

### Post-cutover release check

On the completed port, the two consecutive checks of `entry.hthr` against
`/tmp/k1-c0-cache` reported 25 files, 1,938 declarations and zero axioms.
The first run took 24,131.198 ms with 25 misses. The second took 248.482 ms
with 25 hits. These are single runs of the release CLI.

### Historical cloud release benchmark

Wave 4 ran on Linux x86-64 with an AMD EPYC 9V74, five visible CPUs
and rustc 1.100.1. Regular checks overlapped the benchmark. The warm-up
verified all 25 opaque edits. Timed samples change only `k0_lift_subst`.

| Phase | Modules rebuilt | ns | VmHWM KiB | Segment bytes | Registry bytes | Wire bytes |
|---|---:|---:|---:|---:|---:|---:|
| Cold | 25 | 7143895165 | 256264 | 1955126 | 122 | — |
| Warm | 0 | 77273163 | 15748 | 1955126 | 122 | — |
| Opaque edit | 1 | 686410497 | 19176 | 1959244 | 122 | — |
| Independent replay | — | 3260142778 | 10248 | — | — | 760212 |

| Closed call | Answer | Median ns |
|---|---|---:|
| benchSubst | true | 288997 |
| benchScope | true | 110037 |
| benchOpen | false | 39009 |
| benchDag | true | 10539077 |
| benchDecode | true | 272021 |
| benchCycle | false | 240504 |
| benchBatch | true | 289157 |
| benchCheck | true | 209807 |
| benchReject | false | 111779 |
| benchWeaken | true | 109806 |
| benchInversion | false | 45309 |
| benchWhnf | true | 9761832 |
| benchWhnfError | false | 3108187 |
| benchAcyclic | true | 102885 |
| benchBackEdge | false | 71548 |
| benchCheckBody | true | 7816372 |
| benchMismatch | false | 9109297 |

## Other archived files outside the coverage denominator

Line numbers below refer to the legacy files, with the `.hthr` suffix omitted.
Each row identifies one concrete dependency or proof obligation still needed
for a complete port. These are source-level gaps. No compiler failure is
implied for unattempted files.

| File | Legacy use or obligation | Missing dependency or proof |
|---|---:|---|
| `c0` | 42 | The slot assignment returns an x86-64 `Gpr`. The register and instruction semantics are absent. |
| `c0_asm` | 49 | `Stmt` from `c0` (L56) |
| `c0_call` | 383 | `short_forward_nonneg` from `c0_asm` (L223) |
| `c0_func` | 144 | `near_forward_any` from `c0_ir` (L136) |
| `c0_high` | 250 | `FCmd` from `c0_func` (L158) |
| `c0_high_hoare` | 34 | `nat_eqb` from `c0_high` (L336) |
| `c0_high_state` | 43 | `bv64_toNat_ofNat` from `c0_high_hoare` (L48) |
| `c0_ir` | 145 | `near_rel_forward` from `c0_call` (L46) |
| `c0_mem` | 42 | `site_runs_c0_stmt` from `c0_asm` (L48) |
| `k0_5_arena_sound` | 42, 202 | Word equality and the HStep proof for the binder computation need bit vectors and the machine state. |
| `k0_5_check_env_sound` | 6087 | Deriving the callee contract requires the checker locations and machine semantics. |
| `k0_5_check_helpers_sound` | 398–408 | The error postcondition requires HRunCtx and HStepWrap. |
| `k0_5_check_hi_a_sound` | 292 | `InferPost` from `k0_5_check_helpers_sound` (L379) |
| `k0_5_check_hi_sound` | 104 | `conv_out_of_lctx_push_pop` from `k0_5_check_hi_a_sound` (L929) |
| `k0_5_conv_eq_tm_sound` | 389 | `cc_alloc_node_seq` from `k0_5_conv_helpers_sound` (L4512) |
| `k0_5_conv_helpers_sound` | 131 | `k0_elim_scrut_word` from `k0_5_conv_spec` (L253) |
| `k0_5_conv_neut_hi_sound` | 130 | `cc_if_ok_seq` from `k0_5_conv_neut_sound` (L70) |
| `k0_5_conv_neut_sound` | 401 | `k0_arena_dec_alloc0` from `k0_5_conv_eq_tm_sound` (L517) |
| `k0_5_conv_spec` | 43, 2875 | HStep weakening and the machine error path require site and stack semantics. |
| `k0_5_core` | 1434 | `hcmd_len_if_le` from `c0_high_state` (L1117) |
| `k0_5_core_sound` | 1617 | The label dispatch requires CoreSpecLoadArena and the other machine contracts. |
| `k0_5_elf_sound` | 639 | `SpanDisjoint` from `c0_high_hoare` (L1303) |
| `k0_5_parse` | 118–290 | The ELF module includes both helper bodies. The full parser compiler API lies outside this root. |
| `k0_5_parse_helpers_sound` | 405 | `k0_add10` from `k0_5_sound` (L41) |
| `k0_5_parse_sound` | 1694 | `MemArenaMatch` from `k0_5_sound` (L977) |
| `k0_5_sound` | 977–980, 1003 | The memory relation requires byte reads, 64-bit pointers and the word layout proof. |
| `k0_5_start_elf_stages` | 796 | `FlatHeap` from `c0_high_hoare` (L1329) |
| `k0_5_start_helpers` | 831 | `WordBufAddr` from `c0_high_state` (L857) |
| `k0_5_start_sound` | 515 | `bv64_ofNat_ne0_of_pos` from `c0_high_state` (L39) |
| `k0_alg` | 3673 | `k0_soundness_meta_of_env_wf` from `k0_red_sound` (L1199) |
| `k0_domain_eval` | 59 | `de_triple_of_eq_l` from `k0_domain_eval_de` (L105) |
| `k0_domain_eval_base` | 290 | `pD` from `k0_domain_proj` (L132) |
| `k0_domain_eval_de` | 21 | `K0EvalSound` from `k0_domain_eval_ht` (L63) |
| `k0_domain_eval_ht` | 20 | `Env` from `k0_domain_eval_base` (L26) |
| `k0_domain_proj` | 17 | `D` from `k0_domain_tok` (L532) |
| `k0_domain_tok` | 67, 175–182, 532 | The recursive token order and its higher-universe predicate domain need a K1 encoding. |
| `k0_fund_aux` | 429 | `RelSubst` from `k0_fund_base` (L149) |
| `k0_fund_base` | 270 | `relTmInf_trans` from `k0_lr_inv` (L115) |
| `k0_fund_de1` | 106 | `FundDefEq` from `k0_fund_ht` (L59) |
| `k0_fund_de2` | 83 | `mkFundDefEqSort` from `k0_fund_de1` (L101) |
| `k0_fund_ht` | 1753 | `substs_wf_eq` from `k0_fund_wf` (L229) |
| `k0_fund_w` | 166 | `add_one_eq_succ` from `k0_fund_aux` (L69) |
| `k0_fund_wf` | 179 | `k0_lift_comm_general` from `k0_fund_w` (L717) |
| `k0_lr_inv` | 1060 | Lifting logical relations needs the domain model. |
| `k0_lr_inv_step` | 118 | `k0_pi_has_type_inv` from `k0_w_step` (L720) |
| `k0_lr_inv_step2` | 731 | `k0_def_eq_cong_wf` from `k0_w_step` (L357) |
| `k0_lr_rel` | 534 | `ExtCtx` from `k0_lr_subst` (L727) |
| `k0_lr_subst` | 1671 | `Env` from `k0_domain_eval_base` (L26) |
| `k0_red_sound` | 224 | `k0_validity_of_env_wf` from `k0_uniqueness` (L677) |
| `k0_regularity` | 1324 | `K0EmptyBound` from `k0_sort_valid` (L1080) |
| `k0_sort_valid` | 1061–1078 | The level bound for both typing endpoints must supply the sort validity proof. |
| `k0_w_step` | 431–432 | The W-type proof still needs assembly with the weakening lemmas. |
