# K0 and checked arenas on K1

Wave 3 maps **532 of 761 declarations** in the 21 files below at
`32d2b1270`, including **208 theorems**. Eight complete files contribute
305 declarations and thirteen partial files contribute 227. The project
exports **1,836 globals** in 25 K1 modules. IF had 470 declarations and
1,657 globals. This wave adds 62 declarations and 179 globals. The other
legacy files in `lib/c0` are outside this denominator.

The test compares legacy headers with parsed K1 items by owner, name and kind. It pins the exact ordered list for each partial file
and consumes each target once. Records become structs and the existential
`K0Reduces` becomes a dependent struct. Constructors, projections, benchmark
clients and 463 unmatched source items add no coverage.

The theorem column counts mapped theorems only. Assembly builders count
at the level of symbolic instructions. They establish no machine execution
result. Every new mapping uses the legacy spelling and module. The existing
cross-module owner map still applies.

| Legacy file in lib/c0 | IF | Wave 3 | Theorems | Legacy lines |
|---|---:|---:|---:|---:|
| k0_spec.hthr | 158/158 | 158/158 | 47 | 2356 |
| k0_exec.hthr | 40/40 | 40/40 | 30 | 823 |
| k0_batch.hthr | 34/34 | 34/34 | 27 | 803 |
| k0_lift.hthr | 19/19 | 19/19 | 19 | 253 |
| k0_scope.hthr | 15/15 | 15/15 | 12 | 250 |
| k0_subst.hthr | 13/13 | 13/13 | 13 | 239 |
| k0_primitive_levels.hthr | 9/9 | 9/9 | 8 | 139 |
| k0_transport.hthr | 1/6 | 1/6 | 1 | 79 |
| k0_weaken.hthr | 13/33 | 14/33 | 9 | 997 |
| k0_substitution.hthr | 11/39 | 12/39 | 5 | 1116 |
| k0_subst_cong.hthr | 11/26 | 12/26 | 7 | 379 |
| k0_inversion.hthr | 17/17 | 17/17 | 13 | 402 |
| k0_fund_main.hthr | 1/25 | 1/25 | 1 | 442 |
| k0_uniqueness.hthr | 6/42 | 7/42 | 6 | 1234 |
| k0_5_arena.hthr | 18/29 | 20/29 | 0 | 307 |
| k0_5_dag.hthr | 5/42 | 26/42 | 7 | 679 |
| k0_5_whnf.hthr | 57/77 | 58/77 | 0 | 1022 |
| k0_5_check.hthr | 41/52 | 42/52 | 0 | 1248 |
| k0_5_conv_sound.hthr | 1/22 | 1/22 | 1 | 671 |
| k0_5_check_sound.hthr | 0/21 | 5/21 | 0 | 576 |
| k0_5_elf.hthr | 0/42 | 28/42 | 2 | 658 |

The IF column includes ELF at zero for a consistent denominator.

## Reading the port

All declarations of each full file participate in one project. K1 module
boundaries follow the proof dependencies. In particular, using one traversal
for lift and substitution moves traversal ahead of several specification
definitions. The exact cross-file map lives in `tests/full_c0.rs`.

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
  The uniqueness fragment covers optional conversions, strict equality
  and squash formation.

### Executable boundary

* `k0_5_arena` models Slot, Atom, Stmt, Cmd, FCmd, HExpr and HCmd. It
  lowers high-level expressions, control flow, calls and argument spills
  into FCmd. Immediates retain the natural input to the legacy word
  constructor. Overflow, byte addressing on a physical heap and the
  x86-64 backend remain outside this model. `byteOffset` computes
  eight times the field index using transparent recursion for WHNF.
* The WHNF port builds the full substitution, lift and unwind program.
  The checker port includes both inference dispatchers, dependency and
  environment checking and all six lowered bodies. Legacy command lists
  expand to right-associated HSeq. Imported helper definitions from
  `c0_high`, `k0_5_core` and `k0_5_conv` receive no coverage.
* The DAG client uses natural indices and Boolean accumulation. It skips
  unused children and rejects a self-edge. This specialization earns no
  credit for the five word-level declarations at L47–94. Symbolic DAG
  assembly now includes the call, loop, skip and callee. Widths for the
  statement subset used here give a 194-byte callee body and 301-byte
  program. The two legacy hex vectors use natural byte values. Their lengths
  agree with the computed layout. A separate source check compared both
  byte lists with the legacy hex literals. Proving that an assembler emits
  these exact bytes remains open.
* The arena, WHNF and six checker functions lower conditionals and loops
  to fresh labels. Straight-line commands and SysV entry and exit sequences
  remain symbolic. `check_r0` through `check_r4` expose the five intermediate
  checker prefixes. There is no callee correctness claim.
* The ELF port encodes the 232-byte header and BSS descriptor using naturals
  for bytes. Direct byte arguments are intended to be in 0–255.
  Header length and recovery of arbitrary appended code are proved.
  The serializer splits the total size into three low bytes by structural
  recursion. It is intended for small inputs. The 20-word context initializer
  emits symbolic moves, loads, stores and the substitution-fuel shift.
  A separate source check compared header fields with packed ELF64 headers
  at file sizes 232, 255, 256, 65535, 65536 and 1048575, supplying the size
  bytes directly. The Linux syscall driver and executable image are missing.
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
  is a helper. No native callee or compiler correctness result is claimed.

## Verification

Run from the repository root.

```sh
cargo test -p heather-k1-corpus --test full_c0 -- --test-threads=4
cargo clippy --no-deps --all-targets -p heather-k1-corpus -- -D warnings
cargo test --release -p heather-k1-corpus --test full_c0 full_c0_bench -- --ignored --exact --nocapture
```

The regular test elaborates the project, rejects proof holes and axioms,
encodes the reference declarations, calls `heather_k1::wire::replay` and checks
the closed Bool answers with `Env::whnf`. The cache harness links the workspace
module builder outside the timers. It copies sources to a temporary tree and
changes an opaque theorem in each module in turn. Each build must report
exactly that owner, one changed proof hash and unchanged interfaces. Both
kernels verify every build and registry deltas are reloaded from disk.

The release benchmark warms up once and reports column medians over five
samples. Cold means an empty module cache. Warm uses the same source and cache.
The timed edit changes only the proof of `k0_lift_subst`. A fresh Linux process
per phase reads VmHWM in KiB at the end of the timed operation. Build bytes
cover live segment and registry files, excluding stale cache entries. Replay
reads the generated wire file before timing and uses the independent K1 kernel.
Closed evaluations reuse the replayed environment and check each answer after
timing. The test removes temporary artifacts on completion.

### Cloud release run

The IF figures are the historical medians from the previous README.
Wave 3 ran on an AMD EPYC 9V74 with rustc 1.100.1, overlapping the
regular tests. These runs have different loads and code revisions.

| Run | Phase | Modules rebuilt | ns | VmHWM KiB | Segment bytes | Registry bytes | Wire bytes |
|---|---|---:|---:|---:|---:|---:|---:|
| IF | Cold | 24 | 60168195071 | 308916 | 1795485 | 122 | — |
| IF | Warm | 0 | 81327649 | 14408 | 1795485 | 122 | — |
| IF | Opaque edit | 1 | 1355663774 | 45804 | 1799603 | 122 | — |
| IF | Independent replay | — | 1229918810 | 9340 | — | — | 699012 |
| Wave 3 | Cold | 25 | 35740110634 | 181180 | 1888798 | 122 | — |
| Wave 3 | Warm | 0 | 75520478 | 15184 | 1888798 | 122 | — |
| Wave 3 | Opaque edit | 1 | 777997696 | 32156 | 1892916 | 122 | — |
| Wave 3 | Independent replay | — | 1205637917 | 9840 | — | — | 734020 |

The regular test passed in 219.50 s and the release benchmark passed
in 415.77 s. Both exercised all 25 opaque edits with exactly one owner
rebuilt per edit. Clippy passed with warnings denied.

| Closed call | Answer | IF ns | Wave 3 ns |
|---|---|---:|---:|
| benchSubst | True | 294102 | 352944 |
| benchScope | True | 110492 | 127312 |
| benchOpen | False | 39358 | 46100 |
| benchDag | True | 11479712 | 12996530 |
| benchDecode | True | 287293 | 338641 |
| benchCycle | False | 246443 | 290219 |
| benchBatch | True | 299261 | 363119 |
| benchCheck | True | 207856 | 248345 |
| benchReject | False | 111534 | 128845 |
| benchWeaken | True | 111054 | 131829 |
| benchInversion | False | 45297 | 58047 |
| benchWhnf | True | 10723259 | 11120274 |
| benchWhnfError | False | 3382166 | 3835116 |
| benchAcyclic | True | 103777 | 133041 |
| benchBackEdge | False | 71518 | 87112 |
| benchCheckBody | True | 8865593 | 8684424 |
| benchMismatch | False | 22694583 | 10660099 |

## Missing declaration lines

Each number is the first line of one unmapped legacy declaration at
`32d2b1270`. The table covers the partial files in the coverage table.

| File | Lines |
|---|---|
| `k0_transport` | 13, 19, 25, 35, 66 |
| `k0_weaken` | 166, 203, 239, 287, 329, 414, 447, 515, 645, 675, 721, 768, 817, 910, 925, 947, 960, 982, 991 |
| `k0_substitution` | 126, 155, 198, 235, 272, 308, 356, 398, 461, 483, 516, 584, 714, 744, 790, 837, 886, 979, 994, 1014, 1021, 1042, 1064, 1072, 1083, 1093, 1105 |
| `k0_subst_cong` | 53, 88, 105, 127, 149, 164, 202, 208, 221, 229, 263, 277, 339, 354 |
| `k0_fund_main` | 42, 59, 68, 77, 101, 117, 133, 191, 208, 215, 245, 251, 266, 271, 283, 294, 311, 329, 347, 363, 385, 398, 416, 435 |
| `k0_uniqueness` | 91, 254, 259, 283, 315, 335, 364, 396, 425, 447, 456, 460, 495, 530, 593, 658, 677, 686, 691, 753, 822, 919, 1027, 1047, 1056, 1062, 1150, 1155, 1161, 1170, 1182, 1194, 1204, 1214, 1226 |
| `k0_5_arena` | 242, 246, 251, 256, 263, 265, 269, 275, 291 |
| `k0_5_dag` | 47, 54, 73, 83, 94, 107, 199, 206, 215, 253, 263, 279, 348, 504, 569, 618 |
| `k0_5_whnf` | 910, 911, 920, 921, 922, 932, 933, 934, 935, 946, 952, 953, 954, 963, 964, 979, 984, 999, 1008 |
| `k0_5_check` | 1190, 1196, 1211, 1232, 1233, 1234, 1235, 1236, 1237, 1239 |
| `k0_5_conv_sound` | 45, 88, 132, 140, 141, 142, 143, 144, 145, 146, 148, 159, 235, 281, 326, 380, 429, 479, 523, 569, 617 |
| `k0_5_elf` | 198, 439, 450, 462, 480, 481, 486, 492, 499, 503, 509, 517, 598, 654 |
| `k0_5_check_sound` | 46, 60, 69, 120, 167, 210, 259, 313, 323, 346, 370, 397, 432, 464, 495, 537 |

## Remaining source files

Line numbers below refer to the legacy files, with the `.hthr` suffix omitted.
Each row identifies one concrete dependency or proof obligation still needed
for a complete port. These are source-level gaps. No compiler failure is
implied for unattempted files.

Transport still maps only `k0_eta_cancel_under` at L55. L13, L19 and L25
require general weakening at `k0_weaken` L960. The Nat step at L35 needs
substitution and context conversion at L49–52. The J binder at L66 needs
variable conversion, weakening and substitution at L72–76.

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
| `k0_5_arena` | 242–307 | Byte generation, length and layout obligations and the SysV return contract at L291. |
| `k0_5_arena_sound` | 42, 202 | Word equality and the HStep proof for the binder computation need bit vectors and the machine state. |
| `k0_5_check` | 1190–1248 | Compiled size and layout bounds require instruction widths. |
| `k0_5_check_env_sound` | 6087 | `ProgAfterCheck` from `k0_5_check_sound` (L46) |
| `k0_5_check_helpers_sound` | 398–408 | The error postcondition requires HRunCtx and HStepWrap. |
| `k0_5_check_hi_a_sound` | 292 | `InferPost` from `k0_5_check_helpers_sound` (L379) |
| `k0_5_check_hi_sound` | 104 | `conv_out_of_lctx_push_pop` from `k0_5_check_hi_a_sound` (L929) |
| `k0_5_check_sound` | 46, 60–576 | Program locations, HStep contracts and dispatch proofs. |
| `k0_5_conv` | 241, 595 | The full same-leaf and type equality bodies are needed beyond the imported call builders. |
| `k0_5_conv_eq_tm_sound` | 389 | `cc_alloc_node_seq` from `k0_5_conv_helpers_sound` (L4512) |
| `k0_5_conv_helpers_sound` | 131 | `k0_elim_scrut_word` from `k0_5_conv_spec` (L253) |
| `k0_5_conv_neut_hi_sound` | 130 | `cc_if_ok_seq` from `k0_5_conv_neut_sound` (L70) |
| `k0_5_conv_neut_sound` | 401 | `k0_arena_dec_alloc0` from `k0_5_conv_eq_tm_sound` (L517) |
| `k0_5_conv_sound` | 45–224, 235–671 | Compiled locations and lifted callee contracts, including neutral equality at L654. |
| `k0_5_conv_spec` | 43, 2875 | HStep weakening and the machine error path require site and stack semantics. |
| `k0_5_core` | 1434 | `hcmd_len_if_le` from `c0_high_state` (L1117) |
| `k0_5_core_sound` | 1617 | The label dispatch requires CoreSpecLoadArena and the other machine contracts. |
| `k0_5_dag` | 47–157, 199–223, 253–557, 569, 618 | Word semantics, assembly and jump correctness, execution and equality with the two byte vectors. |
| `k0_5_elf` | 198–658 | The syscall driver needs pack8 at L234, followed by linking, size bounds and the exit contract. |
| `k0_5_elf_sound` | 639 | `SpanDisjoint` from `c0_high_hoare` (L1303) |
| `k0_5_parse` | 74 | `HExpr` from `c0_high` (L483) |
| `k0_5_parse_helpers_sound` | 405 | `k0_add10` from `k0_5_sound` (L41) |
| `k0_5_parse_sound` | 1694 | `MemArenaMatch` from `k0_5_sound` (L977) |
| `k0_5_sound` | 977–980, 1003 | The memory relation requires byte reads, 64-bit pointers and the word layout proof. |
| `k0_5_start_elf_stages` | 796 | `FlatHeap` from `c0_high_hoare` (L1329) |
| `k0_5_start_helpers` | 831 | `WordBufAddr` from `c0_high_state` (L857) |
| `k0_5_start_sound` | 515 | `bv64_ofNat_ne0_of_pos` from `c0_high_state` (L39) |
| `k0_5_whnf` | 910–994, 999–1022 | Exact code lengths, compiled bound and SysV return. |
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
| `k0_fund_main` | 42–89, 101–442 | Prefix induction needs fund_de_step at L53. Domain semantics and logical relations block the remaining injectivity proofs. |
| `k0_fund_w` | 166 | `add_one_eq_succ` from `k0_fund_aux` (L69) |
| `k0_fund_wf` | 179 | `k0_lift_comm_general` from `k0_fund_w` (L717) |
| `k0_lr_inv` | 1060 | `k0_weaken_has_type` from `k0_weaken` (L982) |
| `k0_lr_inv_step` | 118 | `k0_pi_has_type_inv` from `k0_w_step` (L720) |
| `k0_lr_inv_step2` | 731 | `k0_def_eq_cong_wf` from `k0_w_step` (L357) |
| `k0_lr_rel` | 534 | `ExtCtx` from `k0_lr_subst` (L727) |
| `k0_lr_subst` | 1671 | `Env` from `k0_domain_eval_base` (L26) |
| `k0_red_sound` | 224 | `k0_validity_of_env_wf` from `k0_uniqueness` (L677) |
| `k0_regularity` | 1324 | `K0EmptyBound` from `k0_sort_valid` (L1080) |
| `k0_sort_valid` | 1061–1078 | The level bound for both typing endpoints must supply the sort validity proof. |
| `k0_subst_cong` | 53–74, 88–192, 202–216, 221–258, 263–321, 339–379 | Substituting equal values hit elaboration depth at the application congruence premise. Suffix movement, pair extension and final congruence remain. |
| `k0_substitution` | 126–192, 198–1116 | Lookup under a binder, context and rule transport, induction at L1042 and context conversion. |
| `k0_transport` | 49 | `k0_subst_def_eq_ty` from `k0_substitution` (L1072) |
| `k0_uniqueness` | 91–1234 | Raw inversion, validity and uniqueness require regularity and injectivity. |
| `k0_w_step` | 431–432 | Two successive uses of `k0_weaken_has_type` from `k0_weaken` L982. |
| `k0_weaken` | 166–391, 414–997 | Remaining typing and term equality rules, their assembly and induction at L960. |
