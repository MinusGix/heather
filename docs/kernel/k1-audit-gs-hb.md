# HC review of GS through HB

Reviewed the merged tree at `e6d198cbecc41b2ce752613d0453da42594f48cc`. Paths below start at `crates/`. This is a partial functional review and regression run. It does not establish security or general checker soundness. No new adversarial inputs were generated. The five detailed scopes in the request determine the verdicts. GT and GV are included through the merged code. GW, GX and GY have no separate assessment.

## Ranked findings

These are lifecycle and test coverage findings. No CRIT or HIGH functional failure was demonstrated. An incomplete review cannot establish zero CRIT/HIGH findings.

| Rank | Lane and location | Evidence and effect | Suggested change |
|---|---|---|---|
| MED | GS · `k1-modules/src/storage.rs:258–271,514–515` | Each distinct nonempty delta gets its own name. Publishing revisions A, B, then an empty delta leaves both digest files on this path. An interrupted publication after the delta rename can also leave an unreferenced file. Disk use can grow with historical revisions. Old readers explain why immediate deletion is unsafe. | Provide offline collection with readers and writers stopped. Mark referenced digests from all live segments, then remove only unreferenced cache-owned files. Test A/B with A held open through publication. |
| LOW | GU · `k1-derive/tests/replay.rs:185–193,314–354` | The higher-sort example exercises reference projection. The direct arena byte comparison uses two Nat fields, zero universe parameters and sort zero. Those successes leave cross-backend higher-sort parity unmeasured by this comparison. | Parameterize the comparison over the higher-sort record, a universe parameter, an empty family and a recursive tree. Compare supported results and error classes separately. |
| LOW | HA · `k1-owned/tests/phase3.rs:78–84,89–94` | The Rust AXPY oracle wraps addition but uses ordinary multiplication in `2 * ys[i]`. A valid length-one input with `ys[0] = 1 << 63` would overflow the debug oracle before comparison. The separate large-product check uses C. | Use `ys[i].wrapping_mul(2)` and include that vector with destination 7, expecting 7. |

## Verdicts

| Lane | Verdict | Basis |
|---|---|---|
| GS | WITHHOLD | Sequential cache replay covered. Concurrent publication and link handling lack independent runtime confirmation. |
| GU | WITHHOLD | Rollback covered. Higher-universe and complex family parity remains partial. |
| GZ | SIGN OFF | No CRIT/HIGH functional findings in the reviewed Nat lowering. Both compiled swap parities, fault results and guarded recursion passed. |
| HA | WITHHOLD | The native arithmetic and IR tests cover bounded examples. External artifact and certificate pairing assurance remains incomplete. |
| HB | WITHHOLD | Existing differential fixtures only. The requested independent set of five or more new negative wires was not run. |

## Evidence by lane

### GS

`k1-modules/src/storage.rs:224–238,274–286,343–348,514–515` writes and syncs a fresh temporary file, renames it and syncs the parent on Unix. Delta publication precedes segment publication. A reader of an old segment can still resolve its digest. A parent sync error after rename reports failure even though the new name is already visible. Cleanup targets the temporary name. The loader assumes a trusted directory, checks regular-file metadata and verifies nonzero digests before decoding. The metadata check distinguishes symlinks from ordinary files. A hard link to a regular file is itself a regular file.

At `storage.rs:180–188,420–423,677–688` the reader recomputes cumulative helper flags and compares stored rows. Slot reuse compares interface, unfolding and proof identities. `k1-modules/tests/project.rs:912–940` checks all three misses, then zero, then only measured after a proof edit. Both kernels replay the project and the arena replays the app segment.

`elab-v2-arena/src/decreases.rs:466–480,592–603,862` separates loop inputs from scoped bodies and elaborates the header. The relevant shadowing and loop-child cases are in `elab-v2-arena/tests/decreases_acc.rs:384–415`. A header argument named like the function and a for capture are local references in their scopes.

### GU

`k1-derive/src/lib.rs:342–363` builds the family from the block's sort, parameters and universe count before opening a checkpoint. Failed root emission rewinds directly. Failed checking delegates to `k1-arena/src/rewind.rs:55–95`, which removes recorded intern entries and restores node, hash, level, offset and argument state. `elab-v2-arena/src/derive_wire.rs:102–131` retries unsupported fields with the earlier prefix and records arity, names and registry rows after success.

The two interning modes in `k1-derive/tests/replay.rs:314–354` check a zero-fuel failure, node count, absence of slot 3, subsequent IDs 3 and 4, encoded bytes and replay. Reference examples at lines 103–193 include lists, trees, empty records and empty enums. Indexed and mutual targets are explicit exclusions at `lib.rs:344–345`. The review did not measure allocator capacity or exhaust nested field shapes.

### GZ

`k1-codegen/src/decreases.rs:43–68,162–172` converts a binder index to argument position with checked subtraction, checks the adjacent equation's telescope and application spine, and requires the callback argument at that position to be in the smaller set. The adjacent reflexivity regression starts at line 191.

`k1-codegen/src/c99.rs:103–122` emits all RHS evaluations before any slot write. For `swap(7,n,42)` this preserves the old first argument when assigning the third. The expected results are 42 at 100000 and 7 at 100001. Pending successors have a pre-increment limit and a separate check against remaining headroom at return. `k1-codegen/tests/wave1_codegen.rs:222–250` checks both parities and two residual overflow cases. Reaching the pending counter limit itself was reviewed statically.

The 128-frame constant at `k1-codegen/src/lib.rs:107` feeds both `src/eval.rs:65` and `src/c99.rs:133`. The scrutinee regression at `tests/wave1_codegen.rs:250` complements the closure and fold depth cases at `tests/oracle.rs:208,229`.

### HA

`k1-owned/src/lib.rs:85–113,129–154` permits repeated shared loans, checks moved places and requires bounds witnesses. The model uses allocation IDs. It assumes foreign callers honor the allocation and exclusivity contract. `k1-owned/tests/phase3.rs:6–20` covers the AXPY loan conflict, a moved destination, and missing or unrelated length evidence for the paired kernels.

`tests/phase3.rs:24–121` links the four objects against generated headers. Checks include empty and singleton inputs, sentinel preservation, modular dot product and AXPY, first differing index or length for memcmp, and clamp with reversed limits. For example, the equal empty pair returns index 0 and the reversed limits 3 and 1 yield 1. The large-product case expects MAX−1 for the dot product and MAX−2 for the updated element.

`k1-owned/src/reference.rs:503–509,598–611` compares inferred ABI with IR, compares the supplied C and object bytes, then recompiles and compares the complete certificate. This is a reproducibility check tied to the toolchain. `tests/phase3.rs:125–149` covers single-byte C and object changes, parameter order, undefined-symbol metadata and hashes. An external header is not an argument to this API. Independent checks of distributed headers, stale or swapped bundles and single-byte symbol edits remain outside this run.

### HB

`k1-corpus/selfcheck/expr.hthr:12–13,34–36` retains the three J children. `decoder.hthr:165–193` constructs identity, reflexivity and eliminator nodes. In `check.hthr:439–446` the identity endpoints are checked at the given type and reflexivity repeats one endpoint. Lines 372–387 check the J family over the shifted path, require the branch at reflexivity and return the motive at the other endpoint and supplied path.

Lines 389–408 and 443–446 check the squash carrier and witness, keep the elimination result squashed and require the normalized payload type to be Empty for UnsquashEmpty. Coinductive declarations enter through `decoder.hthr:429–455`. `check.hthr:793–834` builds plain and recursive observations separately, checks recursive index arity, rebases the child telescope and places Corec after the observation slots.

The existing harness at `k1-corpus/tests/selfcheck.rs:77–102,141,253–274,343–353,562,622` mixes direct term checks, native wire replay and self-replay. Its counters span multiple kinds of examples. They cannot be read as a count of distinct newly constructed invalid HB wires.

## Verification

150 passed, 0 failed, 1 ignored benchmark, 41 filtered out across three partial debug runs. The existing selfcheck counter assertion passed with 126 rejected and 79 accepted verdicts. No disagreement surfaced in the comparisons exercised. These verdicts are internal to one test.

The first command started with a fresh worktree target directory and the available Cargo dependency cache. The other commands reused build artifacts. The project fixtures include cold and warm module caches. `scripts/master-status` recorded the last green master as `2b4e84cc7a7b` (1d 3h old at inspection), with no green full suite recorded for this base.

| Command | Target counts passed | Failed | Ignored | Filtered |
|---|---|---:|---:|---:|
| 1 | elab lib 30, decreases_acc 13, derive_wire 3, codegen lib 2, oracle 21, selfcheck 2, derive lib 0, replay 22, modules lib 2, project 30, owned lib 0, owned 8, phase3 3 (136 total) | 0 | 0 | 0 |
| 2 | wave1_codegen 10 | 0 | 0 | 0 |
| 3 | rewind 4 | 0 | 1 | 41 |

```bash
source ../.heather-tools/activate; cargo test --locked -p heather-k1-derive -p heather-k1-owned -p heather-k1-modules -p heather-k1-codegen -p heather-k1-corpus -p heather-elab-v2-arena --lib --test replay --test owned --test phase3 --test project --test oracle --test selfcheck --test decreases_acc --test derive_wire
source ../.heather-tools/activate; cargo test --locked -p heather-k1-codegen --test wave1_codegen
source ../.heather-tools/activate; cargo test --locked --manifest-path crates/k1-arena/Cargo.toml --lib rewind
```

<details>
<summary>Revision checks and source inspection commands</summary>

Commands grouped by working directory. The initial checkout and its stale tracking ref differed from the requested base. The new worktree matched both the fetched ref and the remote. The last inspection pipeline printed a broken pipe from truncating numbered output with head and found no matching selfcheck Markdown filename. Neither was a test failure.

```bash
# /workspace/heather
git status -sb; git rev-parse HEAD origin/master; git ls-remote origin refs/heads/master refs/heads/k1/audit-gs-hb; ls ../.heather-tools; find .. -name cargo -type f | head; ls AGENTS.md docs/{,kernel/}AGENTS.md
head -80 AGENTS.md; cat ../.heather-tools/activate | head -25; git branch --list k1/audit-gs-hb
git fetch origin master && scripts/master-status; git worktree add -b k1/audit-gs-hb ../hc e6d198cbe
# /workspace/hc
git status -sb; git rev-parse HEAD origin/master; head -15 AGENTS.md; for d in crates/{k1-{derive,owned,codegen,modules,corpus},elab-v2-arena}; do head -2 $d/Cargo.toml; ls $d/tests | head -20; done; source ../.heather-tools/activate; cargo --version; git log --oneline -15
git log --oneline -21 | tail -6; grep -nE '^(pub.* )?fn ' crates/{k1-derive/tests/replay,k1-owned/tests/phase3,k1-corpus/tests/selfcheck,elab-v2-arena/tests/derive_wire}.rs | cut -c 1-110; grep -nE 'pending|next_|128|tail_loop' crates/k1-codegen/src/c99.rs | head -35
sed -n '314,390p' crates/k1-derive/tests/replay.rs; sed -n '24,84p' crates/k1-owned/tests/phase3.rs; nl -ba crates/k1-codegen/src/c99.rs | sed -n '84,125p'; grep -nE '128|parameter|position' crates/k1-codegen/src/decreases.rs; grep -nE 'helper|sidecar|warm' crates/k1-modules/tests/project.rs | tail -18
grep -nE 'sidecar|rename|remove_file' crates/k1-modules/src/storage.rs | tail -25; grep -nE 'While|For |header' crates/elab-v2-arena/src/decreases.rs; grep -nE 'rewind|checkpoint|univ_params' crates/{k1-derive/src/*.rs,elab-v2-arena/src/derive_wire.rs} | tail -22; grep -nE '128|swap|tail_|overflow' crates/k1-codegen/{src/*.rs,tests/oracle.rs} | tail -25; grep -nE 'J |Squash|Corec|CoIndDecl|Out ' crates/k1-corpus/selfcheck/check.hthr | tail -20
nl -ba crates/k1-modules/src/storage.rs | sed -n '241,281p'; nl -ba crates/k1-modules/tests/project.rs | sed -n '912,945p'; grep -nE 'fn |strict' crates/k1-codegen/src/decreases.rs | tail -22; grep -nE 'EJ\(|EId\(|ERefl\(|EOut\(|ECo|Corec' crates/k1-corpus/selfcheck/{decoder,check,expr}.hthr | grep -E 'decoder|expr|with ' | head -22; grep -nE 'CompileCert|fn verify' crates/k1-owned/src/*.rs | head -15; grep -nE 'fn |level' crates/elab-v2-arena/tests/derive_wire.rs
head -27 crates/k1-corpus/tests/selfcheck.rs; sed -n '77,102p' crates/k1-corpus/tests/selfcheck.rs; nl -ba crates/k1-codegen/src/decreases.rs | sed -n '42,69p;155,175p'; nl -ba crates/k1-owned/src/reference.rs | sed -n '598,627p'; grep -nE 'fn |swap' crates/k1-codegen/tests/oracle.rs | grep -E 'walk|tail|swap|depth|rotate|decreases'; grep -nE 'fn .*\(' crates/elab-v2-arena/tests/decreases_acc.rs | tail -18; grep -nE 'fn |CoInd' crates/k1-corpus/selfcheck/check.hthr | tail -13
grep -nE 'verdicts|fn (paths_and_squash|observations|reject|accept)|assert_eq!.*(native|expected)' crates/k1-corpus/tests/selfcheck.rs; grep -nE 'decreases |swap|rotate' crates/k1-codegen/tests/*.rs | head -20; nl -ba crates/k1-modules/src/storage.rs | sed -n '282,297p'; nl -ba crates/k1-derive/tests/replay.rs | sed -n '183,194p'; grep -n 'FRAME_LIMIT' crates/k1-codegen/src/*.rs; git status --short
nl -ba crates/k1-codegen/tests/wave1_codegen.rs | sed -n '196,211p;225,250p'; nl -ba crates/elab-v2-arena/src/derive_wire.rs | sed -n '96,131p'; grep -nEi 'termination|helper|flags' crates/k1-modules/src/storage.rs | head -25; grep -nE 'alias|linear|bound|ABI|abi' crates/k1-owned/src/*.rs | head -18; grep -n 'fn ' crates/k1-owned/tests/owned.rs | head -20; ps -C selfcheck-f39d86f06bf6f2f8 -o etime,pcpu,rss
nl -ba crates/k1-owned/tests/phase3.rs | sed -n '86,155p'; nl -ba crates/k1-owned/src/lib.rs | sed -n '85,129p'; nl -ba crates/k1-modules/src/storage.rs | sed -n '220,238p;673,688p'; nl -ba crates/k1-derive/src/lib.rs | sed -n '340,365p'; nl -ba crates/k1-corpus/selfcheck/check.hthr | sed -n '371,408p'; command -v gcc
grep -nE 'fn add_checked|fn rewind' crates/k1-arena/src/*.rs; grep -nE 'write_delta|publish\(' crates/k1-modules/src/storage.rs; nl -ba crates/k1-corpus/selfcheck/check.hthr | sed -n '815,845p'; nl -ba crates/k1-corpus/tests/selfcheck.rs | sed -n '245,274p'; grep -nE 'fn |enum |struct ' crates/k1-corpus/selfcheck/decoder.hthr | tail -12; git diff --stat origin/master
nl -ba crates/k1-arena/src/rewind.rs | sed -n '55,105p'; nl -ba crates/k1-corpus/selfcheck/check.hthr | sed -n '793,814p'; nl -ba crates/k1-modules/src/storage.rs | sed -n '334,350p'; grep -nE 'fn .*\(' crates/k1-arena/src/rewind_tests.rs; ps -C selfcheck-f39d86f06bf6f2f8 -o etime,pcpu,rss
ps -C selfcheck-f39d86f06bf6f2f8 -o etime,pcpu,rss; nl -ba crates/k1-owned/tests/phase3.rs | head -23; nl -ba crates/k1-codegen/tests/wave1_codegen.rs | sed -n '250,270p'; nl -ba crates/elab-v2-arena/src/decreases.rs | sed -n '466,485p'; grep -n 'selfcheck' docs/kernel/*selfcheck*md | tail -6
git diff --cached --check
git diff --cached --name-only
git status -sb
git rev-parse HEAD
git ls-remote origin refs/heads/k1/audit-gs-hb
```

</details>
