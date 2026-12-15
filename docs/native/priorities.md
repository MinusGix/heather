# Native compiler priorities

**15 December 2026** · [Architecture](architecture.md) · [Research map](../research-tree-map.md)

**Goal** — prove that a call to the public System V symbol returns the
Heather source result and performs only the permitted writes.
`EndToEnd` covers the middle of that proof, from the reflected program
to machine code. The two ends have different coverage.

**Regeneration is fixed.** All 100 linked programs rebuilt and matched on
recheck. [Separate proofs for leaf selection and loop filtering](../../issues/owned-soa-insert-staging.md)
unblocked the four slot-map and indexed-heap insertions at normal kernel fuel.

## P0 · Four parallel tasks and their integration

Start **R** and **S** together. **B** and **A** can proceed independently.
**T** combines the results of R and S as each source pattern becomes available.

| Area | Done | Partway done | What remains |
|---|---|---|---|
| **R** · [Source reflection](../../issues/owned-fn-source-pin.md) | Guarded reads, writes, folds and [indexed updates](../../lib/_tests/lang/ownership/owned_pin_mut_loop_tests.hthr) agree with source. The checker rejects a changed increment and missing write-back. | `pin_updates` needs two word lists, a named operation and a totality proof. | Handle a loop with several live outputs. Infer the operation from the reflected body. |
| **S** · [System V](../../lib/native/bytes_level/bytes_level_sysv.hthr) | **77/83** linked owned exports have checked entries. [Triple stats](../../lib/_tests/native/bytes_level/bytes_level_sysv_sret_tests.hthr) returns three words through a hidden pointer. | The pointer proof covers one slice. Six adapters remain outside the proof. | Handle four slot-map symbols with stacked arguments, then two ring pushes with four result words. |
| **B** · [One backend](../../issues/bytes-level-translation.md) | The kernel proved **17/17** programs fit. [SHA-512 T1](#backend-migration) has a machine proof. | All 20 export rows still use the old compiler. The pilot uses more code and stack space. | Preserve the scanner’s extra labels. Check completion, bounds and speed before switching rows. |
| **A** · [Stack arguments](../../issues/bytes-level-parameter-abi-cap.md) | Word 9 survives two calls with a spill and a saved register. The frameless case has a setup-to-cleanup proof. | The [framed reload](../../lib/_tests/native/bytes_level/bytes_level_incoming_frame_tests.hthr) assumes earlier writes stayed below the return address. Production still caps calls at **eight** words. | Prove the write bound across both calls. Integrate with `Program::lower`. |
| **T** · [Source to public symbol](../../lib/lang/ownership/owned_pin_sysv.hthr) | `fetch`, `store_at`, `checksum` and `histogram` have source-to-symbol proofs. | A [separate client](../../crates/cli/tests/native_owned.rs) combines emitted certificates with source proofs for the read, checksum and histogram. | Generate that composition automatically and report source coverage per symbol. |

### What those checks look like

- **R → T** · After `prove_spec_total`, use `generate pin_updates("histogram", "count_key");`.
  For keys `[1, 0, 3, 1]` and counts `[u64::MAX, 4]`, the result is `[0, 6]`.
  Index 3 is skipped and the first counter wraps.
- **S** · `abi_triple_stats([10, 3, 25, 7, 15])` writes `(3, 25, 60)` at
  offsets 0, 8 and 16 and returns the destination address in RAX.
  The caller supplies a separate writable span of at least 24 bytes.
  The wrapper uses 16 stack bytes, down from 24.
- **A** · The [framed call](../../lib/_tests/native/bytes_level/bytes_level_incoming_frame_tests.hthr)
  saves RDI in slot 0, spills RAX to slot 1 and protects the return address
  at slot 2. It reloads word 9 from slot 5, returns **90 with 56 bytes**
  and faults with **55**.
- **Scope** · The [CLI](../../crates/cli/src/owned.rs) reports which adapter
  bytes it certifies. Rust wrappers, linking, loading and Linux process
  startup are separate claims.

## P1 · Calls, optimization and collections

| Area | Done | Partway done | What remains |
|---|---|---|---|
| **W** · [Wide public calls](../../lib/_tests/native/bytes_level/bytes_level_sysv_tests.hthr) | Public calls can read two full-width stack words. | The ninth-word proof covers internal calls. Narrow stack arguments work in one verified frame shape. | Prove a public ninth word and an eight-word call with narrow stack arguments. |
| **V** · [One width per local](../../issues/bytes-level-single-width-locals.md) | A [zero-trip reproducer](../../issues/bytes-level-loop-zero-copy-widths.md) isolates the mismatch. | For input `256` and zero trips, one path returns `16`, the other `0`. Locals still have multiple width views. | Fix the copy semantics. After B, use one width per local and explicit resizes. |
| **P** · [Generic replay stages](../../crates/cli/src/owned/staged.rs) | Both solvers certify. Corrupting a loop survivor fails at the affected round. | [Replay](../../lib/native/bytes_level/bytes_level_replay.hthr) checks each round. The CLI still spells out individual stages. | Reorder two legal passes using one reusable proof format, with no new Rust cases. |
| **F** · [Facts across calls](../../lib/native/bytes_level/bytes_level_specialize.hthr) | A checked argument fact can specialize one call. | Other callers retain the general routine. Passing a slice bound into a loop is the next case. | Prove the loop can omit one length check. Keep the check for arbitrary slices. |
| **M** · [Cost baselines](native-benchmarking.md) | `scripts/bench-native --check` compares linked runs to a snapshot. | The [performance harness](../../perf/README.md) and native benchmarks cover different costs. | Measure a lookup, scanner, solver and allocator together. Separate compile, proof, memory and runtime costs. |
| **G** · [Growable storage](../../lib/native/data/poly_arena_containers_native.hthr) | Arena vectors double capacity and copy live words. | [Copy proofs and runs](../../lib/_tests/native/poly_arena_containers_tests.hthr) cover the demo inside one slab. | Expose reserve, push and read. Prove two growths preserve values and define failure on exhaustion. |
| **C** · [Map refinement](../../lib/native/data/poly_soa_containers_native.hthr) | Typed lookup, insertion and removal run on full-width keys and values. | The distance, key and value arrays use caller storage. Their relation to the [abstract map](../../lib/std/data/robin_hood.hthr) needs a proof. | Prove lookup for every valid state, then replacement and backward-shift deletion. |
| **H** · [Growable map test](../../lib/_tests/native/poly_arena_containers_tests.hthr) | The arena demo rehashes colliding keys through repeated growth. | It packs one byte each for key and value and reserves key zero. | Combine G and C. Prove rehash preserves all bindings. Test zero, keys above 255, deletion and exhaustion. |

## P2 · Measured plan selection

| Area | Done | Partway done | What remains |
|---|---|---|---|
| **O** · [Plan selection](performance-modeling-showcase.md) | A CPU model estimates costs. The proof checker validates the chosen plan. | Predictions alone cannot establish a speedup across working sets. | Compare schedules and register plans against M. Report runtime, code size and checking cost separately. |

## Dependency graph

Solid arrows mark required inputs. Dotted arrows indicate a useful order or
a test case. For example, **G + C** are required for **H**, and **A** makes
wider map signatures easier to support.

```mermaid
flowchart LR
    R["R · Source reflection"] --> T["T · Source to public symbol"]
    S["S · System V shim"] --> T
    S --> W["W · Wide public calls"]
    A["A · Stack arguments"] --> W
    B["B · One backend"] -.-> V["V · One width per local"]
    P["P · Generic replay stages"] -.-> F["F · Facts across calls"]
    M["M · Cost baselines"] --> O["O · Measured plan selection"]
    F -.-> O
    G["G · Growable storage"] --> H["H · Growable map test"]
    C["C · Map refinement"] --> H
    C -.-> F
    A -.-> H
    classDef first stroke-width:3px
    class R,S,T,B,A first
```

## Backend migration

The [word export theorem](../../lib/native/bytes_level/bytes_level_from_function_ir_export.hthr)
and [SHA-512 T1 certificate](../../lib/_tests/native/bytes_level/bytes_level_from_function_ir_export_tests.hthr)
cover all six input words at the internal label. The proof checks completion,
optimizer replay, planning, lowering, bytes and entry offset **80**.

| T1 including two helpers | Code | Certified stack bound |
|---|---:|---:|
| [Legacy linked implementation](../../crates/linked/generated/sha512_t1.s) | 221 B | 80 B |
| Shared backend pilot | 235 B | 184 B |

Both matched a reference on 64 combinations of zero and all-ones words
and 100,000 seeded random inputs.

### Remaining migration checks

- [x] [Stage fit proofs](../../lib/_tests/native/bytes_level/bytes_level_from_function_ir_staged_tests.hthr) for `Sha256::compress`, `Sha256::update`, `Sha256::finish`, `scan_token` and `List::scan_tokens`. The kernel checks the two halves of the SHA round table separately and rebuilds scanner permissions in groups of up to four routines.
- [ ] Preserve the scanner’s extra entry labels. Compare behavior, refusal cases, stack bounds and runtime for both backends.
- [ ] Switch all 20 rows in [EXPORTS.tsv](../../crates/linked/generated/EXPORTS.tsv). Retire the old buffer lowering after its last client migrates. Audit `native_compile*` ELF clients separately.

<details>
<summary>Reproduce the certificate and differential check on x86-64 Linux</summary>

From the checkout root with a release build, Python 3 and a C toolchain,
extract the checked entry offset and bytes, then load both implementations
in one shared object.

```sh
set -e
pilot=lib/_tests/native/bytes_level/bytes_level_from_function_ir_export_tests.hthr
target/release/heather check --limits dev --kernel-workers 1 --cache-dir target/cli-check-images --deny-axioms --review "$pilot"
target/release/heather eval --limits dev --kernel-workers 1 --cache-dir target/cli-check-images --check "$pilot" 'sha512_t1_artifact()' > target/sha512-t1-artifact.txt
python3 -I - <<'PY'
import ctypes as c, itertools, json, pathlib, random, subprocess, tempfile
offset, *code = json.loads(pathlib.Path("target/sha512-t1-artifact.txt").read_text().splitlines()[-1])
assert offset == 80 and len(code) == 235
with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/both.so"
    asm = ".text\n.globl shared_t1\n.byte " + ",".join(map(str, code[:offset]))
    asm += "\nshared_t1:\n.byte " + ",".join(map(str, code[offset:])) + "\n"
    subprocess.run(["cc", "-nostdlib", "-shared", "-Wl,-z,noexecstack", "-o", so,
                    "crates/linked/generated/sha512_t1.s", "-x", "assembler", "-"],
                   input=asm, text=True, check=True)
    lib = c.CDLL(so)
    t1 = c.CFUNCTYPE(c.c_uint64, *([c.c_uint64] * 6))
    old, new = t1(("sha512_t1", lib)), t1(("shared_t1", lib))
    mask, rng = 2**64 - 1, random.Random(512)
    cases = (tuple(rng.getrandbits(64) for _ in range(6)) for _ in range(100000))
    for i, args in enumerate(itertools.chain(itertools.product((0, mask), repeat=6), cases), 1):
        h, e, f, g, k, w = args
        def r(n):
            return (e >> n) | (e << (64 - n))
        expected = h + (r(14) ^ r(18) ^ r(41)) + ((e & f) ^ (~e & g)) + k + w
        assert old(*args) == new(*args) == (expected & mask), args
    print(i, "cases passed")
PY
```

</details>

## Shared interfaces

- **R + S + T** agree on the argument, mutation and result layout. Coordinate
  changes to [certificate generation](../../crates/cli/src/owned.rs) with **P**.
- **S + A** share stack offsets and room accounting. **A + B** coordinate
  changes to call lowering. **V** can test zero-trip loops independently.
- **G + C** agree on storage ownership, capacity and failure semantics.
  **H** is one compiler workload alongside the scanner, solvers and arena demos.
- **Integration** uses `scripts/linked`, `scripts/linked --check` and the
  [relevant tests](../../CLAUDE.md) on the combined tree. Update the
  [research map](../research-tree-map.md) with the exact claim and limits.
