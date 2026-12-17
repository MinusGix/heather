# What Heather claims about K0, its Lean twin and K0.5

This is the one place those claims are stated. Other documents link here and
do not restate them. Every entry names five things: the theorem, its
hypotheses in words, what checked it, the commit at which that was last done,
and the command that does it again. An entry that cannot name its command is
under "Not claimed".

The findings that shaped this page are in
[`trust-audit-2026-12.md`](trust-audit-2026-12.md). Design history is in
[`core-kernel-bootstrap-design.md`](core-kernel-bootstrap-design.md).

Words used here:

- **Ψ** is the production kernel (`crates/kernel`). It has no soundness proof.
- **K0** is the layer-free core theory and `k0_check`, its Rust checker
  (`crates/core-kernel`). `k0_check` has no soundness proof.
- **`k0_lean`** is the same checker in Lean 4 (`crates/core-kernel/lean`).
- **"K0 verified X"** means: the statement the exporter produced for X was
  accepted by `k0_check --max-level 3` with no axioms admitted. It says
  nothing about whether that statement is the one in the Heather source; the
  exporter is not verified, so someone has to read the exported statement.
- **No axioms of our own**: the Lean proofs use `propext`, `Classical.choice`
  and `Quot.sound`, Lean's three standard axioms, and nothing else.

## 1. The Lean checking function is sound

| | |
|---|---|
| Theorem | `CoreKernel.Spec.checkEnvFast_sound` (`lean/CoreKernel/Spec/FastSoundness.lean`) |
| Says | For every arena, declaration list and configuration, the environment `checkEnvFast` returns is well formed by the declarative rules (`Fundamental.EnvWF`): each accepted declaration has its stated type. |
| Hypotheses | None. |
| Checked by | The Lean 4 kernel, Lean 4.35.0 (`lean/lean-toolchain`). `Spec/AxiomGuard.lean` fails the build if the theorem comes to depend on any axiom beyond the three standard ones, `sorryAx` included. |
| As of | `c8f15c8` |
| Command | `cd crates/core-kernel/lean && lake build k0_lean` |

It is a theorem about the function `checkEnvFast` applied to an already
decoded arena. It does not cover reading the file: the decoders
(`WireLex.lean`, `FastWire.lean`), `Main.lean`, and the worker pool behind
`--parallel` (`runFastParallelIO`) are unproved Lean, and so is Lean's
compiler and runtime. `checkEnvFast_of_all_verified` relates an all-accepted
parallel result to the serial function; the pool that produces the result is
not part of it ([`issues/k0-lean-driver-and-decoders-unproved.md`](../../issues/k0-lean-driver-and-decoders-unproved.md)).

## 2. With levels at most 3 and no axioms, it accepts nothing inconsistent

| | |
|---|---|
| Theorem | `CoreKernel.Spec.checkEnvFast_le3_consistent`, with `checkEnvFast_le3_no_empty` and `checkEnvFast_le3_no_sEmpty` |
| Says | The accepted environment has a set-theoretic model, so no accepted declaration proves `Empty` or `SEmpty`. |
| Hypotheses | `cfg.maxLevel = some 3` and `cfg.allowAxioms = false`. On the command line that is `--max-level 3` and no `--allow-axioms`; `--max-level` has no default, so a run without it is covered by claim 1 only. |
| Checked by | As claim 1. |
| As of | `c8f15c8` |
| Command | As claim 1. |

## 3. The Rust and Lean checkers agree

Evidence, not a theorem.

| | |
|---|---|
| Says | `k0_check` and `k0_lean` give the same exit status and the same verdict for every declaration on (a) a corpus of 60 accepted, rejected and malformed certificates, (b) 7,189 one-token mutations of seven exported library theorems, and (c) whole exported certificates. Rust's serial and parallel drivers agree with each other on the same inputs. |
| Checked by | `crates/core-kernel/tests/conformance.rs`. The Rust half runs in every `scripts/test` lane. The Lean half runs when a built `k0_lean` is supplied. |
| As of | `c8f15c8`: all 7,189 mutants agreed; 128 still verify, each a semantically neutral change. |
| Command | `scripts/k0-conformance` for (a) and (b); `scripts/k0-crosscheck --max-level 3 <file.k0>` for (c). |

The two share a wire grammar that is written down in
`crates/core-kernel/src/wire.rs` and exact: a file either is a certificate or
is refused with exit status 2, and a certificate that declares nothing is
refused.

## 4. Heather theorems that K0 has checked

A root listed here was exported with `heather export k0 --root <name>` and
accepted by both checkers with `--max-level 3`. Counts are declarations in
the exported cone.

| Roots | Replayed by | Last recorded |
|---|---|---|
| `nat`, `list` and the other layer-free standard modules | `crates/core-kernel/tests/library_sweep.rs` (Rust only), in `scripts/test` | every suite run |
| `C0` compiler soundness (`c0_func`, `c0_high`) and the K0.5 component contracts | `crates/core-kernel/tests/c0_sweep.rs`, `k0_5_sweep.rs` (Rust only), in `scripts/test` | every suite run |
| The nine K0.5 roots of `scripts/k0-5-verify` | Rust and Lean, by that script | 2026-12-15, 9,466 declarations, before this page's corrections. Not re-run since: the export needs about 36 GiB. |
| `bytes_level` and `owned_optimized` end-to-end roots, six compiled programs | `scripts/k0-owned-optimized-verify`, `scripts/k0-owned-concrete-verify` | 2026-12-15, as recorded in [`trust-and-bootstrap-status.md`](trust-and-bootstrap-status.md). Not re-run in the audit. |

The Lean halves recorded on 2026-12-15 ran through `k0_lean --parallel`, the
worker pool that claim 1 does not cover. The replay scripts now make one call
of `checkEnvFast` by default and print which path ran (`lean path:
checkEnvFast`); `K0_LEAN_POOL=1` selects the pool. The two smaller certificates
re-run since (`nat`, 634 declarations; `list`, 942) pass on the proved path.
The large replays have not been timed on it.

Nothing in a lane runs the Lean half of these replays yet
([`issues/k0-replay-automation-and-pins.md`](../../issues/k0-replay-automation-and-pins.md)).
Programs that use `IWf`, `M`, universe polymorphism or the modal fragment
cannot be exported and rest on Ψ alone.

## 5. The K0.5 executable's bytes are the program its theorems describe

| | |
|---|---|
| Theorems | `x86_64_asm_linear::assemble_linear_is` and `k0_5_elf_image::k0_5_elf_file_linear_is` |
| Says | The runnable definition `k0_5_elf_file_linear()` equals `k0_5_elf_file()`: the 232-byte header followed by `assemble(no_fills(), k0_5_elf_prog(), Nil)`. |
| Hypotheses | None. |
| Checked by | Ψ, with `--deny-axioms`. Not yet exported to K0. |
| As of | `c8f15c8` |
| Command | `heather check --deny-axioms lib/c0/k0_5_elf_image.hthr` |

The file on disk is what `k0_5_elf_file_nats()` evaluates to. That evaluation
is done by the evaluator, which is not verified; the kernel ran out of fuel
when asked to confirm it in one step. The emitter therefore assembles the
program a second time with an independent assembler in Rust and writes nothing
unless every byte agrees. `crates/cli/tests/k0_5_elf.rs` pins the result:
198,628 bytes, SHA-256
`d6fe7c20ea7a89c6bdc9b3253913be38c11989bfc43cb75eb7dd374e4b19573b`
([`issues/k0-5-elf-bytes-unbound.md`](../../issues/k0-5-elf-bytes-unbound.md)).

## 6. K0.5: exit status 0 on text input means the certificate is well typed

| | |
|---|---|
| Theorems | `k0_5_start_sound::k0_5_start_strict_sound` and `k0_5_start_strict_sound_le3` |
| Says | If the program `k0_5_elf_prog()` is run from its entry point, its input begins `k0 1`, and it exits with status 0, then the input parses to nodes and declarations that decode to an environment satisfying `K0AlgCheckEnv` and `K0StrictEnvWF` (for `_le3`, with levels at most 3), and the only output is the 40-byte summary. |
| Hypotheses | (a) An abstract memory type with three records of laws, `FlatHeap`, `LinuxByteStoreLaws` and `BssInitial`, about how memory, the stack and Linux system calls behave. No model has been shown to satisfy them. (b) The run is a `LinuxRun` whose system calls were answered and whose input ended at end of file and fits the buffer. (c) `hdom`: every parse of the input has at most 20 million nodes, in-range declaration ids and bounded variable indices. (d) The machine's own rules for x86-64. |
| Checked by | Ψ. Exported to K0 and accepted by both checkers on 2026-12-15 (claim 4). |
| As of | `4fe61e2` for the statement described here. |
| Command | `heather check lib/c0/k0_5_start_sound.hthr` (about fifteen minutes cold); `scripts/k0-5-verify` for the K0 replay. |

**This is not yet a claim that K0.5 is a trust root.** Three things stand
between the theorem and that:

1. Hypothesis (c) quantifies over every parse of a relation loose enough that
   any certificate with a declaration also has a parse with no declarations
   at all, and a parse whose ids are out of range. The hypothesis is then
   false, and the theorem says nothing
   (`lib/_tests/c0/k0_5_parse_relation_tests.hthr` proves the refutation;
   [`issues/k0-5-start-theorem-vacuous-hdom.md`](../../issues/k0-5-start-theorem-vacuous-hdom.md)).
2. Hypothesis (a) has no witness
   ([`issues/k0-5-law-records-uninstantiated.md`](../../issues/k0-5-law-records-uninstantiated.md)).
3. The executable exits 0 in cases the theorem does not speak of: empty
   input, a certificate that declares nothing, and input in its binary format
   with a mode that checks nothing
   ([`issues/k0-5-input-validation.md`](../../issues/k0-5-input-validation.md)).
   Until that is closed, read its summary and not only its exit status:
   `scripts/k0-5-check <k0_5> <file.k0>` does, and refuses input that is not
   text or declares nothing.

What is established by test: on the conformance corpus the executable agrees
with `k0_check` and `k0_lean` on every accepted and every rejected
certificate, with the same count of each verdict, and refuses 39 of the 45
malformed files (`scripts/test -p heather-cli --test k0_5_elf`).

## Not claimed

- That Ψ is sound. Its evidence is tests, self-checks, and the agreement of K0
  on the exportable fragment.
- That `k0_check` is sound. Its evidence is claim 3.
- That an exported statement means what the Heather source says.
- That K0.5 can check its own certificate. It runs out of room at about
  8,900 of 9,466 declarations
  ([`issues/k0-5-whnf-conv-cache-and-fuel.md`](../../issues/k0-5-whnf-conv-cache-and-fuel.md)).
- Anything about a processor or a Linux kernel other than the model's rules.
