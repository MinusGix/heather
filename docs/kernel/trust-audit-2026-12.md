# Trust audit of K0, the Lean twin and K0.5 (2026-12-16)

An audit of what the independent-checker stack establishes, what it assumes,
and where the documents claimed more than the code and theorems support. It
covers `crates/core-kernel` (Rust `K0` and the Lean twin), the Ψ→K0 exporter,
the K0.5 ELF and its proofs under `lib/c0/`, and the claims documents. Each
finding names the issue that owns its fix; this file records the finding and
its evidence, and is not updated as the issues move.

The current state of the stack is in
[trust-and-bootstrap-status.md](trust-and-bootstrap-status.md).

## Method and limits

- Read: all of `crates/core-kernel/src`, `crates/cli/src/export_k0.rs`, the
  K0.5 start theorem and program, the Lean `Main.lean` and the statements of
  the headline theorems, and the claims documents.
- Ran: `scripts/test -p heather-core-kernel --test core_tests`; hand-written
  `.k0` files against `k0_check`; a Heather refutation of the start theorem's
  `hdom` hypothesis (finding 1).
- Not done: Lean was not built for the audit itself, so the statements about
  `sorry`, axioms and totality on the Lean side came from reading the source.
  None of the replay counts in the status document were reproduced.

## What held up

- **Rust `K0`.** No soundness defect found in `check.rs`, `conv.rs`,
  `reduce.rs`, `subst.rs`, `expr.rs` or `wire.rs`. The memo tables are keyed so
  that a hit cannot cross a context or an environment revision; the
  speculative parallel driver falls back to the serial one after the first
  declaration that is not admitted; a skipped declaration never enters the
  environment.
- **Lean soundness.** `checkEnv_sound` and `checkEnvFast_sound` take no
  hypotheses beyond their inputs and no source file contains `sorry`, `axiom`,
  `unsafe`, `implemented_by`, `extern` or `native_decide`.
- **Exporter.** A structural translation that refuses what K0 cannot express,
  and a declaration whose proof is missing is exported without a body, which
  strict mode rejects.
- **`compile-owned` certificates** state their own boundary and tie the emitted
  bytes to a literal in the theorem (`{p}_bytes`).

## Findings

### 1. `k0_5_start_strict_sound` could not be applied to a certificate with a declaration

Owner: [`k0-5-start-theorem-vacuous-hdom`](../../issues/k0-5-start-theorem-vacuous-hdom.md).

The theorem took a hypothesis `hdom` quantified over every
`K0TextParsesTo` parse of the input, and the parse relation let a `LineSkip`
step pass over any bytes at all. Any input with one line of the shape
`<bytes> <number> <number or -> <newline>` therefore had a parse with no nodes
and one declaration, for which `hdom` demanded `ty_id < 0`. The hypothesis was
refutable for every certificate that declares anything, so the theorem said
nothing about them.

The same looseness emptied the conclusion. It asserted that *some* parse of
the input decodes to a well-formed environment, and the parse that skips
everything after the header satisfies that for any input. The count written
to standard output was existentially quantified and tied to nothing.

Both `k0_check` and `k0_lean` had accepted this theorem. Two checkers agreeing
on a proof says nothing about whether its statement is the intended one.

Evidence: `lib/_tests/c0/k0_5_parse_relation_tests.hthr`, as first committed
beside this document, proves `False` from the hypothesis against the
library's definitions of that commit.

### 2. The K0.5 file on disk was not tied to the program the theorems describe

Owner: [`k0-5-elf-bytes-unbound`](../../issues/k0-5-elf-bytes-unbound.md).

`heather export-k0 --emit-k0-5` read a serialization of `k0_5_elf_prog()`
through the untrusted evaluator and assembled it with a second assembler
written in Rust (`assemble_prog_numbers`). The only check was that the
assembled length equals `prog_len`. A jump to a label the Rust assembler had
not seen was encoded as a jump to offset 0, and a displacement that did not
fit was truncated. No test ran the emission and no theorem or test compared
its bytes with `x86_64_asm::assemble(no_fills(), k0_5_elf_prog(), Nil)`.

### 3. The K0.5 hypotheses had no witness

Owner: [`k0-5-law-records-uninstantiated`](../../issues/k0-5-law-records-uninstantiated.md).

Every K0.5 machine-code theorem is parametric in a memory type `M` and takes
records of laws about it: `FlatHeap`, `LinuxByteStoreLaws`, `BssInitial`,
`Stack`. Nothing in `lib/` constructs the first three, so nothing shows the
hypotheses can hold together. `FlatHeap::read_byte_store_disjoint` compares
address ranges as intervals of naturals with no bound on the store address,
which is not obviously true of a memory whose eight-byte store wraps at
`2^64`.

The start theorems are also partial-correctness statements: they assume the
run ends with exit status 0, that standard input is shorter than the 128 MiB
buffer, and that it begins with `k0 1`.

### 4. K0.5 accepts inputs its theorem excludes

Owner: [`k0-5-input-validation`](../../issues/k0-5-input-validation.md).

- The text parser stores a declaration's type and body ids without comparing
  them with the node count (`lib/c0/k0_5_parse.hthr`, `parse_decl_line`). The
  dependency walk compares the id with the current arena length
  (`check_deps_hbody`), which after the first declaration includes nodes the
  checker allocated itself.
- A `Var` index is not bounded; the proofs assume every index is below `2^50`.
- Input that does not begin with `k0 1` is treated as a `.k0b` image whose
  header selects a mode; modes 1 and 2 exit 0 without checking a declaration.
- Input of 128 MiB or more is truncated at the buffer and then parsed.

None of these was shown to make the binary accept a false statement. They are
the cases the theorem's hypotheses leave to the user.

### 5. The Lean replays did not run the function the theorems are about

Owner: [`k0-lean-driver-and-decoders-unproved`](../../issues/k0-lean-driver-and-decoders-unproved.md).

Every `scripts/k0-*-verify` passed `--lean-parallel`, which ran
`runFastParallelIO`, an `IO` worker pool in `Main.lean` with no theorem.
`checkEnvFastParallel` and `checkEnvFastParallel_eq` had no caller. The link
from the pool to `checkEnvFast_of_all_verified` was a comment. Neither wire
decoder (`decodeWire`, `decodeWireFast`) has a theorem, and the fast path has
no theorem relating the reported statuses to the environment the soundness
theorem describes.

The consistency theorems require `maxLevel = some 3` and
`allowAxioms = false`. The command-line default set no level bound.

### 6. Nothing was pinned and nothing automated ran the replays

Owner: [`k0-replay-automation-and-pins`](../../issues/k0-replay-automation-and-pins.md).

There was no `lean-toolchain` file, `lake-manifest.json` was ignored by git,
and the axiom audit of the Lean theorems existed only as a sentence in a
document. No workflow, `scripts/test` lane or sentinel built Lean or ran a
`scripts/k0-*-verify` script. The Rust sweep tests cover a subset of the
headline roots. No count or digest quoted in the documents was asserted by
anything.

### 7. `k0_check` was lenient where a checker should not be

Owner: [`k0-check-cli-hardening`](../../issues/k0-check-cli-hardening.md).

- Strict mode was opt-in. With the default, `--fuel 0` skipped every
  declaration and exited 0.
- A certificate with no declarations passed `--strict`.
- Two declarations could share a name, tokens after the last field of a line
  were ignored, and `+0` parsed as a number.
- `--print-roots` prints a bounded, lossy rendering of a statement and cannot
  serve as the statement audit the documents assign to it.
- `lift` added to a variable index with unchecked `u32` arithmetic.

### 8. The cross-check compared less than "byte-for-byte parity" suggests

Owner: [`k0-differential-testing`](../../issues/k0-differential-testing.md).

`scripts/k0-crosscheck` diffed the lists of accepted declarations under
`--strict`, where exit status 0 already means every declaration was accepted,
so the diff added nothing to the two exit codes. Agreement on rejections was
never tested, there was no fuzzing or mutation testing, and the negative
tests were seven typing cases and one wire error.

### 9. The claims documents had drifted

Owner: [`trust-claims-drift`](../../issues/trust-claims-drift.md).

| Document said | Found |
|---|---|
| K0.5 has "unconditional" soundness and its remaining trusted base is "purely" the ISA and Linux | findings 1 to 4 |
| "the repository's pinned Lean toolchain" | no pin |
| Lean twin proved "with zero axioms" | `propext`, `Classical.choice`, `Quot.sound` |
| "unconditional … logical consistency" | levels at most 3, no axioms, flag required |
| K0.5 "self-checks its own certificate" | exit 21 at 8,912 of 9,466 |
| Rust K0 is 3.7k lines; Lean checker 1.6k, proofs 44.0k | 5.5k; the default Lean path is 5.3k with 73k of proofs |
| `MAX_WIRE_DEPTH = 4096` for Rust K0 | 2048 in Rust and Lean; 4096 only in K0.5 |
| Rust K0 has "zero accelerations" | four memo tables and a parallel driver |
| `how-heather-earns-trust.md` §2 and §4 | described a K0.5 two generations old |

### 10. Ψ: two places the documents understate what replay trusts

Logged on [`kernel-soundness-review`](../../issues/kernel-soundness-review.md).

- A replayed module image rechecks a theorem's statement and not its proof
  (`crates/elab/src/module_delta.rs`, `recheck_extension`), so under
  `--accept-stale-images` a proof was judged by whichever build wrote the
  image. The image documents say replay "rechecks every kernel binding".
- The kernel's self-checks of its skips are compiled only into debug builds
  and are off by default there.
- `SharedClosedPairs` shares conversion verdicts across gates and threads;
  `DESIGN.md` says nothing is shared across workers but immutable terms.

Ψ has no mechanized soundness proof, and K0 covers none of `IWf`, `M`,
universe polymorphism or the modal fragment. Programs that use those rest on
Ψ alone.

## What has changed since

The findings above are written as they were found. This table is kept current
as repairs land; [`trust-claims.md`](trust-claims.md) states what is claimed
now.

| Finding | State on 2026-12-17 | Where |
|---|---|---|
| 1. Start theorem vacuous | Open. The refutation is a regression test. | `lib/_tests/c0/k0_5_parse_relation_tests.hthr`, [issue](../../issues/k0-5-start-theorem-vacuous-hdom.md) |
| 2. ELF bytes unbound | Closed but for the evaluator: the file is emitted from a definition proved equal to `assemble(…)`, cross-checked byte for byte by a second assembler, and pinned by hash. | `98b24b6`, `c8f15c8`, [issue](../../issues/k0-5-elf-bytes-unbound.md) |
| 3. Hypotheses without a witness | Open. | [issue](../../issues/k0-5-law-records-uninstantiated.md) |
| 4. K0.5 input validation | Open, now measured: the executable is run on the conformance corpus and the six malformed files it accepts are listed. | `c8f15c8`, [issue](../../issues/k0-5-input-validation.md) |
| 5. Lean replays and the proved function | Partly closed: the decoders are exact and shared, `--parallel` falls back to the serial function on a self-reference, and `Main`'s header says what is proved. The pool and the decoders remain unproved. | `65ff860`, [issue](../../issues/k0-lean-driver-and-decoders-unproved.md) |
| 6. No pins, no automation | Partly closed: `lean-toolchain`, a committed manifest, an axiom guard in the build, `scripts/k0-conformance`. The full replays still run by hand. | `65ff860`, `2a77263`, [issue](../../issues/k0-replay-automation-and-pins.md) |
| 7. `k0_check` lenient | Closed: strict by default, exit statuses 0/1/2, exact grammar, empty and duplicate-name certificates refused, overflow checks on. | `353457e`, [issue](../../issues/k0-check-cli-hardening.md) |
| 8. Cross-check compared little | Closed for the corpus and mutants: verdict-by-verdict comparison of 60 files and 7,189 mutants. | `2a77263`, [issue](../../issues/k0-differential-testing.md) |
| 9. Claims drift | Corrected in the documents named there; one claims page now. | [issue](../../issues/trust-claims-drift.md) |
| 10. Ψ replay wording | Wording corrected in `module_image.rs`, the image design note and `DESIGN.md`. The behaviour is unchanged. | [issue](../../issues/kernel-soundness-review.md) |

## How to state a claim

A claim in these documents names five things: the theorem, its hypotheses in
words, what checked it, the commit, and the command that reproduces it. "K0
verified X" means: the statement the exporter produced for X was accepted by
`k0_check --max-level 3` (strict), and that statement is the one printed by
the named command. A claim that cannot name its command is a note, not a
claim.
