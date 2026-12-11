# Sequent's HOL4 ISA models: what Heather can use of them

Status: **survey, probe, recommendation and a generator spike**,
2026-12-10, with Minus's answers of the same day in §9, which select the
generated-model route of §4.3, and the spike that tried it in §10: both
models translate to Heather by script, and the generated x86-64 model
agrees with 5,139 of Sequent's 5,143 hardware observations (the other four
were not evaluated). Owners: `issues/hol-generated-isa-models.md`,
`issues/x86-hol-observation-replay.md` and
`issues/x86-flags-vendor-defined.md`. The prototype is `scripts/hol-import/`;
the generated models are checked in under `vendor/sequent-isa/` (§10.6).

Minus's question (2026-12-10): Sequent published HOL4 formalizations of
x86-64 and A64. Could Heather integrate them, so that its machine modelling
grows a great deal at once and rests on someone else's verification? And
what does their licence mean for Heather?

Sources: [SequentAI/x86-hol](https://github.com/SequentAI/x86-hol) at
`4f90811` and [SequentAI/arm64-hol](https://github.com/SequentAI/arm64-hol)
at `cf4f74c`, read on 2026-12-10 (READMEs, the model theories, the test
corpora, the licences); Heather at `be9d42f`. For §0–§8 the HOL
theories were **read, not built**, so every claim there about what HOL4
proves is the repositories' own, checked against their sources but not
replayed. §5 is a probe that was run. For §10 a HOL4 toolchain was built
and HOL checked the ISA theories of both repositories (not their test
theories, and not `asl-equiv`). The licence section is an engineering
reading, not legal advice.

---

## 0. The answer in brief

- **The models are good and broad, and very new.** x86-hol is an executable
  HOL4 model of 64-bit user-mode x86-64: the integer set through BMI2/ADX,
  SSE through SSE4.2, AES, PCLMULQDQ, AVX, AVX2, FMA3 and F16C, with
  faults, per-byte permissions and IEEE arithmetic proved against HOL's
  `binary_ieee`. It is roughly an order of magnitude wider than Heather's
  model. Both repositories are two weeks old, written entirely by a bot
  account, and change many times a day.
- **Their verification does not transfer by importing anything.** A HOL4
  theorem is not a Heather theorem, and Heather has no HOL import (HOL is
  classical and extensional; Heather is neither, and even Lean import is on
  the horizon tier). What can cross is (a) their *test evidence*, which is
  data, and (b) their *definitions*, which are first-order executable
  programs over words and translate without logical obstacles.
- **Do the cheap thing first: replay their hardware observations against
  Heather's own model.** x86-hol commits 5,143 scalar and SSE-integer
  observations from real x86-64 hardware in a trivial format. The probe in
  §5 ran Heather's decoder over all of them and its executor over the 412
  it could reach and evaluate: every one agreed, on all sixteen registers
  and every flag Heather defines. That turns Heather's "ran once on the
  machine these tests were written on" evidence into a pinned, regenerable
  third-party corpus, with no model import and almost no licence surface.
- **A translated model is plausible, as a second model beside Heather's
  own.** As first written this bullet said "later": it conflicted with the
  policy that Heather's rules are original statements
  (`docs/native/x86-64-reference-materials.md` §2) and looked costly. §9
  lifted the policy for a generated model and §10 tried it: a script now
  produces the whole x86-64 model (decoder, executor, SSE/AVX, the IEEE
  kernels) and the A64 one as Heather modules that the kernel accepts in
  seconds. What it does not produce is any connection to Heather's own
  `Execute`, or a proof that the translation is faithful.
- **For ARM the calculation is different.** Heather has no A64 model at
  all, and arm64-hol carries a proof relating it to Arm's own
  ASL-derived specification. If an A64 backend is ever started, beginning
  from a translation of arm64-hol is the defensible choice.
- **The licence is not an obstacle.** Both are BSD 3-Clause, which mixes
  with Heather's `MIT OR Apache-2.0` as long as copied or translated files
  keep Sequent's notice. §6 lists what that means concretely, including
  one consequence of `heather` embedding library modules in its binary.

---

## 1. What x86-hol is

One theory, `x86Isa` (about six thousand lines, 55 datatypes, 341
definitions), defines decoding and execution; `x86IsaCv` makes it
executable under HOL4's `cv_eval`.

**State.** `x86_machine`: sixteen GPRs, XMM registers with separate upper
YMM halves, FS and GS bases, RIP, six status flags as booleans, DF, MXCSR,
byte-addressed memory and a read/write/execute permission per byte. The
record is polymorphic in its register file, memory and permission stores,
and every access goes through an `x86_storage` record of `get`/`put`
functions. `step` instantiates it with HOL functions, `step_cv` with sparse
trees, and `step_cv_refines` relates the two.

**Decode.** `decode : word8 list → x86_instr decoded`, where `decoded` is
`Decoded i len | Truncated | Rejected`. It is a total executable function
over at most the fifteen fetchable bytes. The instruction type has about
140 constructors, most parameterised by an operation enumeration and an
operand size (`Binop binop size rm rm`), so one constructor covers a family.

**Execute.** `step_with ops cpu u s : x86_result`, with
`x86_result = Next s | Fault k` and
`k ∈ {Unsupported, Fetch, Load, Store, Divide, Alignment}`. Two parameters
carry everything the architecture leaves open:

- `u : eflags` supplies the values of flags the instruction leaves
  undefined. A run takes `u : num → eflags`, one per step, so a property
  proved for all `u` covers every choice.
- `cpu : x86_cpu` supplies CPU-specific results the manuals leave undefined
  (BSF/BSR of zero, 16-bit SHLD/SHRD over-count, 16-bit BSWAP, RCP and
  RSQRT). `default_cpu` answers `NONE` to each, which is `Fault Unsupported`,
  and `step_default_cpu` proves a successful default step holds for every
  CPU.

The model never uses HOL's choice operator, `ARB` or an axiom (a text
search of `isa/` finds none): unspecified behaviour is always one of the
two parameters above or a fault.

**Scope.** 64-bit mode, user level, one thread. `LOCK` means what the
unlocked instruction means. A `REP` string instruction does one iteration a
step. There is no x87, MMX, SYSCALL, privileged state, paging or
interrupt delivery. Floating-point operations that would raise an unmasked
SSE exception fault as `Unsupported`.

**Evidence the repository carries.**

| Evidence | What it is |
|---|---|
| Execution corpus | 5,143 scalar and SSE-integer observations, plus 516 SSE floating-point, 160 AVX, 153 AVX floating-point, 260 FMA, 28 F16C and 20 gather. Each is bytes, an input state, and the state real hardware reached or the fault it raised. HOL replays each through `step_cv`; CI regenerates them on native x86-64 and compares. |
| Decode corpus | Fifteen-byte windows with the instruction and length `llvm-objdump` reads. |
| Encoding-space sweep | `tools/x86_coverage.py` walks the 64-bit encoding space with Intel XED, samples each instruction form, and fails CI if the model lacks a form of the tiers it claims or accepts a word XED rejects. |
| Floating point | The executable binary16/32/64 kernels are proved against HOL's `binary_ieee` in all four rounding modes. |
| Undefined flags | `x86UndefinedFlags` proves which flags `u` can reach per operation, audited in its header against s2n-bignum's x86 semantics and the Intel SDM. |

**Provenance.** First commit 2026-11-26; 181 commits by 2026-12-10, all by
`sequent-dev-bot` on branches named `bot/<model>/…`; version `0.1.0`. It
builds with `holbuild` and Poly/ML against a pinned HOL4 commit.

## 2. What arm64-hol is

The same design for the little-endian A64 instruction set at EL0:
`arm64_machine` (general registers, SP, PC, NZCV, 128-bit vector
registers, byte memory, permissions) over the same storage interface,
`step`/`step_cv` with `step_cv_refines`, a decoder with an encoder and
`encode_of_decode`, and 13,168 hardware observations. It covers the base integer and branch
instructions except pointer authentication, non-atomic loads and stores,
integer AdvSIMD, and the AES/SHA/SM3/SM4/CRC instructions. It has no
floating-point arithmetic.

What x86-hol cannot have and this does: **`asl-equiv/`**, a proof against
the vendor's own specification. Arm publishes its architecture as ASL;
`rems-project/sail-arm` translates that to Sail; Sail exports HOL4. The
package holds that export (Armv9.4-A, A64 only, flat memory, about 56 MB of
generated theories and a seven-hour build that CI does not run) and about
230 proof scripts relating it to `arm64Isa`: forward simulation for every
instruction constructor (`asl_sim_all_full`), and reverse completeness
(every word the specification executes at EL0 is either decoded by the
model with a related result, or lies in an explicit "pending" mask the
model rejects). No comparable machine-readable vendor specification exists
for x86-64, so x86-hol's authority is testing and cross-checks, as
Heather's is.

## 3. Beside Heather's model

| | Heather (`lib/std/arch/x86_64/`) | x86-hol |
|---|---|---|
| Purpose | The compiler's emitted subset and the GCC `-O2` forms `lift-obj` meets | A general user-mode ISA model |
| Instruction coverage | 47 register-instruction constructors plus memory, stack, control and syscall step forms; scalar integer only | About 140 constructor families: integer through BMI2/ADX, strings, SSE–SSE4.2, AES, PCLMULQDQ, AVX, AVX2, FMA3, F16C |
| Semantics | A relation, `Execute`, with executable components (`execute_register`) | A total function, `step_with` |
| Undefined flags | A `defined` mask in the flag state; an instruction that reads an undefined flag has no `Execute` | An oracle argument `u`; a later instruction may read whatever `u` chose |
| Faults | `Exception { DivideError }`; fetch and memory failure are separate adapter outcomes | `Fault` with six kinds, in the step result |
| Decoder | Declarative `DecodedAt`, plus a proof-carrying executable decoder with completeness (`decode_instruction_complete`) | Executable function; validated by corpus and XED sweep, with no declarative specification beside it |
| Memory | Opaque parameter `M` with access records (`FetchAccess`, `ByteReadAccess`) and a separate contract layer | Storage interface record, bytes and per-byte permissions |
| Encoder | Canonical bytes per constructor, with decode round-trip | None for x86 (arm64-hol has one) |
| Hardware evidence | Recorded in test comments; "neither run is repeated by the suite" (`lib/_tests/std/arch/x86_64/x86_64_narrow_forms_tests.hthr`) | Committed corpus, regenerated and compared in CI |
| Program logic above it | Call contracts, memory contracts, block and loop runs, the Linux layer | None |

The two are complementary more than competing. Heather's investment is
above the ISA (contracts, compilation proofs, the proof-carrying decoder)
and deep on a narrow slice; Sequent's is at the ISA, wide, and validated
mechanically. The designs are also closer than they look:

- Sequent's storage interface and Heather's access records are the same
  move, so a translated `step_with` would take Heather's memory as its
  store without a function-extensionality question.
- Sequent's `∀u` and Heather's `defined` mask say the same thing in two
  styles. "The result is independent of `u.AF`" is "AF is not in the
  defined mask". Heather's is stricter in one respect: it refuses a read of
  an undefined flag, where Sequent's model lets the oracle's value flow.
- Both separate "architecturally undefined" from "the model does not cover
  this" (`Fault Unsupported` there, `CoverageStatus` here).

## 4. Four ways to use them

In rising order of cost and of what is imported.

### 4.1 A reference oracle (nothing imported)

Add both to the reference ladder of `x86-64-reference-materials.md` §2,
beside ACL2 X86ISA and K. They are the best-validated executable
cross-check available for the forms they cover, and the header of
`x86UndefinedFlags` is a ready-made table of undefined flags per mnemonic
with its sources. Done in this change.

### 4.2 Replay their observations against Heather's model (data imported)

Each observation is a fact about hardware, independent of HOL: these bytes,
from this state, reached that state. A generator turns each one Heather's
decoder accepts into a closed Heather theorem proved by evaluation. §5
shows it works today. What it buys:

- the evidence behind `how-heather-earns-trust.md` §3 becomes a pinned
  corpus anyone can regenerate, in place of prose about a run nobody can
  repeat;
- every new instruction form Heather adds meets observations that already
  exist, including the fault cases (`Divide`, `Load`, `Store`);
- a disagreement is a bug in one of two independent models or a real
  vendor difference, and each is worth knowing.

It checks Heather's model on finitely many states, which is what Sequent's
own corpus does for Sequent's model. It is the part of "their verification"
that is actually portable.

### 4.3 Translate the model and prove Heather's refines it (definitions imported)

Translate `x86Isa` to Heather mechanically (the integer part first) and
prove, for each form Heather supports, that a Heather `Execute` step is a
`step_with` step for some `u`, on related states. Heather's slice then
provably sits inside a much wider model that has its own evidence, and
`lift-obj` gains a meaning for instructions Heather's rules do not have yet.

What is honest to claim: Heather's model agrees with *a translation of*
Sequent's. The translator is unverified, and the HOL-side theorems
(`step_cv_refines`, the IEEE proofs) do not come along. The translation can
be validated the same way as §4.2, by replaying Sequent's whole corpus on
it inside Heather, including the forms Heather's own model lacks.

What it costs:

- **Size against the kernel.** Heather's decoder already met a per-arm
  cost in dispatch (`issues/x86-opcode-dispatch-scaling.md`), and
  `execute_with` is one match of about 140 arms over nested enumerations.
  It would have to be split by family, and it is a workload of a new size
  for the elaborator.
- **Library the model assumes.** Words at 4, 8, 16, 32, 64, 128 and 256
  bits with slices and concatenation (Heather's `BitVec` is width-generic,
  with concatenation and resizing; 128- and 256-bit lanes are untried),
  association lists, signed integers, and for the floating-point half a
  replacement for `binary_ieee`, which would be Heather's own float
  library (`docs/library/floating-point-design.md`) and a substantial
  proof of its own.
- **A moving upstream.** At the current rate of change a translation is
  stale within days. It needs a pinned commit and a re-translation story,
  which argues for a tool over a hand port.
- **Policy.** `x86-64-reference-materials.md` §2 and
  `issues/x86-64-machine-model.md` say Heather's rules are "original
  statements of architectural facts, not copied or translated third-party
  semantics". A translated second model beside the canonical one keeps the
  letter of that for the canonical model; replacing the canonical model
  does not.

### 4.4 Import their proofs (not viable)

HOL4's logic is classical higher-order logic with choice and
extensionality. Heather is predicative and constructive, with no
function-extensionality or UIP axiom, and the roadmap puts even Lean import
at the horizon tier because of impredicative `Prop`. Importing HOL theorems
would need a deep embedding of HOL and a proof-export pipeline from HOL4,
and the corpus replays are proofs by computation of a size no such pipeline
handles. The direction the roadmap prefers, exporting Heather's proofs to
be checked elsewhere, is unrelated to this.

## 5. The probe: replaying x86-hol's main execution corpus

Run on 2026-12-10 against the two commits above, with scripts kept outside
the repository. The steps:

1. A parser reads the 5,143 definitions of `tests/x86ExecCases[0-5]Script.sml`
   as data: bytes, sixteen registers, flags, and the reached state with its
   mask of compared flags, or the fault.
2. Phase one evaluates, for every case, `decode_instruction(bytes)` and
   `decode_step_form(bytes)` with `heather eval`.
3. Phase two evaluates `execute_register` on the input registers and flags
   of each case phase one decoded as a register instruction and whose
   observation reached a state, and prints the registers, flags and
   `defined` mask.
4. A script compares that with the observation: all sixteen registers, and
   each flag that is both in the observation's mask and in Heather's
   `defined` mask.

Results:

| | Cases |
|---|---|
| Observations | 5,143 (4,847 reached a state, 296 faulted) |
| Decoded by `decode_instruction` | 422, each with the observed length |
| Decoded by `decode_step_form` only (memory, stack, control) | 198 |
| Outside Heather's model | 4,523 |
| Executed and compared | 412: the 418 that reached a state, less six `DIV` cases (below) |
| Agreeing on all sixteen registers and every compared flag | 412 |
| Disagreeing | 0 |

What the numbers say:

- **No disagreement.** Heather's model gives what the hardware gave on
  every case it can reach, and so agrees with Sequent's model there, which
  CI holds to the same observations. Unlike the runs recorded in Heather's
  test comments, this one can be repeated by anyone.
- **Heather covers about an eighth of this corpus** (620 of 5,143),
  and the corpus is itself weighted toward SSE. The gap is the size of what
  §4.3 would bring.
- **Heather is deliberately weaker on about a sixth of the flag bits.** Of
  2,187 flag bits the observations define, Heather's `defined` mask covers
  1,809, and all of those agree. The other 378 are flags Heather leaves
  undefined although the processor defines them: 150 after `SHL`/`SHR`/`SAR`
  by a count, 88 after `ROL`, 66 after `POPCNT`, 44 after `TZCNT`/`LZCNT`,
  28 after `MUL`/`IMUL` and 2 after `ROR`. This is sound, since an
  undefined flag admits every value, and it was a choice ("compiled code
  reads none after a multiply"). The corpus measures what the choice gives
  up for lifted foreign code, which does branch on CF after a shift or ZF
  after a count.
- **Heather never defines a flag the observations treat as undefined.**
- **The memory and control forms were not executed.** They need a concrete
  memory behind `ByteReadAccess`, which the probe did not build; the
  replay issue owns it.
- **`DIV r64` decodes and its fault rule agrees, but its quotient does not
  evaluate.** `div_faults` gives the observed answer on all ten `DIV`
  cases (six that ran, four `#DE`). The six that ran could not be
  compared: `div_quotient` is `Nat::ldiv` on a 128-bit dividend, and the
  evaluator does not finish a division of that width inside the `dev`
  CPU rail (a 74-bit by 40-bit `Nat::ldiv` alone exceeds it; small ones are
  instant). This is `issues/nat-wide-evaluation.md` met by a second
  customer, and it means the model's `DIV` cannot currently be tested by
  evaluation at all.

The probe is an evaluation by the untrusted evaluator, so it proves
nothing. The real artifact would be generated theorems closed by `refl`,
as the existing `_on_the_cpu` theorems are.

## 6. Licence

Not legal advice. What the files say, and what follows for a project
licensed `MIT OR Apache-2.0`:

**What applies to what.**

| Material | Licence | Holder |
|---|---|---|
| x86-hol, all of it | BSD 3-Clause | Sequent Inc. |
| arm64-hol outside the paths below | BSD 3-Clause | Sequent |
| `arm64-hol/asl-equiv/model/`, and generator inputs taken from sail-arm | BSD 3-Clause **Clear** | Arm Limited and the Sail authors |
| `arm64-hol/asl-equiv/lib/lem/` | Lem's licence (BSD-style for these files; the LGPL part of Lem covers OCaml files that are not present) | the Lem authors |
| `arm64-hol/asl-equiv/lib/sail/` | BSD 2-Clause | the Sail authors |

**What BSD 3-Clause asks.** Keep the copyright notice, the three conditions
and the disclaimer in source redistributions; reproduce them in the
documentation or other materials of a binary redistribution; do not use
Sequent's name to endorse or promote. It permits modification, translation
and commercial use, and it is compatible with both MIT and Apache-2.0 in
the usual sense: BSD-licensed files can live in such a project. They do
not *become* MIT or Apache-2.0. A file copied or translated from Sequent
stays under BSD 3-Clause, and the repository's licence statement has to
say so for those files.

**By route.**

- **§4.1, reading and cross-checking:** nothing. Facts about the
  architecture are not copyrightable, and Heather restating them in its own
  words is what the reference policy already describes.
- **§4.2, the corpus:** an observation is hardware output and close to
  pure fact, but the selection and the files are Sequent's, so treat a
  checked-in derived file as BSD 3-Clause material: a header naming the
  source commit, Sequent's copyright line and the licence, and the licence
  text in the tree. The alternative that carries no obligation at all is
  to fetch the pinned commit into the gitignored `.references/` and
  generate at test time, at the price of a network dependency in the
  suite. The first is the better trade.
- **§4.3, a translated model:** a translation is a derivative work, so the
  translated modules carry Sequent's notice and stay BSD 3-Clause. Three
  consequences: (1) the repository needs a third-party notices file, and
  today it has no top-level licence file at all, only `Cargo.toml`'s
  `license` field; (2) `heather` embeds `// lib-closure:` modules in its
  binary, so if translated modules ever enter a closure, every distributed
  `heather` binary must reproduce the notice in its documentation, which is
  the binary clause biting somewhere unexpected; (3) BSD 3-Clause has no
  patent grant, so those files would sit outside the patent grant a user
  gets by choosing Apache-2.0 for the rest. The third is a small practical
  risk for an ISA semantics and still belongs in the notices.
- **Arm's generated model** is BSD 3-Clause *Clear*, which states that no
  patent licence is granted. Nothing recommended here copies it; a
  translation of `arm64-hol/isa/` does not need it.

**Two soft points.**

- Both repositories are bot-authored. Whether purely machine-generated
  text is copyrightable is unsettled, and in some jurisdictions the answer
  is no. That can only reduce what Sequent could assert, so complying with
  the licence as written is the safe course either way.
- x86-hol is "after the Intel SDM" and audits against s2n-bignum
  (Apache-2.0) in prose. Neither adds an obligation beyond Sequent's: the
  SDM contributes facts, and the s2n-bignum audit copies no code.

**The existing policy already asks for this review.** Reference-materials
§2: "If a future implementation copies or closely adapts third-party
expression, that component must retain the applicable notice and receive a
specific licence review." This section is that review for these two
sources.

## 7. Risks

- **Churn and youth.** Two weeks, a bot author, about a dozen commits a
  day, version 0.1.0. Pin a commit for anything that depends on them, and
  expect the instruction type to change shape.
- **Evidence read, not replayed.** This survey did not build the HOL
  theories. Before leaning on a HOL-side claim (the ASL simulation above
  all), build it once.
- **One vendor's hardware per observation.** The corpus records what the
  CI runner's CPU did. Where Intel and AMD differ, an observation is one
  vendor's answer; x86-hol handles the known cases with the `x86_cpu`
  parameter and masked flags, and Heather's rule stays the common
  guarantee (reference-materials §2, item 6).
- **A wider model is a wider thing to trust.** The x86-64 ISA against real
  silicon is already named as irreducible TCB (`how-heather-earns-trust.md`
  §4). A translated model would move that boundary to "Sequent's model as
  translated", which is better evidenced per instruction and much larger.
- **Their goals may not stay aligned.** Sequent may relicense later
  versions, stop publishing, or restructure. A pinned BSD-licensed commit
  stays usable regardless.

## 8. Recommendation, and what is Minus's to decide

Do now:

1. Record both models in the reference ladder (this change).
2. Build the observation replay of §4.2 as a generator and a test module
   (`issues/x86-hol-observation-replay.md`).

Decide:

1. **Whether the "original statements only" policy bends** for a
   translated second model (§4.3). Without that, §4.3 is closed and the
   model keeps growing rule by rule, now with a corpus waiting for each
   rule.
2. **Whether Heather wants SSE/AVX in its ISA model at all in the next
   year.** That is the only thing that makes §4.3 pay for itself. For the
   scalar integer slice the compiler emits, writing rules against the
   corpus is cheaper than translating.
3. **Whether flags Heather leaves undefined should be tightened** where
   the corpus shows the processor defines them, for `lift-obj`'s sake.
4. **Whether ARM is in view.** If so, arm64-hol changes the plan for it,
   and the first step would be building `asl-equiv` once to see the
   simulation theorem check.

## 9. Minus's answers (2026-12-10)

Given after reading §0–§8. The readings in brackets are the thread's, not
Minus's words.

1. **What it is for.** A large increase in the number of operations
   Heather supports, with far less risk of getting them wrong. Sequent's
   repositories are wanted as a trusted source of data more than as HOL;
   integrating HOL itself would be "cute" and is not the goal.
2. **Generating is welcome.** A "generate from script" method works well,
   and pinning is not required. [Reading: nothing of Sequent's has to be
   vendored. A script may read the upstream repositories and write Heather
   modules and tests, recording the commit it read.] This lifts the
   "original statements only" policy for a generated model; §4.3 is now the
   plan and not a later option.
3. **SSE and AVX are wanted**, definitely.
4. **ARM is in view**, not immediately but soon enough to include.
5. **Match hardware better**, up to what the hardware guarantees.
   `issues/x86-flags-vendor-defined.md` owns the flags §5 measured.
6. **Licence.** Heather is intended to be MIT/Apache-2.0. [Reading: this
   confirms the intent behind `Cargo.toml`; the top-level licence files are
   still to be added, with a copyright line that is Minus's to choose. A
   generated module derived from Sequent's sources stays BSD 3-Clause
   whether it is checked in or produced on demand; producing it on demand
   keeps it out of the repository's own licence statement, checking it in
   needs the notices file of §6.]

What changes in the recommendation: §8's "decide" list is answered, and the
order of work becomes the observation replay (§4.2, unchanged, and also the
validation of everything generated), then a generator from the HOL sources
for x86-64 and A64 (§4.3), with the flag rules tightened beside it.

## 10. The generator spike (2026-12-10)

§9 asked for a "generate from script" route. This section records a spike
that built one end to end. The prototype is `scripts/hol-import/` (its
README says how to run it). At the time of the spike nothing of Sequent's
and nothing generated was in the repository; §10.6 records what was checked
in afterwards. `issues/hol-generated-isa-models.md` owns what follows.

### 10.1 The pipeline

1. **Build HOL4 and the ISA theories.** Poly/ML 5.9.2 from source, holbuild
   v0.15.58, HOL core at the revision both projects pin, then
   `x86IsaTheory` and `arm64IsaTheory`: about a quarter of an hour on four
   cores, once. So the definitions the generator reads are ones HOL
   accepted, with the proofs in those theories checked on this box.
2. **Export typed terms from HOL**, not from source text. A fifty-line SML
   script (`export.sml`) prints every datatype, definition and `*_def`
   theorem of the chosen theories as S-expressions in which each constant
   and variable carries its type. There is no parser for HOL syntax and no
   type inference on the Heather side.
3. **Translate** (`hol2hthr.py`). Datatypes become `inductive` and `record`
   declarations, words become `BitVec(n)`, pattern clauses become nested
   `match`, `case`/`let`/`if` and record updates map directly, and equality
   becomes a derived Boolean test. A width-polymorphic definition
   (`'a word`) gets a `Nat` width parameter. A construct the translator
   does not know is refused and reported with everything depending on it.
4. **Check** the result with `heather check`, then **replay** Sequent's
   hardware observations on it.

### 10.2 How much translated

| | x86-64 | A64 |
|---|---|---|
| Project theories read | 13 (`x86Isa`, AES, the IEEE kernels) | 3 (`arm64Isa`, SIMD, crypto) |
| Definitions wanted | 446 | 203 |
| Translated | 445 | 203 |
| Library definitions pulled in on demand | 25 | 16 |
| Datatypes | 61 | 14 |
| Left out | 1 (`x86_next`) | 0 |
| Places where HOL leaves a value unspecified | 0 | 0 |
| Generated module | 462 KB | 210 KB |
| `heather check`, no cache | 17 s | 9 s |

`x86_next` is a relation that compares machine states containing
functions; it is a specification, not part of the executable model. The
finite-state layer (`x86IsaCv`) and Sequent's own test harness
(`x86TestHarness`, `x86CaseTypes`, and a case theory of 1,024 cases)
translate as well: 620 functions in all.

The A64 run is the measure of reuse. The pipeline was written against
x86-hol; on arm64-hol the first run translated 180 of 203 definitions, and
six more library constants (list membership, `add_with_carry`, bit
reversal, bit count, integer division, signed word division) brought it to
all of them.

What is **hand-written**, and so trusted beside the script:

- The meaning of about 120 HOL library constants as Heather expressions
  (the `LIB` table and a dozen special forms), and twenty helper functions
  (`hol_prelude.hthr`) for the ones that are not one call (`><`, `@@`,
  `add_with_carry`, `ALOOKUP`, …), with small kernel-checked examples.
  Where HOL leaves a library function partial, the entry picks a value and
  says so: `THE NONE`, `EL` past the end, `LOG2 0`, `Num` of a negative
  integer, integer division by a non-positive divisor.
- Three definitions replaced by hand because HOL states them through real
  numbers: `float_compare`, `float_is_nan` and `float_is_zero`, now on the
  sign, exponent and fraction fields.
- Two termination hints: a `decreases` measure for `minpos_aux`, the one
  x86 definition with a HOL termination proof, and a fuel counter for the
  AES field multiplication, which recurses on a shifted word.

### 10.3 Replay against hardware

The x86-64 model was run on the main execution corpus of §5 through a
small Heather harness over a functional machine state (registers, memory
and permissions as functions; it mirrors `tests/x86TestHarnessScript.sml`):
decode the bytes at the entry point, step until the observed stop address
or a fault, and compare the fault, `rip`, the flags under the observation's
mask, sixteen registers, sixteen XMM registers and the data and stack
windows.

| | Cases |
|---|---|
| Observations in the corpus | 5,143 |
| Evaluated | 5,139 |
| Agree on everything compared | 5,139 |
| Disagree | 0 |
| Not evaluated | 4 |

The 5,139 include the fault cases (295 of the 296), the 2,971 cases that
touch XMM state, and the 85 that run several instructions. The four not
evaluated are 64-bit `idiv` cases with a negative 128-bit dividend: they
exhaust the untrusted evaluator's step budget, the same wide-division cost
as `issues/nat-wide-evaluation.md`. For comparison, §5 could evaluate 412
cases on Heather's own model.

This was **untrusted evaluation**. Two cases were also stated as theorems
(`observe(…) = […] { refl }`): the kernel accepts each in about a second
and refuses a copy with one flag bit changed (`NotConvertible`). So the
corpus can become kernel-checked theorems over the generated model. The
same statement through Sequent's translated harness does not check: it
builds three 4 KiB pages in a `NatMap` per case and the kernel runs out of
fuel.

The floating-point, AVX, FMA, F16C and gather corpora (1,137 cases) were
replayed the next day, once the harness carried MXCSR, the upper YMM halves
and the FS and GS bases, each kind under the agreement x86-hol defines for
it:

| Corpus | Cases | Ran | Agree | Disagree |
|---|---|---|---|---|
| AVX integer and gathers (`avx`) | 180 | 180 | 180 | 0 |
| SSE floating point (`fp`) | 516 | 387 | 387 | 0 |
| AVX, FMA, F16C floating point (`avx_fp`) | 441 | 196 | 196 | 0 |

The cases that did not run gave no answer: the evaluation ran out of memory
or budget. They are the instructions that round a binary64 result (the
model bisects over 1074-bit units) and some that round several binary32
lanes in one instruction (`issues/nat-wide-evaluation.md`). Every
comparison, minimum and maximum, NaN rule and MXCSR path ran, as did about seven in ten of
the cases whose instruction rounds at binary32 or binary16. Those
needed one change to the translation: division and remainder by a power of
two are written as shifts, proved equal to `Nat::div` and `Nat::mod` in the
prelude, because neither evaluator runs `Nat::div` on numbers that wide.

Not replayed: x86-hol's decode and encoding corpora, and all of arm64-hol's
13,168 observations.

### 10.4 What this does and does not establish

- **Established.** Sequent's definitions can be carried into Heather
  mechanically and completely, for both architectures, by a script of
  about a thousand lines. The kernel type-checks every generated
  definition. The generated x86-64 model computes what an AMD EPYC did on
  5,139 recorded runs, which tests the translator, the library table and
  the model together.
- **Not established.** That the Heather functions mean what the HOL
  functions mean: the replay is evidence for that, not a proof, and it is
  thinnest exactly where the corpus is (binary64 arithmetic is not
  replayed; the three hand-written float predicates are exercised by the
  comparison and NaN cases that are). Sequent's
  theorems about the model (the IEEE kernels against `binary_ieee`,
  `step_cv_refines`, A64's `encode_of_decode` and the ASL simulation) stay
  theorems about the HOL definitions and do not come along.
- **Unrelated so far.** Nothing connects the generated model to
  `lib/std/arch/x86_64/`. The two differ in shape as §3 lists: the
  generated one is a function with an oracle for undefined flags, Heather's
  is a relation with a defined-flags mask.

### 10.5 What the spike ran into

- The evaluator's step budget is per `heather eval` run, so the replay
  evaluates two cases per file, and `heather eval` cannot print a numeral
  past 64 bits (XMM values are reported as halves).
- An `if` or `match` in argument position needs its type written; the
  translator ascribes all of them.
- Heather's measure search did not find `8 - i` for `minpos_aux`; the
  `decreases` hint did.
- The output is one module, one line per function (the executor is a
  46 KB line), every name prefixed `Sq`, and draws 541 lint warnings.

---

### 10.6 Checked in, and what the model is for (2026-12-10)

Minus's answers to the two decisions the spike left:

- **The generated modules are checked in**, so that nobody builds HOL4 or
  runs the translator in ordinary work, and the repository can point at
  where each definition came from. They live in `vendor/sequent-isa/`
  with the typed dumps they were generated from (22 MB and 7.5 MB of
  S-expressions, 169 KB and 68 KB under `xz`), under BSD 3-Clause with the
  notices of §6; `THIRD-PARTY-NOTICES.md` at the root is the notices file
  §6 asked for. The dump is the only artifact that needs HOL4, so the
  driver is split by need: `dump` (HOL4, on an upstream bump), `translate`
  (Python, with a `--check` that the modules are what the dumps translate
  to), `check` and `replay` (Heather). The export reproduces byte for
  byte, and each dump names the commits it was taken from.
- **The generated model is to be the platform assumption**: what Heather's
  compiler is proved against and what tables are generated from, because
  the sanity of the platform has to be assumed somewhere.
  `issues/isa-model-platform-assumption.md` owns that; it reverses the
  direction §4.3 proposed, where Heather's rules stayed the authority.

The top-level `LICENSE-MIT` and `LICENSE-APACHE` that §6 and §9 found
missing were added the same day.

On trusting the translation: since the Heather text is what gets assumed,
the useful evidence is evidence about the Heather text. Replaying hardware
observations tests it against silicon directly, and HOL `EVAL` vectors test
the hand-written library meanings against HOL's kernel. A translator proved
faithful would add Sequent's own assurance about their HOL text, and
importing HOL proofs would not give computable definitions (HOL is
classical, with a choice operator). `issues/hol-generated-isa-models.md`
carries the plan.

## Appendix A. Reproducing the probe

Clone x86-hol at the commit above. Each case in
`tests/x86ExecCases[0-5]Script.sml` is one `Definition exec_case_N_def`
whose body is a tuple of HOL word literals (`0x…w`), in this order: the
instruction bytes; the entry address; sixteen registers in encoding order
(RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8–R15); sixteen XMM values; the
flags as an RFLAGS word (CF bit 0, PF 2, AF 4, ZF 6, SF 7, DF 10, OF 11);
the data window; the return address; two page permissions; then either
`Faulted <kind>` or `Reached rip regs xmm flags mask` and the data and
stack windows afterwards. `mask` has a bit set for each flag the
observation compares, so a clear bit is a flag the instruction leaves
undefined. A regular expression per field is enough to read them.

The Heather side is two functions over `x86_64` and `x86_64_step_forms`,
evaluated with `heather eval <file> 'all()'` on a generated list of calls:

```text
// 0: neither decoder; 1: a step form only; 2 + length: a register instruction.
fn seen(bytes: List<BitVec(8)>) → Nat {
    match decode_instruction(bytes) {
        Some(d) => 2 + d.length,
        None => match decode_step_form(bytes) { Some(_) => 1, None => 0 },
    }
}

// The decoded length, the sixteen registers, the six flags and the six
// defined bits after the instruction; empty when the bytes do not decode.
fn ran(bytes: List<BitVec(8)>, before: Gprs, flags: Flags) → List<Nat> {
    match decode_instruction(bytes) {
        None => [],
        Some(d) => {
            let e = execute_register(d.instruction, before, flags);
            [d.length, e.gprs.rax.toNat(), /* … r15 */
             bit(e.flags.cf), /* … of */ bit(e.flags.defined.cf), /* … of */]
        }
    }
}
```

`ran` is called with `Gprs(w(0x…), …)` and
`Flags(cf := …, …, defined := DefinedFlags::all())` built from the case's
input. A case agrees when every register equals the observation's and each
flag in both `mask` and Heather's `defined` equals the observed bit.
