---
title: Prove one Execute rule against the generated x86-64 step: ADD r64, r64
status: open
labels: [native,x86,semantics]
area: heather-in-heather
milestone: [hih-program-logic]
created: 2026-12-11
updated: 2026-12-17
---

[[isa-model-platform-assumption]] item 3 and [[hol-generated-isa-models]]
item 4 both say Heather's own x86-64 rules should become lemmas about the
generated model. This issue is the first one: `ADD r64, r64`, chosen because
nothing about it is undefined, so everything hard that shows up is about the
two models' shapes and not about the instruction.

## The two sides

Heather (`lib/std/arch/x86_64/x86_64.hthr`):

- `MachineState<M> { gprs, flags, rip, memory: M }`; `Flags` are six
  booleans and a `DefinedFlags` mask.
- `Execute(decoded, before, outcome)` holds when the instruction reads only
  defined flags and `outcome` is a fault or `execute_normal(decoded, before)`
  with its undefined flags filled by any values.
- `AddRR(destination, source)` runs `execute_add`: write the sum, set all six
  flags, all defined.

Generated (`vendor/sequent-isa/x86isa.hthr`):

- `SqX86Machine<F, A, B, C, D>` over a storage record `SqX86Storage` (five
  storage types since the 2026-12-16 bump; four before); it also has the
  vector registers, MXCSR, the direction flag, the FS and GS bases and the
  x87 state, which Heather's state lacks.
- `sq_step_with(ops, cpu, u, s) → SqX86Result<…>`: fetch up to fifteen
  bytes at `rip`, `sq_decode`, execute. A function, made total by two
  parameters: `u: SqEflags` supplies every flag an instruction leaves
  undefined, `cpu: SqX86Cpu` every vendor-specific result.

## The statement

A relation `Agree(h, s)`: the general registers and `rip` are equal, memory
agrees through the storage record, and each of the six flags agrees *where
Heather's mask says it is defined*. Then, for the bytes Heather's encoder
emits for `AddRR(d, r)`:

```
theorem add_rr_simulated(…, agree: Agree(before, s), fetched: <the bytes are at before.rip>):
    (cpu: SqX86Cpu) → (u: SqEflags) →
    Exists(λ after => Exists(λ next =>
        Execute(decoded(AddRR(d, r)), before, Returned(after))
        ∧ sq_step_with(ops, cpu, u, s) = SqNext(next)
        ∧ Agree(after, next)))
```

The direction matters. Compiler theorems quantify over everything `Execute`
allows, so they transfer to the generated model when every generated step
(for every `u` and `cpu`) is one `Execute` allows. That is the direction
above, and it is the one that moves trust. The converse (everything
`Execute` allows is reached by some `u`) says Heather's relation is not
looser than it need be; it is worth having and nothing rests on it. The
wording in the two parent issues ("a step the generated model allows") is
the converse and should be read as this.

The hypothesis that the instruction reads only defined flags stays on
Heather's side: where a flag is undefined the two states may differ in it,
the generated step would read the generated state's value, and Heather's
relation has no step at all. The simulation is of programs that do not get
stuck, which is what the compiler proves of its output.

## What it will show

- **Decode.** `sq_decode` on `REX.W 01 /r` and `REX.W 03 /r` followed by
  arbitrary bytes gives the generated `ADD` with length 3, for all 256
  register pairs. Whether the kernel can run the generated decoder on a
  list with an abstract tail, or needs a lemma per prefix shape, decides the
  form of every later decode lemma.
- **Storage.** An instance of `SqX86Storage` from Heather's memory
  interface, and `sq_fetchable` against Heather's fetch
  (`x86_64_fetch.hthr`).
- **State.** `Agree` has to say what happens to the parts Heather lacks:
  unchanged by this instruction, unconstrained in general.
- **Flags.** `add_flags` against the generated flag computation: six
  bit-vector identities, `bv_decide` material.
- **Cost.** Ten whole-case theorems through Sequent's own harness ran the
  kernel out of fuel (`docs/surveys/sequent-hol-isa-survey.md` §10.3). This
  measures one instruction proved the intended way.

## Then

- A shift by an immediate greater than one: the first instruction where `u`
  matters, proving that Heather's mask clears exactly the flags the
  generated step takes from `u`. Any flag the generated model defines and
  Heather's mask clears is a candidate for [[x86-flags-vendor-defined]]; any
  the other way round is a bug in one of them.
- A faulting instruction (`IDIV`): `SqFault` against Heather's `Exception`.
- A memory operand.

After those four the per-instruction lemma has a fixed shape and the rest of
the table is volume, which is where the step-lemma layer of
[[isa-model-platform-assumption]] item 4 starts.

## Done when

`add_rr_simulated` is proved in the library with the kernel cost of the
proof recorded here, and the shape of `Agree` is settled with
[[x86-64-machine-model]].

## A first probe (2026-12-16)

The generated half of the lemma, checked against the model at x86-hol
`3bbead5` (`-L scripts/hol-import/heather -L vendor/sequent-isa`, after
`import hol_prelude; import x86isa;` and the standard modules). Both
theorems check by `refl`, a few milliseconds each once the model is
loaded: the kernel reduces the decoder on concrete bytes, and the
executor's 191-arm `match` on a constructor with the state, the processor
record and the flag oracle all symbolic.

```
def Machine: Type = SqX86Machine<(BitVec(3) → BitVec(80)), (BitVec(4) → BitVec(64)), (BitVec(64) → BitVec(8)), (BitVec(64) → SqPerm), (BitVec(4) → BitVec(128))>;
fn bytes_of(xs: List<Nat>) → List<BitVec(8)> { xs.map(λ (n: Nat) => (BitVec::ofNat(n): BitVec(8))) }
def add_rbx_rax: SqX86Instr = SqBinopC(SqADD, SqS64, SqRmReg((0: BitVec(4))), SqRmReg((3: BitVec(4))));

// The bytes `48 01 d8` are `add %rbx, %rax`, three bytes long.
theorem decode_add(): sq_decode(bytes_of([0x48, 0x01, 0xD8])) = SqDecodedC(add_rbx_rax, 3) { refl }

// Executing it, for every processor record, flag oracle and state: one unfolding of the executor's arm.
theorem exec_add(cpu: SqX86Cpu, u: SqEflags, s: Machine):
    sq_execute_with(sq_functional_storage, cpu, u, add_rbx_rax, 3, s)
    = sq_next_rip(3, SqNext(sq_write_sized(sq_functional_storage, SqS64, (0: BitVec(4)),
          sq_binop_result(u, s.flags.cf, SqS64, SqADD, (s.regs)((0: BitVec(4))).band(sq_size_mask(SqS64)), (s.regs)((3: BitVec(4))).band(sq_size_mask(SqS64))).fst,
          ((s with { flags = sq_binop_result(u, s.flags.cf, SqS64, SqADD, (s.regs)((0: BitVec(4))).band(sq_size_mask(SqS64)), (s.regs)((3: BitVec(4))).band(sq_size_mask(SqS64))).snd }): Machine)))) {
    refl
}
```

So the generated side of an integer step lemma costs nothing to state one
unfolding down. What is left is the part this issue is about: unfolding
`sq_write_sized`, `sq_next_rip` and `sq_binop_result` to the register and
flag updates, and relating those to `Execute` under the `DefinedFlags`
mask. The record update needs its type written (`(s with { … }): Machine`)
or the elaborator cannot infer the state's first type argument.

## Log

- 2026-12-16: Not started; two things from the 2026-12-16 bump of the generated model to start from. The state type gained a parameter and a field (x87), so state the relation over one alias for the instance and not over `SqX86Machine<…>` spelled out ([[isa-model-platform-assumption]] log, same date); the definitions `ADD r64, r64` goes through did not change in the bump beyond that retyping. And check the lemma file without `--cache` while it is under edit: a file that imports `x86isa` and uses its step re-elaborates the model on its first check and after every edit, and over a warm declaration store that takes about two and a half minutes and stops at the default rail every time, where without the store it takes half a minute and finishes ([[import-over-warm-declaration-store-elaborates-slowly]]). Half a minute per edit is still the loop to shorten before many lemmas are written: keep the lemmas about one instruction form in a file of their own, so that an edit pays for the model once and not for the neighbours' proofs too. A probe the same day (body, "A first probe") found the generated side of the lemma cheap: decode and one unfolding of the executor's arm are both `refl`.
- 2026-12-17: The direct route now has this instruction: `x86_add_rr64_step` in `isa/x86_64/x86isa_alu.hthr` says the bytes of `add d, r` resident at RIP step the generated model to a named state, with no hand-written `Execute` on the other side ([[isa-model-platform-assumption]], "The add slice"). The simulation stated in this issue is still what is needed if the hand-written relation stays as the compilers' interface; if the compilers are restated over the generated step, it is not, and this issue closes unproved. Left open until that is decided.
