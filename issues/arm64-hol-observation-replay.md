---
title: Replay arm64-hol's hardware observations against the generated A64 model
status: open
labels: [native,arm64,testing]
area: heather-in-heather
milestone: [hih-program-logic]
created: 2026-12-11
updated: 2026-12-16
---

The generated A64 model (`vendor/sequent-isa/arm64isa.hthr`) kernel-checks
and has never been run against a processor's observations (eight
instructions were stepped by hand on 2026-12-16, below). The x86-64 model has agreed with
6,334 of Sequent's hardware observations (`vendor/sequent-isa/replay.tsv`);
the A64 one with none, though
arm64-hol carries 13,336 at the commit the dump names
(`tests/arm64NativeCases*Script.sml`, recorded with `tests/native_a64.c`
and `native_a64.S`; 13,168 before the 2026-12-16 bump, which added scalar
floating point). [[hol-generated-isa-models]] item
1 names this; it is its own piece of work and the one that decides whether
the A64 model can be leaned on at all.

## Scope

1. **Parse the cases.** `scripts/hol-import/parse_cases.py` reads x86-hol's
   case theories. arm64-hol's are a different record (general registers, SP,
   PC, NZCV, the vector registers, FPCR and FPSR, memory) in a table theory
   (`arm64NativeCaseTableScript.sml`). Read as data, as the x86 ones are.
2. **A harness.** `scripts/hol-import/heather/replay_harness.hthr` builds an
   x86 machine over a functional memory. The A64 one does the same for
   `SqArm64…` state and takes the feature record (`SqArm64Feat`) the model's
   step needs: which extensions the observed processor had.
3. **Run it** as `scripts/hol-import/run replay` does: chunks, resumable,
   per-case agreement, with the cases that get no answer counted apart.
4. **Sort the misses.** On x86 every miss so far was the evaluator (fuel or
   memory on wide numbers) and none a disagreement. A64's first run is
   where a translation mistake in a library entry only A64 uses would show.
5. **NEON and scalar float vectors from a host.** The float library is
   checked against x86 only (`scripts/float-conformance`). A64 differs where
   IEEE lets it: tininess before rounding, the default NaN's sign, which NaN
   propagates, FMA's invalid case, saturating float-to-integer conversion.
   `env_vectors.c` needs an A64 twin (intrinsics from `arm_neon.h`, FPCR and
   FPSR for mode and flags) so that the same `env_diff.py` compares an ARM
   machine with an x86 one row by row. This needs an ARM machine, or
   `qemu-aarch64` as a first approximation that is itself one of the
   environments under test ([[execution-environment-differences]]).

## A first smoke (2026-12-16)

The model does run. Eight instructions stepped with `sq_step_` over the
functional state by `heather eval`, in about two seconds, each giving the
value the A64 manual does (worked out by hand, so this is a smoke test of
the translation and no evidence from a processor): `add`, `adds` with a
carry out (Z and C set), `subs` with a borrow (N set, C clear), `mul`
truncating, `udiv`, `udiv` by zero giving zero, `clz`, and `udf`
faulting. The state it used is the start of item 2's harness:

```
def A64: Type = SqArm64Machine<(BitVec(5) → BitVec(64)), (BitVec(64) → BitVec(8)), (BitVec(64) → SqPerm), (BitVec(5) → BitVec(128))>;
def feat: SqArm64Feat = SqArm64Feat(True, True, True, True, True, True, True, True, True, True, True, True, True, True);
// One instruction word `w` at 0x1000, x1 and x2 set, everything else zero.
fn start(w: Nat, x1: Nat, x2: Nat) → A64 {
    SqArm64Machine(
        λ (r: BitVec(5)) => (if r.toNat().same(1) { (BitVec::ofNat(x1): BitVec(64)) } else { (if r.toNat().same(2) { (BitVec::ofNat(x2): BitVec(64)) } else { (0: BitVec(64)) }: BitVec(64)) }: BitVec(64)),
        (0x8000: BitVec(64)), (0x1000: BitVec(64)), Pair(False, Pair(False, Pair(False, False))),
        λ (r: BitVec(5)) => (0: BitVec(128)),
        λ (a: BitVec(64)) => (BitVec::ofNat(w.div((256: Nat).pow(a.toNat().sub(0x1000)))): BitVec(8)),
        λ (a: BitVec(64)) => SqPerm(True, False, True),
        (0: BitVec(64)), (0: BitVec(64)))
}
// probe(0xAB020020, 0xFFFFFFFFFFFFFFFF, 1), `adds x0, x1, x2`, steps to pc 0x1004 with x0 = 0 and NZCV = 0110.
```

In the kernel, the same day: `sq_decode(feat, 0x8B020020) = Some(SqAddShift(True,
False, False, 0, 0, 1, 2, 0))` (64-bit, add, no flags, no shift, x0, x1,
x2) checks by `refl`, and so does `sq_execute_with` of that instruction on
the state above giving x0 = 12, a few milliseconds each. The whole step
`sq_step_` on that state by `refl` ran the kernel out of fuel (the fetch
goes through the memory function above, a `Nat` division by a power of
256 per byte). That is the x86 picture again
([[x86-execute-rule-against-generated-step]]): decode and execute as two
lemmas are cheap, a concrete run through a functional memory is for the
evaluator. A file that imports the A64 model and uses its step checks in
under twenty seconds without `--cache`.

## Done when

- A count like the x86 one: of the observations at the dump's commit, how
  many agree, how many differ, how many get no answer and why.
- The count is in `docs/surveys/sequent-hol-isa-survey.md` and
  `docs/how-heather-earns-trust.md` beside the x86 figures.

## What it assumes from elsewhere

- [[nat-wide-evaluation]] for the cases that will run out of fuel.
- arm64-hol's cases stay out of `lib/`: BSD 3-Clause data, used for sweeps.

## Log

- 2026-12-16: The 2026-12-16 bump ([[hol-generated-isa-models]]) moved arm64-hol to `e712d79`. Still nothing has run the A64 model. What the bump changes for this issue: 13,336 observations (168 more, scalar floating point), a machine state with FPCR and FPSR, a `FPException` fault, and five `ScalarFp…` instruction constructors, so the float cases need the harness to carry the two registers and will meet [[nat-wide-evaluation]] as the x86 binary64 cases do. arm64-hol now carries its own copies of the `binary64…` theories, taken from x86-hol; the two generated modules therefore each hold their own translation of the same float kernel (the definitions the two dumps share are identical term for term today; nothing keeps them so). A lesson from the x86 side worth applying before the A64 parser is written: `parse_cases.py` reads case theories by regular expression and broke three ways in one bump (a new numeral spelling, windows written as `bytes_of_num`, a record literal in a case). Dumping the case table through `export.sml`, typed, as the ISA theories are, would not have.
