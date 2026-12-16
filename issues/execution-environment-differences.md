---
title: Find where execution environments differ, and order the model checks by it
status: open
labels: [native,x86,testing,semantics]
area: heather-in-heather
milestone: [hih-program-logic]
created: 2026-12-11
updated: 2026-12-11
---

The replay of Sequent's observations asks whether the model agrees with the
processor the observations were recorded on. It cannot see the two ways a
model is wrong for the people who run compiled programs:

- **Over-definition.** A model that fixes what processors are free to vary
  agrees perfectly with the one processor it was fitted to.
- **The environment is not that processor.** An x86-64 Linux binary is run
  on Intel and AMD chips fifteen years apart, under `qemu-user` (how an ARM Linux machine runs an amd64 container),
  under Rosetta in a Linux VM (Docker Desktop and OrbStack on Apple
  silicon), under FEX or box64, under Valgrind, on gVisor and WSL1 where the
  system calls are emulated.

Checking more cases in the kernel ([[hol-generated-isa-models]] item 1)
answers neither. What answers both is comparing environments with each
other, with no model in the loop: wherever two of them differ, a theorem
about compiled code either does not depend on the answer or names the
environment it is about. This issue owns that comparison and the list it
produces, and the list orders the model checks.

## Which differences can break a theorem

A compiler theorem says: from a state the model describes, the program
computes this and does not fault. An environment breaks it when

1. it computes a different value from the model, in a place the program
   later reads;
2. it faults where the model does not (a missing extension, an alignment
   check, a split lock);
3. the operating-system boundary differs: the entry state, what a system
   call returns and destroys, the page size.

An environment that is more permissive than the model (no fault where the
model faults) breaks nothing the compiler proves. Decoder strictness on
encodings the compiler never emits matters only for reading foreign code.

## First result: scalar float, QEMU against a processor

`scripts/float-conformance/run env` (`env_vectors.c`, `env_diff.py`), an
Intel Xeon against `qemu-x86_64` 8.2.2, 238,256 rows a side:

| MXCSR | Differ | What |
|---|---|---|
| default | 480 results | two different NaN operands: processor returns the first, QEMU the larger significand |
| default | 39,064 flags | the denormal-operand flag, which QEMU never sets |
| DAZ and FTZ set | 5,715 more results | MIN and MAX of a denormal; both binary16 conversions (the processor ignores DAZ and FTZ there) |

Everything else agrees: rounding in four modes, overflow, underflow and its
flag, MIN and MAX on zeros and NaNs, out-of-range conversion to integers,
compares, FMA including `0 · ∞ + NaN`. The three decisions this supports are
filed: [[float-nan-payloads]], [[float-exception-flags]],
[[x86-mxcsr-entry-assumption]].

## The risk list

Ordered by how likely a difference is to reach a program the compiler emits
today or soon.

**The operating-system boundary** (every program crosses it).

- Entry state. The ABI fixes RSP and what is on the stack; RDX holds a
  function pointer or zero; every other register is unspecified, and
  emulators' loaders leave different things there. Check what the entry
  theorems assume.
- `SYSCALL` destroys RCX and R11 and the flags are not promised. Heather's
  Linux model already takes both registers as arbitrary and the flags as
  undefined (`linux_x86_64_io.hthr`,
  [[linux-syscall-flags-not-promised]]). An emulator translating the system
  call need not put RIP and RFLAGS there, so this was the right call.
- Page size. Apple silicon and some ARM servers use 16 KiB or 64 KiB pages;
  `mmap` and `mprotect` then round differently from what a 4 KiB assumption
  expects ([[native-arena-mmap]]). Short reads and writes, `EINTR`.
- gVisor and WSL1 reimplement the system calls themselves.

**Integer instructions the compiler emits.**

- Undefined flags: after a shift by more than one (OF) or by a masked count
  at or above an 8- or 16-bit operand's width (CF too), after `MUL` and
  `IMUL` (SF, ZF, AF, PF), `DIV` and `IDIV` (all six), `BSF` and `BSR`
  (all but ZF), `BT` (OF, SF, AF, PF), AF after shifts and the logic
  operations. Intel, AMD
  and every emulator differ here. The models leave these open
  (`DefinedFlags`, the generated step's `u`); the check is that neither
  defines one that varies ([[x86-undefined-flags]],
  [[x86-flags-vendor-defined]],
  [[x86-execute-rule-against-generated-step]]).
- `IDIV` faults: divide by zero and the most negative value over −1. An ARM
  host has no such trap, so a translator synthesises it. The four replay
  cases that get no answer are `idivq` ([[x86-idiv-signed-division]]).
- Zero-extension of 32-bit writes in the odd cases: `CMOVcc` with a false
  condition (still zero-extends, and still reads a memory source), `BSF` of
  zero, `XCHG EAX, EAX` against `NOP`.
- Shift and rotate counts: masked to 5 or 6 bits, flags untouched at a
  masked count of zero, rotates by a multiple of the width.
- Bytes that mean something else on older chips: `F3 0F BD` is `LZCNT` with
  the extension and `BSR` without it, likewise `TZCNT` and `BSF`; these give
  different answers, silently. `POPCNT`, `MOVBE`, BMI fault instead. `LAHF`
  and `SAHF` and `CMPXCHG16B` are missing from the first 64-bit chips. Rule
  to state: the compiler emits the 2003 baseline only, or the entry theorem
  assumes a named feature level.

**Float, when the compiler emits it.**

- Under the default MXCSR: NaN choice and the denormal flag, as measured.
- On an ARM host: tininess before rounding (underflow flag only), the
  default NaN's sign, saturating conversions, `FMIN` semantics for MIN and
  MAX, FMA's invalid case. Whether Rosetta gets each right is not known
  here; `env_vectors` is static so that it can be run there.
- `RCPSS`, `RSQRTSS`: results differ between Intel and AMD by design. Never
  emit them, or promise only the error bound.
- x87: never emit.

**Reading foreign code only.**

- `66`-prefixed near branches (16-bit on AMD, 32-bit on Intel: the length
  differs), redundant and misplaced prefixes, undocumented aliases
  (`D0 /6`, `F6 /1`), instructions longer than fifteen bytes.

**Not yet reachable.** Threads and memory ordering (QEMU on an ARM host
does not give x86's ordering; Rosetta does), self-modifying code, signals.

## Scope

1. **An integer twin of `env_vectors`.** A static harness that takes cases
   (bytes and a machine state, the replay's case format), runs each on the
   environment and prints the outcome. x86-hol's `tests/native_harness.c`
   does this with a signal handler and no ptrace, so it should run under
   emulators as it is; use it from the clone, or write Heather's own if its
   licence or shape gets in the way. Run Sequent's cases and a generator for
   the list above in each environment.
2. **Environments.** Here: an Intel Xeon and `qemu-user` (8.2 and current).
   Wanted: an AMD chip, Rosetta for Linux on a Mac, an old CPUID level
   through `qemu -cpu` models or Intel SDE, Valgrind.
3. **Whole programs.** Run the tool tests (`crates/cli/tests/native_tools.rs`,
   the tools beside GNU's) with the compiled binaries under each emulator.
   This is the cheapest test of the operating-system boundary.
4. **A decision per difference**, recorded in one table: the model leaves it
   open; the compiler does not emit or read it; or a named assumption covers
   it. A difference with none of the three is a bug to file.
5. **Only then choose the kernel-checked slice.** The replay cases worth a
   `refl` theorem in the suite are the ones on this list, not a sample of
   the cases that agree (`vendor/sequent-isa/replay.tsv`).

## Done when

The table of item 4 exists for the instructions the compiler emits, with at
least Intel, AMD, `qemu-user` and Rosetta as columns.

## Log

- 2026-12-11: Scope item 3, a first taste: `wc_l_tool`, `echo_tool` and `cat_files_tool` from `lib/native/native_tools.hthr`, built by `write-elf`, give the same output and exit status on an Intel Xeon and under `qemu-x86_64` 8.2.2 with its default, `max`, `Conroe` and `Opteron_G1` processor models (a few inputs each, including a missing file for `cat`). Not yet the tool tests themselves, and not Rosetta.
- 2026-12-11: The QEMU measurement and what Heather does about it are documented in `docs/native/system-contract-design.md` §7 (Minus: document it; no guarantee that QEMU behaves this way, but a good reason to beware), with a pointer from `docs/how-heather-earns-trust.md` §4. New rows of this issue's table go there as they are measured.
