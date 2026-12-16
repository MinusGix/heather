---
title: Track what the generated x86-64 model lacks: AVX-512, SHA, system instructions
status: open
labels: [native,x86,generator,upstream]
area: heather-in-heather
created: 2026-12-11
updated: 2026-12-16
---

The generated x86-64 model (`vendor/sequent-isa/x86isa.hthr`) is Sequent's
x86-hol, whose stated scope is 64-bit user-mode code: the general-purpose
integer instructions (the x86-64-v2 base with BMI1, BMI2, ADX, MOVBE and
CRC32) and a subset of SIMD and cryptographic instructions. Its decoder
rejects everything else. This issue tracks what "everything else" holds
that Heather will want, and where each piece should come from.

Minus (2026-12-11): file it; mostly "check on Sequent in the future".

## Not in the model (checked against the generated module, 2026-12-16)

| Family | State | Where it should come from |
|---|---|---|
| AVX-512 (EVEX encodings, ZMM and mask registers) | absent: no EVEX decoding, the state has no ZMM upper halves or `k` registers | upstream; a large addition to the state as well as the decoder |
| SHA extensions (`SHA256RNDS2` and the rest) | absent on x86-64; the A64 model has SHA-1/2/3 behind its feature record | upstream |
| VEX.256 AES and `PCLMULQDQ`, GFNI | absent (VEX.128 AES and `PCLMULQDQ` are there) | upstream |
| x87 and MMX-register forms | **present since the 2026-12-16 bump** (this row said "probably never"): the x87 stack with its control, status and tag words, binary80 arithmetic, BCD, the environment and `FXSAVE`/`FXRSTOR` images, and the MMX forms. The transcendental instructions, partial remainders and some save-image fields are not computed: the processor record supplies them (`fsin`, `fprem_partial`, `x87_save_pointers`, …), as it does the reciprocal approximations | upstream |
| `SYSCALL`, `SYSENTER`, `INT n`, `HLT` | rejected (`sq_decode` of `0F 05` is `SqRejected`) | Heather, see below |
| `CPUID`, `RDTSC`, `RDRAND`, `XGETBV`, `XSAVE` | absent (`FXSAVE` and `FXRSTOR` are there) | upstream for the deterministic ones; the others need an oracle parameter like the undefined flags have |
| Unmasked SSE exceptions | a computation that would raise one with its MXCSR mask clear is `Fault Unsupported` | upstream, if ever wanted |
| Concurrency, `LOCK` as more than sequential | not modelled: the model is one sequential thread | not from this model |

## SYSCALL is Heather's, and should stay so

Heather's own model already has it: `FormSyscall` in
`lib/std/arch/x86_64/x86_64_step_forms.hthr`, with the Linux layer
(`lib/std/os/linux/`) treating a terminal `SYSCALL` as "an explicit OS
boundary, not a new case of the architecture's normal instruction
execution relation". That split is the right one to keep under
[[isa-model-platform-assumption]]: the processor assumption is the
generated step, the operating-system assumption is the Linux model, and
the combined machine hands over exactly where the generated decoder
rejects `0F 05`. Because the generated model rejects it, the two never
overlap. What is missing is the statement of that composition; it belongs
to [[isa-model-platform-assumption]].

## How upstream additions arrive

A bump is `scripts/hol-import/run dump`, `drift`, `translate`, `check`,
`replay` (`vendor/sequent-isa/README.md`). New instruction families show up
as new constructors of `SqX86Instr`, which `run drift` lists, and this
table gets re-checked at each bump. Both upstreams change many times a
day, so checking every month or two is enough to notice.

What upstream chooses to add is not what Heather would have asked for
first: the six days before the 2026-12-16 bump went to x87 and MMX (54
instruction constructors, a fifth storage parameter on the machine state,
fourteen more fields of the processor record), and none of the rows above
moved. A consumer of the model pays for those additions in the size of the
state and of the executor's `match` whether or not it uses them
([[isa-model-platform-assumption]]).

## If Heather needs a family before upstream has it

Options, cheapest first: ask upstream (they take issues and the project is
active); write the family in HOL4 in x86-hol's style, test it with their
hardware harness, and offer it upstream, so it arrives through the
generator like everything else; or, last, write it in Heather beside the
generated module, which gives up the independent validation for that
family and should be marked as such.

## Log

- 2026-12-16: Body updated for the 2026-12-16 bump: x87, MMX and FXSAVE/FXRSTOR are in the model now, and nothing else on the list moved. Which of the new instructions have evidence behind them is in [[generated-isa-unreached-definitions]] (18 of 191 instruction constructors have none on the Heather side).
