# What carries over from a Clight proof?

We checked the same two versions of libuv's `uv_translate_sys_error`
in three source models and followed real machine calls. The change
[replaces a conditional negation with the negative of an absolute value](c-identical-objects.md).
At the most negative input the new intermediate is not representable
in signed `int`. Is a proof that both programs compute the right
number for all inputs enough to approve that edit?

| Evidence | Original at `INT_MIN` | Edit at `INT_MIN` | Scope |
| --- | --- | --- | --- |
| Cerberus C11 | Defined | Undefined at the inner negation | Exhaustive interpretation of each of four concrete calls per version |
| Heather, ordinary signed arithmetic | `INT_MIN` | Undefined | All 2³² arguments to the expanded expression |
| Heather, wrapping negation | `INT_MIN` | `INT_MIN` | Modular interpretation of this fragment |
| CompCert Clight in Rocq | `INT_MIN` | `INT_MIN` | Every 32-bit argument and initial Clight memory |
| Heather, x86-64 | `INT_MIN` | `INT_MIN` | The measured bodies under their machine preconditions |

The **source changes its contract** in ordinary C. An all-input
Clight result still holds. Its conclusion concerns Clight's own
semantics. A sound use of that result for ordinary C needs the
extra representability argument at the source operations.

## Use exactly the same text

The [driver](../../examples/c/rocq/translate.py) checks that both
Linux preprocessing routes chose byte-for-byte identical definitions
and that the wrapping build selected the same edit. It takes the
intervals already checked in the [GCC and Clang experiment](c-identical-objects.md).
Each isolated definition includes the entire signature. Its only type
is `int` and there are no calls, macros or globals in the expansion.

We supplied the two slices as separate translation units to CompCert
and to Cerberus. That avoids importing incompatible private libuv
headers. It establishes no fact about the rest of `core.c` in either
tool. Full GCC and Clang objects and their selected source intervals
are still inputs to the Heather proofs.

Cerberus evaluated each definition in C11 mode with arguments
`INT_MIN`, `INT_MIN + 1`, `0` and `INT_MAX`. Seven calls gave the
expected answer. For the edited minimum, Cerberus reported
`UB036_exceptional_condition` at `<3:28--3:38>`. In the isolated
input this range covers `-sys_errno`. The driver checks the span
against the bytes, as well as the classification.

## A proof on the exported program

[Translate.v](../../examples/c/rocq/Translate.v) imports the normalized
`clightgen` exports directly. Its theorem `both` constructs a
`Clight2.eval_funcall` of each function, with no external event
and unchanged memory. The returned bits are

```text
Vint (Int.repr (- Z.abs (Int.signed i)))
```

CompCert's [semantics of unary minus](https://github.com/AbsInt/CompCert/blob/v3.18/cfrontend/Cop.v)
use [modular integer negation](https://github.com/AbsInt/CompCert/blob/v3.18/lib/Integers.v).
Negating twice gives the original word, including the word for
`INT_MIN`. The second theorem `intermediate` shows that the mathematical
**final** value always fits and the positive intermediate fits exactly
when `Int.signed i <> Int.min_signed`.

We ran `coqc` and `coqchk` with CompCert commit
[14d616046](https://github.com/AbsInt/CompCert/tree/14d616046360a0b2611ebdfc2f98368af402e1f7)
(tag `v3.18`, version string `3.17`). `Print Assumptions intermediate`
reported a closed proof. `Print Assumptions both` reported functional
extensionality, classical assumptions including two decisions from
the classical reals library, and parameters for CompCert external
functions and inline assembly. Neither body calls any of them.
The receipt preserves the exact report. Heather neither imports
these theorems nor treats their conclusions as axioms.

## What can an actual caller tell apart?

For an independent check we compiled the saved expansions with
`ccomp -std=c18 -O2`. The original takes 32 bytes, the edit 31.
Both contain these three instructions before the arithmetic.

```text
48 83 ec 08       sub rsp, 8
48 8d 44 24 10    lea rax, [rsp+16]
48 89 04 24       mov [rsp], rax
```

Let `S` be the calling routine's stack pointer immediately before
CALL. The processor places the continuation at `S − 8`. These
instructions then write `S` to the word at `S − 16`. The two GCC
and two Clang providers in this test leave that word alone.

Our [assembly caller](../../examples/c/scalar/observe_slot.S)
initializes that word to zero before the call. Afterward it returns
the zero-extended integer in RAX and the observed word in RDX.
A [C client](../../examples/c/scalar/observe_slot.c) checks both fields.
Under the System V ABI this private space is available to the callee.
A caller cannot require those bytes to survive a call. The extra
observation is intentional and demonstrates a permitted difference.

| Providers | Linked clients | Calls | Wrong integer answers | Nonzero observed words |
| --- | ---: | ---: | ---: | ---: |
| GCC, original and wrapping edit | 4 | 262,176 | 0 | 0 |
| Clang, original and wrapping edit | 4 | 262,176 | 0 | 0 |
| CompCert, original and modular edit | 4 | 262,176 | 0 | 262,176 |

The [proof](../../examples/c/scalar/probe/compare.hthr) gives the
**exact** observed value. For every pair of a register-only and
a spilling build, all input words and independent initial register
states, the C return values agree. The second results differ.
The comparison has 8 × 4 = 32 pairs. The [stack argument](../../examples/c/scalar/probe/stack.hthr)
separates the two return addresses from the initialized word.
The [linked execution](../../examples/c/scalar/probe/link.hthr)
checks the caller bytes, the displacement and the callee bytes,
including the two RET instructions. A common load bias is permitted.
For each actual pair of locations we also construct a
[layout](../../examples/c/scalar/probe/image.hthr) with the specified
code and aligned stack, so success cannot rely on inconsistent
placement assumptions.

The generated proof uses the original strict C result as its common
contract. For the CompCert objects the Heather expression evaluator
uses modular negation, then checks refinement against the original.
`ccomp` received no `-fwrapv` flag. This is a separate check of
emitted code, with an explicit model of this one operation. We have
no verified general translation from Clight to Heather.

The combined check had 22,078 declarations and an arena replay of
29,824 entries, with zero axioms, unfinished entries and dependent
entries. The proof starts at the assembly observer. Its C client,
assembly and link commands and the identification of executable
slices are external. This is a test of a single-threaded call.
The probe uses no guarantee about another build's private stack space.

## Reproduce the comparison

Start with [the Linux build and edit](c-identical-objects.md#reproduce-it).
Use the [CompCert, Rocq and Cerberus setup](c-source-survey.md#reproducing-the-comparisons).
Build `ccomp` in the same CompCert tree as `clightgen`.

```sh
python3 examples/c/rocq/translate.py "$COMPCERT" target/uv-edit \
  --cerberus --coqchk --out target/uv-models
python3 examples/c/observe_slot.py "$COMPCERT" target/uv-edit target/uv-models \
  --controls --out target/uv-stack
```

The first command writes the source slices, Clight exports, Rocq
proof and assumptions, and the eight interpreter results. The second
saves the new objects, linked executables, `proof.hthr` and replay
receipt. Look for `Pair0::differs`. The negative checks change the
callee address by a byte, supply the other CompCert body, and change
the observer load to read the inner return address. All three claims
must fail at the link theorem.
