# A different C contract in the same executable

**Can we replace a function?** For one change to libuv the answer depends
on whether you plan to keep today's binary or compile the revised source
again. Even exact agreement of the entire executable missed the difference.

The [companion experiment](c-libuv-clight.md) carries these exact
source slices into CompCert and Cerberus. It also follows a machine
caller that can distinguish two providers returning the same number.

## The edit

[libuv 1.52.1 on Linux](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/unix/core.c#L1518)
converts a system error into a nonpositive number. We changed one return
statement in a scratch copy of `src/unix/core.c`. The original project
has no overflow here.

```diff
 int uv_translate_sys_error(int sys_errno) {
-  return sys_errno <= 0 ? sys_errno : -sys_errno;
+  return -(sys_errno < 0 ? -sys_errno : sys_errno);
 }
```

The second line takes an absolute value first. At `INT_MIN`, or
−2,147,483,648, its **inner** negation would have to produce +2,147,483,648.
That is outside the range of a signed 32-bit `int`. The outer negation
cannot repair an undefined C evaluation. In the original expression
the selected operand is just `sys_errno`.

| Input | libuv | Edited | Edited with `-fwrapv` | All six machine functions |
| --- | ---: | ---: | ---: | ---: |
| −2,147,483,648 | −2,147,483,648 | **Undefined** | −2,147,483,648 | −2,147,483,648 |
| −2,147,483,647 | −2,147,483,647 | −2,147,483,647 | −2,147,483,647 | −2,147,483,647 |
| 0 | 0 | 0 | 0 | 0 |
| 2,147,483,647 | −2,147,483,647 | −2,147,483,647 | −2,147,483,647 | −2,147,483,647 |

Heather proved the exception is **exactly one** of the 2³² input
words. Replacing the original source with the edited source loses
that input. Reversing the edit preserves every defined answer. Both
directions work between the original and the wrapping edit.

## What did the compilers do?

We used the project's `-O3 -std=gnu11` commands on x86-64 Linux.
All six objects contain the same four instructions for this symbol.

```text
89 f8        mov    eax, edi
f7 d8        neg    eax
0f 49 c7     cmovns eax, edi
c3           ret
```

At `INT_MIN`, `neg` writes `0x80000000` and sets the sign and overflow
flags. `cmovns` tests the sign flag. It leaves the answer alone here.
The [execution proof](c-scalar.md) checks the flags and result for
every word. The machine instructions continue to implement the
**original** source even at the input where the new source makes
no promise. Either compiler could legitimately generate different code
for the edited version in a future build.

Within each compiler the complete object file was identical before
and after the edit. Each equality is also checked as a theorem on
the supplied lists of bytes. Hash prefixes here identify the files.

| Compiler | Original and edited `core.c.o` | SHA-256 prefix | Wrapping edit | SHA-256 prefix |
| --- | ---: | --- | ---: | --- |
| GCC 14.2.0 | 31,952 bytes | `d8d1047dd82289e0` | 31,968 bytes | `e97881a930cdec1f` |
| Clang 22.1.8 | 29,360 bytes | `b8883e9c398605d9` | 29,424 bytes | `54e5b3f72baf3623` |

We compiled the [client](../../examples/c/scalar/observe.c) once with
each compiler. For each combination of caller and provider, we linked
the same client object with each of the three provider objects before
the corresponding `libuv.a`. The four original–edited pairs of Linux
executables were byte-for-byte equal as files. The equality of the
executables is a measurement made by the driver.

| Caller | Provider | Bytes in each original–edited file | Shared SHA-256 prefix | Calls from `main` | Target before and after | Target with `-fwrapv` |
| --- | --- | ---: | --- | --- | --- | --- |
| GCC | GCC | 215,912 | `341d5e62aaa7d343` | `50f6`, `5144` | `6f10` | `6f10` |
| GCC | Clang | 196,896 | `1ad49070dc48a5d9` | `4f56`, `4fa4` | `69f0` | `6a20` |
| Clang | GCC | 215,952 | `704641a938b2ac1f` | `50cd` | `6e90` | `6e90` |
| Clang | Clang | 196,896 | `a42ece5cd0bdb226` | `4f2d` | `6970` | `69a0` |

Addresses are hexadecimal, before adding a load bias. With the wrapping
flag the Clang callee moved by 48 bytes. For instance, the first GCC
call to Clang changed from `e8 95 1a 00 00` to `e8 c5 1a 00 00`.
Requiring the same call instruction would have rejected a valid
replacement. Checking only the bytes of the callee would have missed
the source-level mistake.

## What does Heather establish?

[The generator](../../examples/c/error_edit_proof.py) uses the same
[parser](../../examples/c/scalar/read.hthr), [inclusion rule](../../examples/c/scalar/inclusion.hthr)
and [machine contract](../../examples/c/scalar/contract.hthr) as the
ordinary source and object checks. Within `C::Object::Scalar`, these
are the useful places to inspect the generated proof.

* `Edit0::refuted` uses one old defined result and an undefined new
  result to derive a contradiction from a proposed source refinement.
  `Build0::domain` checks the entire domain. The proof covers both
  preprocessors and all four original–edited compiler pairs.
* `Swap0::checked` uses [distinction](../../examples/c/scalar/reuse.hthr).
  The old proof of the decoded instructions still applies at the
  measured destination in the revised image. The theorem proves the
  **old** call contract and retains the source counterexample.
  `Swap0::minimum` gives the machine answer on that very input.
* `Exchange0::keeps` uses [source inclusion](../../examples/c/scalar/pair.hthr)
  for the wrapping edit. This argument would also work if the two
  instruction sequences differed.

There are six call sites per variant across the four executables.
The proof compares **all 36 pairs** from the original to the edited
images, and **all 36 pairs** from the original to the wrapping images.
Each side has its own caller state, addresses and stack. The theorem
starts at the supplied call instruction and follows it through return.
It assumes the stated code, data and stack permissions, CPU features
and an undisturbed thread. It concerns the selected call, with the
same argument on both sides. It does not establish whole-program
equivalence, or a guarantee about any future compilation.

The combined file checked 22,134 declarations. The arena kernel
replayed 29,801 entries with zero axioms, unfinished declarations or
dependent declarations. Preprocessing, selection of the expanded
text and the identification of sites and sections in the linked
images remain external. The driver ran only the eight executables
with total C expressions, for 524,352 translator calls and 48 other
library calls. No run relied on the undefined expression.

## Reproduce it

Use the Linux output of the [libuv build](../../examples/c/README.md#repeat-the-libuv-experiment)
and the same compiler commands. From the Heather checkout, choose
new output directories.

```sh
python3 examples/c/error_edit.py "$LIBUV" target/uv-linux --out target/uv-edit --controls
```

Inspect `proof.hthr` and `receipt.json`. The receipt includes the full
hashes, compiler commands, source intervals, call displacements, offsets
and theorem names. The driver expects the observed byte equalities
for this experiment. A toolchain that generates different bytes may
need the [general comparison](../../examples/c/README.md#compare-32-bit-expressions)
instead. Failure of a byte equality is no evidence of miscompilation.

For the **source question alone**, use any supported snapshots. Here
are the original GCC command and the two revised commands preserved by
the experiment. These checks have no object or executable premise.

```sh
name=uv_translate_sys_error
d=target/uv-edit/gcc
python3 examples/c/read.py "$LIBUV/src/unix/core.c" "$name" --scalar \
  --database target/uv-linux/gcc/compile_commands.json --load target/uv-old
python3 examples/c/read.py "$d/core.c" "$name" --scalar \
  --database "$d/edited.json" --load target/uv-new
python3 examples/c/read.py "$d/core.c" "$name" --scalar \
  --database "$d/wrap.json" --load target/uv-wrapped
python3 examples/c/compare.py target/uv-old target/uv-wrapped --rule scalar \
  --prove-as defined --out target/uv-restored
python3 examples/c/compare.py target/uv-old target/uv-new --rule scalar --out target/uv-lost
```

The last command exits unsuccessfully. Its `counterexample.hthr` and
`counterexample.k1` are successful proofs that the replacement fails.
The input in `receipt.json` is `[2147483648, 0]`. The first word is
`INT_MIN` and the unused second argument is zero. The same experiment
using the Clang commands found the same input.

## Restrict the caller

The original and revised functions have a common defined answer
exactly when `sys_errno != INT_MIN`. A caller can use the edit if
it can prove this restriction every time it makes the call.
[The predicate](../../examples/c/scalar/limits.c) writes the minimum
as `-2147483647 - 1`. A positive decimal literal `2147483648` by
itself already lies outside the signed 32-bit fragment.

With the preceding imports and linked images still in place, try

```sh
python3 examples/c/read.py examples/c/scalar/limits.c representable \
  --scalar --load target/uv-allowed
python3 examples/c/compare.py target/uv-old target/uv-new --rule scalar \
  --when target/uv-allowed --exact --out target/uv-domain
d=target/uv-edit
python3 examples/c/scalar.py "$LIBUV/src/unix/core.c" \
  --database target/uv-linux/gcc/compile_commands.json \
  --database target/uv-linux/clang/compile_commands.json \
  --select uv_translate_sys_error --replace "$d/clang/core.c" \
  --replacement-database "$d/clang/edited.json" \
  --replacement-partial uv_translate_sys_error 0 0 -2147483648 0 \
  --when target/uv-allowed --exact \
  --image "$d/gcc_calls_gcc_original" --image "$d/clang_calls_clang_original" \
  --image "$d/gcc_calls_clang_edited" --out target/uv-conditional
```

The source proof replayed 5,920 entries. With both original objects
and the one Clang replacement, the arena checked 29,518 entries.
It checked 29,564 for the linked comparison, including five direct
call sites in three executables and six conditional substitutions.
All three replays finished with zero axioms.

This compares the existing calls on an explicit assumption. Look
in `linked/calls.hthr` for `Exchange0::keeps`. It makes no claim
that `main` always excludes the minimum. The client above deliberately
includes it in the runs with total source expressions. For an example
that checks the argument preparation too, see [the two compiled
callers](c-caller-range.md).
