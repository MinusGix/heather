# When do the Linux and Windows error translations agree?

For [libuv 1.52.1](https://github.com/libuv/libuv/tree/1cfa32ff59c076ffb6ed735bbc8c18361558661f)
we can now say **exactly when** the general Linux and Windows error
translations give the same integer. They agree for every nonpositive
`int` and exactly one positive input, **4094**. The result holds across
GCC and Clang, even when the client and library use different compilers.

On Linux the [C expression](c-scalar.md) returns nonpositive inputs
unchanged and negates positive ones. On Windows [the source](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/win/error.c#L65-L183)
has a switch. Its 100 explicit positive cases never return the negation
of their input. The default `UV_UNKNOWN` is −4094. There is no case 4094.

For Windows we also checked a second function. It changes the answer for
exactly two inputs, even though one compiler emitted a conditional jump to
the **other function** and the other emitted an unconditional jump.

| Input | Linux general | Windows general | Windows write |
| ---: | ---: | --- | --- |
| −2147483648 | −2147483648 | −2147483648 | −2147483648 |
| 109 | −109 | −4095 `UV_EOF` | −4047 `UV_EPIPE` |
| 232 | −232 | −4088 `UV_EAGAIN` | −4047 `UV_EPIPE` |
| 1101 | −1101 | −4070 `UV_EIO` | −4070 `UV_EIO` |
| 4094 | −4094 | −4094 `UV_UNKNOWN` | −4094 `UV_UNKNOWN` |
| 10013 | −10013 | −4092 `UV_EACCES` | −4092 `UV_EACCES` |

This compares **numbers**. An operating system need never report many
of them. Equal numbers need not describe the same error on two platforms.
A function name and machine signature alone are insufficient grounds for
substitution. A library client needs the contract for its target.

[Reproduce the checks](../../examples/c/README.md#check-the-windows-error-switches).
The [function index](c-libuv-coverage.csv) covers the other definitions
in the same four builds. The offline version can also show the path for
an input, calculated from the cases and linked tables.

## What does one proof cover?

Consider the Windows input 10013. The source returns `UV_EACCES` for
`WSAEACCES`. In the two expansions this is the constant expression
`(10000 + 13)`. Both compilers use a table starting at 10004. In both,
the difference is 9, so a 32-bit signed word is read at byte offset 36.

| Library linked to its own compiler's client | Table offset from entry | Signed word | Target offset | Result |
| --- | ---: | ---: | ---: | --- |
| MinGW-w64 GCC 14 | 36,620 | −36,238 | 382 | Move −4092 to EAX and return |
| Clang 22.1.8, Windows GNU | 32,920 | −32,400 | 520 | Return immediately |

The second compiler set EAX earlier. The checker needs [a proof that
the value is still there](../../examples/c/dispatch/arrival.hthr) on
the path to this entry. It cannot assume every target starts with a
move. For input 1101, GCC instead executes a shift and a bit test.
Bit 1 of `0x2002085e` is set. Clang gets the same answer through
its table starting at 1100, slot 1, target offset 155.

| Windows library | General / write bytes | Inclusive table ranges | Table words | Shift inputs | Cases outside these groups |
| --- | --- | --- | ---: | ---: | ---: |
| GCC | 733 / 30 | 0–277, 10004–10065, 1225–1236 | 352 | 1100–1129 | 15 |
| Clang | 563 / 23 | 10004–10065, 1–277, 1100–1236 | 476 | None | 13 |

The 828 words include duplicates and default entries. GCC's slot 0
exists even though the input 0 returns before reaching the table.
Heather checks the slot's address and contents. The positive-input
condition prevents the proof from using its default answer at 0.

## From the C bytes to the jump

1. [The collector](../../examples/c/dispatch_build.py) takes the
   original CMake inventories, both `libuv.a` archives and the GCC and
   Clang preprocessing commands. It reruns preprocessing, checks the
   digest and requires the object to equal the unique named member in
   that build. The Windows libraries use `-std=gnu11 -O3` and
   `-fno-strict-aliasing`. The [build instructions](../../examples/c/README.md#repeat-the-libuv-experiment)
   include the warning option used for the rest of the Windows build.
2. [Heather reads](../../examples/c/dispatch/read.hthr) the selected
   `uv_errno_t` declaration, including all 86 enumerators, the complete
   definition of `uv_translate_sys_error` and its write-specific caller.
   It checks parameter references, enum lookup, constants, case
   uniqueness, default behavior and the identity of the tail callee.
   The switch body is split only between complete statements. The
   [generator](../../examples/c/dispatch_source.py) checks that
   concatenation recovers every original byte in the selected interval.
   The kernel checks each group and their concatenated list of entries.
   The GCC general definition is 21,731 bytes with line markers,
   compared with 3,740 for Clang.
3. GNU objdump suggests instruction boundaries and jump targets.
   [The path generator](../../examples/c/dispatch_paths.py)
   proposes branch conditions. A proof must derive each one from the
   machine state. Each path must establish a return or arrive in a
   [particular range](../../examples/c/dispatch/stage.hthr) with a
   positive input, the right index register and any required EAX value.
   The [sparse-case proof](../../examples/c/dispatch/sparse.hthr)
   allows removal of covered cases only after excluding them for the
   current input.
4. For a table, [the index argument](../../examples/c/dispatch/selection.hthr)
   proves the effective address and bounds, and supplies the readable
   word and its proof together. [Each row](../../examples/c/dispatch/words.hthr)
   must point to an actual instruction and produce the source answer.
   The proof follows the load, sign extension, addition, indirect
   jump and return. For a register test, [the shift proof](../../examples/c/dispatch/shifted.hthr)
   covers all 30 shift counts and shares the remainder of the program.
   The checker also verifies the direct returns and the backward
   branch from the [write function](../../examples/c/dispatch/caller.hthr).
5. [The COFF check](../../examples/c/dispatch/relocations.hthr)
   reads the complete input objects. It matches the two names and
   offsets, reads the section and symbol records, and checks the
   patched text and table words against the linked data. Each
   `IMAGE_REL_AMD64_REL32` field includes its old signed addend.
   The new word counts from the **end of that field** to the
   resolved address plus the addend. The subsequent table jump
   adds that signed word to the **table base**. Confusing the two
   origins is an error. GCC has three text patches here. Clang has
   four, including the tail branch. See Microsoft's
   [COFF relocation specification](https://learn.microsoft.com/en-us/windows/win32/debug/pe-format#coff-relocations).

## Two actual link choices

The [client](../../examples/c/dispatch/observe.c) is compiled once
per compiler at `-O2`. Each unchanged client object links with both
archives. [The request reader](../../examples/c/dispatch/request.hthr)
finds the section defining `main`, the five bytes `e8 00 00 00 00`
and the unique overlapping relocation. It verifies the name of
the undefined external. GCC marks the reference as a function.
Clang gives it COFF type zero. Neither tag describes a C signature.

For the GCC client the first call to the general function is 75
bytes into `main`. Linking the Clang library moves `main` from
`0x140008020` to `0x140007f80`. The callee stays at `0x140001590`.
The call changes from `e8 20 95 ff ff` to `e8 c0 95 ff ff`.
The call at offset 84 to the write function keeps the same bytes
because both addresses move by 160 bytes. For the Clang client the
first call stays fixed and the write call changes.

[Relink](../../examples/c/dispatch/relink.hthr) pairs the same
request in the same object with the actual destinations in the two
images. It includes proofs of execution and equality of the low
32-bit return values. Each [call proof](../../examples/c/dispatch/call.hthr)
runs from the CALL through RET. It checks the pushed return word,
resumption address and stack pointer, memory, direction flag,
nonvolatile registers and vectors. It allows a common load bias
given the required code, table, CPU, address and permission premises.
At zero bias [the concrete example](../../examples/c/dispatch/exercise.hthr)
supplies these premises. It maps the measured code and tables and a
separate aligned stack with 32 bytes of home space. The word in
ECX is arbitrary. No proof of the rest of `main` is needed to
state what that call does.

[The cross-target proof](../../examples/c/dispatch/profiles.hthr)
combines the Linux expression and Windows switch readers. It establishes
both returns from explicit initial states and compares EAX. Six Linux
call sites times six Windows general call sites give **36** pairs.
The [case argument](../../examples/c/dispatch/difference.hthr) proves
the agreement condition for all 32-bit inputs by induction on the
case list. The Windows wrapper comparison similarly covers every input.

## Replays, tests and limits

| Replayed input | Source declarations including imports | Arena entries |
| --- | ---: | ---: |
| GCC client, both Windows libraries | 23,278 | 31,146 |
| Clang client, both Windows libraries | 23,246 | 31,114 |
| First comparison plus six Linux sites | 23,619 | 31,494 |
| Second comparison plus six Linux sites | 23,575 | 31,450 |

All four replays have zero axioms and no unfinished or dependent
entries. The comparison imports both the Windows client proof and
the [Linux calls](c-scalar.md). Counts overlap. The generator puts
groups of branch proofs in separate modules. A single large file
exceeded the standard memory cap during elaboration.

The four PE executables ran under Wine 10.0. Each processed 11,011
inputs, including both signed extremes, giving **88,088** observed
calls in total. The [controls](../../examples/c/dispatch_checks.py)
check successful claims before requiring one failure at each of
eight changed claims. They cover an override, a mask, a retained
return value, a table displacement, the tail destination, the
external symbol, the call destination and stack separation.
Six more tests reject stale evidence before constructing the report.

The parser targets these switch forms. The build, preprocessing,
choice of intervals and machine profile, archive extraction,
PE section map and mapping of the measured executable bytes remain
external. The binary theorem describes those instructions in the
Heather machine model. It does not establish Windows loader behavior,
unwinding, a complete C translation unit, the safety of the test harness,
or a Microsoft `cl.exe` build. A different lowering can require a new
proof. A refused shape carries no verdict.
