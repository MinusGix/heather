# Linked lexer cost on the Heather library

Keep Rust as the default. The most recent complete read took **2.77×**
the Rust time, and keeping eight tokens per file took **10.22×**.

## Shared bytes-level optimization

The [shared pipeline](../../docs/native/optimizer-design.md#completion-through-optimization)
reduced the single-token scanner's code and stack sizes, but its code
executed **1.10% more instructions**. The batch scanner grew in both
dimensions. These are scanner measurements. The full-read timings above
predate the change.

| Program | Code bytes before → after | Stack bytes before → after |
| --- | ---: | ---: |
| `scan_token` | 10,173 → 10,166 | 176 → 168 |
| `scan_tokens` | 12,345 → 12,396 | 344 → 352 |

`scripts/bench-native --quick --no-compile` reported 190.7 → 192.5
instructions per byte for the linked scanner, including its Rust wrapper.
The Rust lexer also moved from 106.8 to 109.6, so I measured the two
scanner bodies together on identical inputs.

I assembled `scan_token.s` from `a09b8e226` and the regenerated copy,
prefixed the old object's symbols with `objcopy --prefix-symbols=old_`,
and linked both into one executable. Starting each file at offset zero
with previous kind zero, I compared the entire return word at every
step, including whitespace and comments. Both scans agreed on 21,841,014
calls across 1,839 Heather library files at `1ffd1f4fa` (58,457,255 bytes),
with no refusals. Each Callgrind 3.24 run selected just one version. Summing the
instruction counts within each assembly program, excluding the caller,
gave 9,928,728,510 → 10,038,211,569 instructions (169.85 → 171.72 per byte).

Two register copies explain most of the increase. Offsets are relative
to the start of the regenerated program.

- At `0x2607`, the loop copies `r14` to `rdx` before masking it.
  The old loop masked in place. That copy ran 80,645,086 times.
- At `0x244c`, the scanner copies `rsi` to `r8` before adding three.
  The old code added in place. That copy ran 50,678,974 times.

Together with the remaining moves, register copies cost 131,325,912
extra instructions. Folding a constant in the entry saved one instruction
per call, and the program executed 1,839 fewer `and` instructions.
The next placement experiment should compare the cost of both operand
orders after accounting for which input register can be reused.

Across 102 linked programs, 11 changed and total code size grew by
216 bytes. SHA-256 compression fell from 99,375 to 99,304 instructions
per block at the same 1,149 calls per block.

Compression exposed a pitfall in costing span guards. Three guarded
functions looked small after inlining, but their fallback arms kept
otherwise unreachable callees alive. That build needed 9,250 code bytes,
304 stack bytes and 120,032 instructions per block. Restricting both
arms to the callees still used by the tidied function brought those
figures back to 6,166 bytes, 240 bytes and 99,304 instructions.

## Checked narrowing on 2026-12-17

[Shared lowering](../../docs/native/optimizer-design.md#checked-narrowing-in-shared-lowering)
now uses the bound on an unsigned load to omit redundant truncation.
In `scan_at`, the two shifts by 56 after the indexed `movzx` disappeared.
The certified `scan_token` program went from 10,181 to 10,173 bytes.
The loop guard, the second length comparison, the zero fallback and
all five owned lexer helpers remain unchanged.

Compare the assembly at `552b3c957` and `b4738ba4e` over the **same**
`lib` tree from `b4738ba4e` (1,807 files, 58,192,756 bytes).
Both builds agreed with Rust on 15,665,235 tokens including EOF,
with no errors or fallbacks. The prefix comparison covered 16,263
tokens with no fallbacks. Callgrind 3.24.0 measured the full reads
using `scripts/bench-native --lexer` with `--quick` for the baseline.

| Reader | Instructions per byte | Instructions per token |
| --- | ---: | ---: |
| Rust, both builds | 106.07 | 394.01 |
| Linked before | 305.89 | 1136.31 |
| Linked after | 303.13 | 1126.06 |

That saves about 160.5 million instructions over the corpus, or 0.90%
of the linked full read. The scanner still materializes its compound
guard on every iteration.

The new build's medians in milliseconds across ten alternating samples
on logical CPU 2 (Xeon Platinum 8573C, Rust 1.100.1) were as follows.
The baseline ran during certificate generation with different scheduling,
so only compare instruction counts across builds.

| Read | Rust | Linked |
| --- | ---: | ---: |
| Full | 703.412 | 1948.797 |
| Eight tokens per file | 1.685 | 17.214 |

Across all 102 linked programs, ten changed and their combined text
size fell by 1,140 bytes. The same lowering also reduced SHA-256
compression from 109,423 to 99,375 instructions per block, counting
200 blocks with collection toggled at `sha256_compress`.

## Original profile on 2026-12-16

On 2026-12-16, linked lexing took **2.83×**
as long for a complete read and **10.89×** as long when keeping eight
tokens per source. Both readers produced the same tokens, values, spans
and EOF positions across 1,729 files. There were no errors or fallbacks.
The linked reader handled all 15,452,069 returned tokens including EOF.

### Reproduce

Run `scripts/bench-native --lexer` with Valgrind available. This run used
the `lib` tree at `d6368e318` (57,484,597 bytes), an Intel Xeon Platinum
8573C cloud CPU pinned to logical CPU 2, Linux x86-64, Rust 1.100.1 and
Callgrind 3.24.0. The [method](../../docs/native/native-benchmarking.md#complete-lexer-and-prefix-reads)
includes token construction and destruction on both sides. The full
instruction counts subtract the cost of reading the corpus.

| Full read | Instructions per byte | Instructions per token | MB/s |
| --- | ---: | ---: | ---: |
| Rust | 108.59 | 403.98 | 79.80 |
| Linked | 303.62 | 1129.52 | 28.17 |

Times below are milliseconds per pass over the corpus. Each entry gives
the minimum, median and maximum of ten samples with alternating order.
Each prefix sample averages 32 passes. The prefix includes reading the
next token to decide to stop and returning a synthetic EOF.

| Read | Rust | Linked |
| --- | ---: | ---: |
| Full | 669.716 / 720.341 / 832.821 | 1957.636 / 2040.755 / 2332.082 |
| Eight tokens per file | 1.652 / 1.699 / 2.871 | 16.335 / 18.500 / 20.612 |

The untimed full comparison observed 403,625 numeral and quoted reader
scratch slices totaling 27,067,120 bytes, including each use of a local
eight-word buffer. Of those calls 12,285 used heap-backed scratch.
The largest single slice was 3,296 bytes. The prefix produced 15,561
tokens including EOF with zero such calls. Reducing those allocations
alone cannot fix the prefix cost. These measurements exclude token
storage and do not estimate peak process memory.

### What the instruction counts show

Of 17,529,713,409 instructions in the raw linked profile, 9,913,987,510
(56.56%) fell inside the emitted `scan_token` program. This denominator
includes startup and loading, unlike the normalized figures above.
These are self costs, so a call's body counts once. The addresses below
are file virtual addresses from this particular executable.

| Range, end exclusive | Work | Instructions |
| --- | --- | ---: |
| `adafa..adcb3` | `scan_from` loop and its frame | 4,339,928,197 |
| `ad96c..ad9f2` | `scan_at` byte read and family selection | 1,777,976,223 |
| `ad6e7..ad8fd` | `scan_choose` dispatch | 1,427,954,035 |
| `ab597..ad6e7` | Individual transition families | 1,564,970,765 |

To inspect this, run `objdump -d -M intel --no-show-raw-insn` on the
executable named by the profile's `cmd` line. Follow the call at the
end of `scan_token` to the [loop](../../lib/lang/lexer/lexer_span.hthr).
The generated program has public labels only at selected entries.
Callgrind attributes the loop to the nearby `scan_accept` symbol even
though the loop inlines the acceptance check.

The loop guard at `adb35..adb73` executes 17 instructions 100,697,903
times, including 21,437,199 final tests. It builds Boolean results for
the length, failure and dead-state checks and combines them before
branching. Each of the 79,260,704 advancing iterations calls `scan_at`,
which compares the index to the length again and follows its `movzx`
byte load with a left and right shift by 56. The general optimization
opportunity is to branch directly on the guard and carry its range fact
into the byte read. This would benefit trivia too. Prefix timing alone
does not isolate which step dominates prefix reads.

Track the next experiment in [the scanner loop issue](../../issues/linked-scanner-loop-guard.md).
