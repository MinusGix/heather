# `owned fn` kernels, compiled to native code

> **Previous toolchain.** This directory needs the tag `legacy-final-2026-12`. It does not
> check or build with the current `heather`. See [examples](../README.md).

`kernels.hthr` holds small `owned fn` kernels: a lexer's identifier scan (its
loop test under `&&`, and again leaving by `break`), a lower-case prefix and a
checksum by `for x in xs` over a list, in-place word adds over `u64` and `u32`
(the `u32` one wraps at 2^32), tabs to spaces, sums by loop and by recursion, a
span copy, a `u32` sum that wraps, a `u32` minimum, an eight-word update and
its loop (`axpy`), a program of three functions (`scale_add` calling `scale`
and `add_into64`), and a field scanner returning a tuple whose view names its
bounds (`field`, read by `field_width` and `field_first`). `heather compile-owned` places, plans and lowers each
one through the bytes level. It kernel-checks a certificate for the bytes,
then writes a static Linux ELF or a System V `.s` file
(`docs/native/owned-native-cli.md`).

```sh
# A static ELF entered through the certified start code: the answer is the exit status.
heather compile-owned examples/owned-native/kernels.hthr ident_end --elf ident_end \
    --arg 'str:foo bar' --arg 7 --arg 0
./ident_end; echo $?            # 3

# The --report harness writes the answer words and the &mut buffers; --run reads them back.
heather compile-owned examples/owned-native/kernels.hthr add_into64 --report --run \
    --arg 1,2,3 --arg 10,20,30 --arg 3
# ran: dst = [11, 22, 33]

# A System V function to link from C; the file states its C declaration.
heather compile-owned examples/owned-native/kernels.hthr untab --asm untab.s
cc main.c untab.s               # void untab(uint8_t *buf, uint64_t buf_len, uint64_t n);
```

A sequence parameter is passed as its address and its element count. The
certificate is written beside the output as `<stem>_certificate.hthr`.
`heather check -L lib/std -L lib -L examples/owned-native` rechecks it.

The certificate also states the composed `EndToEnd` at the bytes, for every
level-2 specification of the program (docs/native/owned-native-cli.md §2).

`wide16` keeps sixteen words live at once, more than the registers: the
planner stores one to a frame slot and loads it back where it is added.
Each of its reads is guarded (a list shorter than sixteen reads zeros), and
sixteen guards in a row take the planner minutes
(issues/owned-wide-guarded-reads-cost.md), so the CLI tests leave it out.
`byte_at` is refused, with its reason. `wide24` keeps twenty-four words
live at once under one bounds test, ten of them in frame slots, and
`wide32` thirty-two, its slots past the sixteenth and its saves reached by
four-byte displacements. `byte_at` takes a `Nat`, a word
of no fixed width. `axpy`'s loop is inlined into its routine, so it takes
`axpy`'s eight words and no counter of its own, and its guards read the
lengths there. Every kernel here, `axpy`'s loop, `scale_add`'s five
routines and the SHA-256 message schedule (`schedule`) included, compiles
with its certificate: the certificate is staged a routine and a part at a
time, so no theorem in it grows with the program
(`docs/native/owned-native-cli.md` §2).

`nested.hthr` holds loops inside loops: an in-place insertion sort
(`sort_u64`, its inner loop writing the buffer the outer pass writes again),
a lexer writing each token's kind and bounds from two inner scanning loops
(`lex_tokens`), and a loop under an `invariant` (`count_up`), the fact
erased from its code.

`erased.hthr` takes preconditions as erased proof parameters: a bound
`h: ∥i.toNat() < xs.len()∥` (or a plain `i.toNat() < xs.len()`) has no
layout, so the compiled function takes no register for it, and the read or
write it bounds is a plain load or store with no length compare
(`get_unchecked`, a Briggs–Torczon sparse set's `sparse_member`, `swap_at`
over two buffers). The caller owes the bound, as C's callers of an
unchecked accessor do.

```sh
heather compile-owned examples/owned-native/erased.hthr get_unchecked --run --arg 10,20,30 --arg 2
```

`arith.hthr` divides: `/` and `%` on words are Heather's total
`BitVec::udiv` and `urem` (by zero, all ones and the dividend), compiled to
the machine's `DIV` behind a branch-free guard so it never meets a zero
divisor: Euclid's `gcd`, `digit_sum` and `decimal_len` (`% 10`, `/ 10`), a
hash-bucket histogram (`buckets`, `key % cap` for any `cap`) and `div32` on
`u32`s.

```sh
heather compile-owned examples/owned-native/arith.hthr gcd --run --arg 1071 --arg 462
```

`records.hthr` holds tokens as records and their kinds as an enum:
`lex_toks` is `lex_tokens` writing one `List<Tok>` (`record Tok { kind:
TokKind, start: u64, end: u64 }`) instead of three parallel arrays, its
kinds a flat `inductive TokKind { Word, Digits, Other }`, `score`
weighs each token by a `match` on its kind, and `empty_words` reads and
rewrites records in place. A flat enum is a `u64` (its
constructor's position) and a multi-arm `match` on it a chain of `==`
tests; a list of records of words of one width is packed, the records'
words end to end, so `--arg zeros:24` is room for eight tokens and the
report shows each token as its three words.

```sh
heather compile-owned examples/owned-native/records.hthr lex_toks --report --run \
    --arg 'str:ab 123+x' --arg zeros:24
# ran: answer [4]
# ran: toks = [0, 0, 2, 1, 3, 6, 2, 6, 7, 0, 7, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
```

`dropin.hthr` holds `memchr8`, a byte scan proved against a recursive
specification (`first_index`) with no axioms: the core of a drop-in
`memchr` (docs/native/verified-drop-in-equivalence-design.md, stage D0).
`crates/cli/tests/native_dropin.rs` compiles it with `--asm`, assembles the
`.s` to an ordinary `.o`, and links it behind a C adapter with libc's
signature:

```sh
heather compile-owned examples/owned-native/dropin.hthr memchr8 --asm memchr8.s
as memchr8.s -o memchr8.o
cc client.c memchr_abi.c memchr8.o      # memchr_abi.c: void *memchr(const void *, int, size_t) over memchr8
```

[Benchmark CRC32](../../docs/archive/native-benchmarking.md#levenshtein-and-crc32)
with and without table preparation using `scripts/bench-native --kernels`.

`crc.hthr` holds `crc32`, zlib's CRC-32, whose 256-word table is a stack
array (`let mut t = List::on_stack(0u32, 256);`, lib/lang/ownership/owned_stack.hthr):
the C caller passes only the CRC and the bytes, and the `.s` shim carves the
table from its own frame. `crc32_correct` proves it computes the bitwise
CRC-32 (one `if` per bit, no table) with no axioms, and
`crates/cli/tests/native_dropin.rs` links it behind zlib's `crc32_z`
signature against a bitwise C reference:

```sh
heather compile-owned examples/owned-native/crc.hthr crc32 --asm crc32.s
# C: uint32_t crc32(uint32_t crc, const uint8_t *s, uint64_t s_len);
heather compile-owned examples/owned-native/crc.hthr crc32 --run --arg 0 --arg 'str:123456789'
# ran: exit status 38   (0x26, the low byte of 0xCBF43926, the standard check value)
```

`matchers.hthr` is regular expressions matched by one routine:
`regex_run` (lib/std/text/regex/native.hthr) walks a checked table's
layout over the bytes, an add and two loads a byte, and is compiled once;
an expression is its data, the two word lists `Table::class_words` and
`Table::words`. `Regex::native_accepts` proves, for every checked table
that fits, that it answers 1 exactly on the byte strings the expression
denotes; `matchers.hthr` declares `[0-9a-f]+` and `[a-z_][a-z0-9_]*` by
`native_regex def`, which publishes each table with that theorem at it, the
table written out as a literal and its check proved one row per theorem
(its size by evaluation).
`crates/cli/tests/native_owned.rs` links the `.s` from C with the layouts
`heather eval --check` prints and checks it against C matchers written by
hand. With `--check` the kernel decides by `refl`, before anything is
printed, that the term's value is the list read, so a file written from
the output is the checked table's layout (only the printing of numbers is
outside the proof):

```sh
heather compile-owned lib/std/text/regex/native.hthr regex_run --asm regex_run.s
# C: uint64_t regex_run(const uint64_t *classes, uint64_t classes_len, const uint64_t *words, uint64_t words_len, const uint8_t *s, uint64_t s_len);
heather eval examples/owned-native/matchers.hthr 'hex::table().flat()' --check
# [0, 6, 12, 6, 12, 6, 0, 6, 6, 6, 6, 6, 1, 6, 12, 6, 12, 6, 0, 18, 18, 18, 18, 18]
```

The same two expressions are declared by `native_matcher def`, which also
writes each table's two lists as constants and an `owned fn hex_run(s)`
that walks them; `T.nth(i).unwrap_or(d)` on a constant list compiles to a
table laid out in the code (`Stmt::Table`), so the routine is
self-contained, and `hex::run_native` says it answers 1 exactly on the
strings the expression denotes:

```sh
heather compile-owned examples/owned-native/matchers.hthr hex_run --asm hex_run.s
# C: uint64_t hex_run(const uint8_t *s, uint64_t s_len);
```

`native_matcher def` matches UTF-8 text: its table is of the expression's
translation to bytes (`lib/std/text/regex/utf8.hthr`), which matches
exactly the UTF-8 spellings of what the expression matches, so `word =
"[a-zé€]+"` takes `é` and `€` as the two- and three-byte sequences they are,
with nothing decoded at run time. Those spellings are the standard
encoder's bytes (`lib/std/text/regex/utf8_string.hthr`), so
`word_string` states the matcher on a `String`: run on its UTF-8 encoding,
`word_run` answers 1 exactly when `[a-zé€]+` matches the string.
`native_owned.rs` checks `word_run` and `word_scan` against a strict C
decoder.

`native_matcher def` also declares `owned fn hex_scan(s)`, a scanner over
the same constants (`lib/std/text/regex/matcher.hthr`): it answers
the longest prefix of `s` the expression denotes, 0 for none and its
length plus one otherwise, the step a tokenizer takes per token.
`hex::scan_accepts` says the prefix it names spells a match and
`hex::scan_maximal` that no longer prefix does:

```sh
heather compile-owned examples/owned-native/matchers.hthr hex_scan --asm hex_scan.s
# C: uint64_t hex_scan(const uint8_t *s, uint64_t s_len);
```

`mode1.hthr` and `mode1_loop.hthr` are Mode 1 of the same design (stages D3
and D3-loops): a specification, an `owned fn` meeting it, and the lemma a
foreign object's proof meets it through. `crates/cli/tests/native_lift_obj.rs`
lifts GCC's `max_u64` and its looping `sum_bytes` with `heather lift-obj`
and proves each returns the `owned fn`'s answer with no axioms.

`bitcount.hthr` scans and counts bits: `x.ctz()`, `x.clz()` and
`x.popcount()` on words are Heather's total `BitVec::ctz`, `clz` and
`popcount` (zero has the width's zeros), each one `TZCNT`, `LZCNT` or
`POPCNT`: the SWAR index of a word's first zero byte (`first_zero_byte`)
and of a given byte (`find_byte`), `bit_length`, `hamming`, the set bits of
a list (`ones_total`) and a `u16`'s zeros counted in a 64-bit register
(`zeros16`).

```sh
heather compile-owned examples/owned-native/bitcount.hthr first_zero_byte --run --arg 0x6c6c65006f6c6c65
```

`shifts.hthr` shifts by a variable amount: `x << k.toNat()` and
`x >> k.toNat()`, `k` a word of `x`'s width, are Heather's `shift_left`
and `shift_right` (zero from the width up), each one `SHL`/`SHR r, CL`
and a fix-up for counts past 63: a SwissTable control byte write
(`set_byte`, 100 bytes), the plain shifts at 64, 32 and 8 bits, and a bit
field (`field`). `swar_table.hthr` is SwissTable's probe with its SWAR
match scan a loop inside the probe loop (`find_key`), and an insert that
lends two buffers `&mut` and calls two looping `owned fn`s (`insert_key`).

```sh
heather compile-owned examples/owned-native/shifts.hthr set_byte --run --arg 0x1122334455667788 --arg 3 --arg 0xab
```

`filters.hthr` holds Linux filters that read real standard input and write
real standard output (`io::read`, `io::write`, `io::exit`;
`docs/native/owned-native-cli.md` §6): `echo_once`, `cat`, `untab` and
`wc_c` (`wc -c`).

```sh
heather compile-owned examples/owned-native/filters.hthr cat --elf cat \
    --arg zeros:4096 --arg 4096
printf 'a\tb\n' | ./cat
```

All three are certified, the looping filters included.

## Client optimizer rules

[own_optimizer.hthr](own_optimizer.hthr) imports [own_word_rules.hthr](own_word_rules.hthr).
That import makes two proved word identities and a learner available to
`compile-owned`. Try them from the repository root.

```sh
heather compile-owned examples/owned-native/own_optimizer.hthr delta --asm delta.s
heather compile-owned examples/owned-native/own_optimizer.hthr top_byte --asm top_byte.s
heather compile-owned examples/owned-native/own_optimizer.hthr low_seven_of_top_byte --asm seven.s
heather check --deny-axioms examples/owned-native/refinement.hthr
```

* In `delta`, the matcher sees both operands of `x - x` and applies
  `sub_self` directly.
* In `top_byte`, the learner sees a shift by 56 and proposes `k = 8`
  for `top_mask`. Replay checks the shift and the mask against the rule.
  Since `2^8 - 1 = 255`, the mask disappears.
* In `low_seven_of_top_byte`, the learner makes the same guess, but the
  mask is 127. The check fails and the AND stays in the program.

Look for `Edit::Rule` in the generated certificates. Remove `register`
from `top_bits` to try just the theorems, or pass `--no-optimize` to keep
every node.

[refinement.hthr](refinement.hthr) shows how to compose these operations
in Heather with `keep(p).apply(merge).apply(simplify)`. It proves the
result refines the input even when a cost function chooses the pipeline.
See [optimizer design §12.1](../../docs/native/optimizer-design.md#121-optimizations-as-refinement-tactics)
for the distinction between this example and the CLI pipeline.

## Checked range propagation

[own_ranges.hthr](own_ranges.hthr) registers a mask rule and a learner.
The learner asks how large a word can be. The same code works for a
byte load, an addition and a branch condition.

```sh
heather compile-owned examples/owned-native/own_ranges.hthr sum_mask --report --run --arg 255 --arg 255
heather compile-owned examples/owned-native/own_ranges.hthr sum_low_byte --report --run --arg 255 --arg 255
heather compile-owned examples/owned-native/own_ranges.hthr masked_sum --report --run --arg 255,1,2
heather compile-owned examples/owned-native/own_ranges.hthr below_256 --asm below.s
```

The sums return 510 and 254. The first mask covers all possible sums
and disappears. The second clears bit 8 and must stay. The loop returns
258 and needs no mask after the byte load.

To add a new source of bounds, `high_byte_range` proves that a word
shifted right by 56 is at most 255. Try replacing `rule theorem` with
`theorem` on that declaration. With the rule, `high_byte_sum` compiles to
15 bytes. Without it, the mask stays and the function takes 24 bytes.

| Function | Before range propagation | With range propagation |
|---|---:|---:|
| `sum_mask` | 38 bytes | 29 bytes |
| `masked_sum` | 56 bytes | 47 bytes |
| `below_256` | 35 bytes | 7 bytes |
| [`crc32`](crc.hthr) | 898 bytes | 820 bytes |

These are certified x86-64 routine bytes for the same source with the
library at `ffedebdce` and with local range propagation. The count excludes
the start code and System V shim. The certificate records `Edit::Using`
for a rewrite with derived premises and `Edit::PruneBy` for a proved
branch choice. In `below_255`, input 255 still takes the fallback.
See [how the proofs work](../../docs/native/optimizer-design.md#122-asking-for-a-local-fact).

## Levenshtein distance

Run [`scripts/bench-native --kernels`](../../docs/archive/native-benchmarking.md#levenshtein-and-crc32)
to compare both optimizer modes with C Myers, including repeated patterns.
The command also benchmarks CRC32 against C and system zlib and writes a
standalone HTML report. With GNU `objdump` installed the report includes
side-by-side assembly. See the [loop comparison](../../docs/archive/native-benchmarking.md#reading-the-generated-assembly).

The [Levenshtein tracker](../../docs/library/levenshtein-design.md) covers
library candidates, proof friction and optimizer experiments.

[Loop guard fusion](../../lib/native/bytes_level/bytes_level_guards.hthr)
runs by default. It lets the load and store in `masks` share a bounds check.
Run the check below to compare the same input with and without the
pass (`fused_guards` and `separate_guards`). See the [proof interface](../../docs/native/optimizer-design.md#126-registered-loop-passes)
and [timings](../../docs/archive/native-benchmarking.md#fusing-the-mask-table-guards).

The optimized builder also checks the table length once at entry.
With 256 words, every byte is in range. Other lengths keep the fused
bounds check. Both paths use an indexed OR for each in-range update.
See the [assembly and timings](../../docs/archive/native-benchmarking.md#checked-loop-versioning-and-indexed-or).

The [specialization example](levenshtein_specialize.hthr) runs a checked
Heather pass on the placed `scan` routine. Compare a table of 256 words
with one of 255. Only the shorter table needs the fallback. This is a
[call-site proof](../../docs/native/optimizer-design.md#123-loop-invariants-and-call-arguments).
The CLI retains the generic lookup and uses loop induction to remove
the duplicate guard in the stack fill.

```sh
heather check --deny-axioms examples/owned-native/levenshtein_specialize.hthr
```

[Myers' bit-vector algorithm](levenshtein.hthr) computes global, unit-cost
edit distance on **bytes**. A pattern of 0 through 64 bytes fits in one
word. The text can be longer. Heather checks the pattern bound at the
call site and erases it, so C callers must enforce it. The native code
requires x86-64 with POPCNT.

The proof has three parts.

1. [Wagner–Fischer](levenshtein_spec.hthr) defines the reference distance
   on natural numbers. [Optimality](levenshtein_optimal.hthr) constructs an
   alignment at that cost and proves every alignment costs at least as
   much. The cost is at most the longer input length.
2. A column starts at the text prefix length. Each step down the column
   changes the distance by +1, 0 or −1. Two bitsets mark the increases and
   decreases. The [carry lemma](levenshtein_bits.hthr) explains why one
   addition propagates matches through consecutive increases. The local
   proof covers both outcomes of the byte comparison for every pair
   of incoming changes.
3. [The implementation proof](levenshtein_proof.hthr) follows the actual
   table writes and scan loop. Summing the changes needs just two masked
   population counts after the loop. The theorem `distance_optimal` gives
   the minimum alignment cost as a natural number for any text whose
   length fits a word, even when an intermediate sum wraps.

The scan states the column equations directly. The `scan_step` proof
is `refl`. The [standard word pass](../../lib/native/bytes_level/bytes_level_polarity.hthr)
keeps the complement of the horizontal plus mask so a shift supplies
the low zero. Two [library rules](../../lib/native/function_ir/function_ir_rules.hthr)
then let one use skip an XOR and recover the carry bits with another XOR.
The [benchmark](../../docs/archive/native-benchmarking.md#shortening-the-levenshtein-recurrence)
isolates the three changes and measures the cost of checking them.

[`word_scheduling.hthr`](word_scheduling.hthr) isolates two optimizer
decisions. `step_twice` applies both word rules twice in one straight-line
function. `pressure_mask` adds two independent inputs early enough to
release a register and avoid a stack frame. See the
[assembly comparison](../../docs/archive/native-benchmarking.md#multiple-windows-and-register-pressure).

```sh
heather native owned examples/owned-native/word_scheduling.hthr step_twice --report --run --arg 42 --arg 123456 --arg 8
heather native owned examples/owned-native/word_scheduling.hthr pressure_mask --report --run --arg 42 --arg 123456 --arg 8 --arg 10 --arg 17
```

[The single-row implementation](levenshtein_row.hthr) is a separate
executable comparison. It gets the same compilation checks and differential
tests. The minimum-cost theorem covers Myers. The native certificates
cover the compiled programs, with the System V shims outside the proof.

For one pattern against many texts, zero a 256-word table and call
`masks(table, 256, pattern, m)` once. Then call
`scan(table, 256, text, n, m)` for each text, keeping the table and
pattern length together. Zero the table again before changing patterns.
The same `masks_correct` and `scan_correct` proofs apply.

Run from the repository root with `heather` on PATH.

```sh
d=examples/owned-native
out=target/levenshtein
mkdir -p "$out"
heather axioms distance_optimal --deny-axioms --cache "$d/levenshtein_proof.hthr"
for entry in distance masks scan; do
    heather compile-owned "$d/levenshtein.hthr" "$entry" --cache --asm "$out/$entry.s"
done
heather compile-owned "$d/levenshtein_row.hthr" row_distance --cache --asm "$out/row_distance.s"
cc -std=c11 -O3 "$d/levenshtein_test.c" "$out/distance.s" "$out/row_distance.s" \
    "$out/masks.s" "$out/scan.s" -o "$out/check"
"$out/check" --bench
```

The [driver](levenshtein_test.c) checks all three paths against a two-row C reference.
It exhausts pairs of strings through length seven over bytes 0 and 255,
then checks full-word carries, empty inputs and deterministic random data.
Omit `--bench` for tests alone. The first benchmark includes setup on
every call for 128 independent pairs per size. The second uses one pattern
against 128 texts and compares rebuilding the table with reusing it.
Only the reuse timing excludes preparation. Each time is the best of six
samples with rotating execution order and input generation excluded.
