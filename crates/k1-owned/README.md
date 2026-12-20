# heather-k1-owned

A small first-order ownership checker and freestanding C99 emitter for Linux
x86-64 System V. Only the Rust driver, tests and benchmark harness need a host
runtime. The owned functions use scalar locals and caller memory.

## Reproduce

From the workspace root with stable Rust, GCC and GNU binutils on PATH, run

```sh
cargo test -p heather-k1-owned -- --test-threads=4
cargo clippy --no-deps --all-targets -p heather-k1-owned -- -D warnings
cargo run --release -p heather-k1-owned --example bench
```

Native verification requires GCC, GNU nm, objcopy, sha256sum, /proc and /dev/stdout.
The benchmark also uses GNU size and objcopy. To save a standalone export, use

```rust
use heather_k1_owned::Kernel;

let (module, cert) = Kernel::Sum.compile().unwrap();
cert.verify().unwrap();
std::fs::write("sum.h", module.header).unwrap();
std::fs::write("sum.c", module.implementation).unwrap();
std::fs::write("sum.o", cert.object).unwrap();
```

## v2 certificates and proof boundary

```sh
cargo build -p heather-k1-cli
target/debug/heather-k1 build --owned sum --obj sum.o --emit-c sum.c --cert sum.cert
target/debug/heather-k1 verify-cert --cert sum.cert --obj sum.o --emit-c sum.c --json
target/debug/heather-k1 replay sum.cert.k1w
```

The CLI also accepts `sum_u64` and `copy_u64` as aliases. Their canonical
symbols remain `owned_sum` and `owned_copy_slice`. The v2 manifest requires
the adjacent `<cert>.k1w`. Rebuild old v1 files in a fresh location.
Verification regenerates the canonical record, including SHA-256 of
the wire, C, hot text and whole ELF. It requires exact equality of the
manifest, C, **every object byte** and proof, then checks the supplied wire
with `heather_k1::wire::replay`. Only the freshly compiled object goes to
GNU objcopy and nm. Equality of whole objects binds the on-disk text,
relocations, cold trap and symbol table too. Replaying a wire alone checks
its declarations. It cannot authenticate an object or choose the intended
theorem. The certificate carries no signature or assertion of provenance.

**15 exports have K1 flat-loop equivalence theorems. None has a full ISA
or C abstract-machine correctness proof.** Reverse has a replayed source
definition and artifact checks only. There is no separate IR-only tier.
The following rules describe what `coverage=flat-loop` means.

* The source and model share the List declaration and pure root 4.
  `src/reference/templates.rs` enumerates the exact hot encodings accepted
  from GCC 14.2. Unknown encodings for modeled kernels fail closed. Each
  entry separates guards, loop and exits. Rust fixes the instruction
  boundaries, addressing modes and register routing. `model.rs` splits
  selected opcode or immediate bytes into nibbles and packs all remaining
  bytes and the exact length. A K1 identity proof against the fixed
  encoding is required to instantiate the step. The wire contains both
  the image and the rule. No digest is used as an equality axiom.
* K1 interprets selected data opcodes for MOV, ADD, IMUL and unsigned
  CMOV within that domain. Search uses the back-edge condition. Count
  uses the CMP immediate and the carry rule for ADC. Separate K1
  equalities check that the short backward displacement plus block size
  is 256 and that the scaled cursor increment or decrement is eight
  bytes. These equalities do not derive the control-flow graph.
* A cursor is a remaining list of accessible words. Each iteration
  consumes a cons cell. Nil takes the empty exit. Stores construct a
  complete output list in order. The reverse sum visits the tail first.
  The two-stream lemma proves that if the other cursor has length
  succ n, its tail has length n. Paired loads use totalized head/tail
  functions outside the same-length domain. Copy traverses src, so its
  count is len(src), equal to len(dst) under the ABI contract.
* The final declaration is an identity theorem quantified over arbitrary
  lists and words. Map induction transports the recursive equality
  through increment and store, proving both the count and output.
  Dot and count prove a generalized forward-accumulator invariant by
  induction and specialize it to zero. Dot proves associativity of
  addition. Sum, search, comparison and AXPY reduce to the source by
  conversion. Search models the relative index as successful advances.
  AXPY pairs the unchanged destination length with the store trace.
  Sum additionally has the suffix-bound induction described below.
  All files reject explicit axioms and contain no proof placeholders.
* Words are represented by naturals. For wrapping arithmetic the theorem
  equates mathematical representatives. The low-64-bit interpretation,
  including that truncation commutes with addition and multiplication,
  is external. For sum the total must fit. No proof here connects
  bit-vector flags, pointer arithmetic or actual byte-addressed memory
  to the list cursor. The model assumes the System V argument mapping,
  correct guard, exit, trap and relocation behavior, the routing and
  instruction meanings above, valid aligned spans, no address wrap,
  equal paired lengths and exclusive mutable storage. Under these
  assumptions each modeled access has a cell. K1 does not prove C
  provenance, absence of C undefined behavior, linking, or a hardware
  frame property. The Rust ownership checker, object extraction,
  template interpretation and mapping to the actual ISA remain review
  boundaries. Reverse's two-ended swaps fall outside this cursor model.

## HY measurements

AMD EPYC 9V74, GCC Debian 14.2.0-19, rustc 1.100.1, shared host.
The benchmark builds separate owned and hand objects, checks empty
`nm -u` on every owned object, links each to a C caller and checks
return values and buffers. Both C implementations use
`-std=c99 -O2 -fno-unroll-loops -falign-functions=64 -ffreestanding -fno-builtin -Wall -Wextra -Werror`.
Unrolling is disabled to keep one cell per loop. Reverse now spells
the mirror as `n - i - 1`. The previous mismatch was in address setup.

Results at 16,384 elements are medians of five batches, 33,554,432
elements per native batch. Throughput counts 8n logical bytes, regardless
of streams. Inputs are ones ending in zero, so searches traverse the
whole span. Scalar factors are one, clamp bounds are 1 and 2. Timing
noise can differ even for identical machine code. Replay is the median
of 11 release calls to `replay_wire` including canonical byte comparison,
decoding, axiom scan and kernel replay. Nodes count the complete wire DAG.
The theorem column gives the final checked environment index. All rows
have zero axioms. Hot bytes exclude the additional two-byte cold UD2.

| Kernel | Theorem | Nodes | Replay ns | Hot bytes owned / C | Identical | Owned ns / GB/s | C ns / GB/s |
|---|---:|---:|---:|---:|---|---:|---:|
| memcmp_u64 | 18 | 342 | 660830 | 160 / 160 | yes | 6502.17 / 20.15821 | 7394.21 / 17.72630 |
| dot_product | 21 | 497 | 1788962 | 171 / 171 | yes | 5710.84 / 22.95146 | 6867.65 / 19.08543 |
| floor_inplace | 13 | 347 | 1946771 | 88 / 88 | yes | 5380.35 / 24.36125 | 5159.63 / 25.40338 |
| cap_inplace | 13 | 346 | 2052112 | 88 / 88 | yes | 5479.77 / 23.91927 | 5527.35 / 23.71335 |
| zero_u64 | 13 | 300 | 975685 | 65 / 65 | yes | 7033.18 / 18.63623 | 7220.22 / 18.15345 |
| square_inplace | 13 | 337 | 1535121 | 85 / 85 | yes | 4761.14 / 27.52952 | 4665.81 / 28.09202 |
| scale_inplace | 13 | 344 | 1787753 | 85 / 85 | yes | 5623.17 / 23.30929 | 5134.07 / 25.52984 |
| clamp_inplace | 13 | 373 | 3029560 | 95 / 95 | yes | 11007.16 / 11.90788 | 12007.72 / 10.91564 |
| axpy_inplace | 18 | 380 | 1118962 | 166 / 166 | yes | 6688.02 / 19.59802 | 6698.69 / 19.56682 |
| reverse_inplace | — | 29 | 34652 | 93 / 93 | yes | 6100.77 / 21.48449 | 6076.04 / 21.57193 |
| copy_slice | 16 | 396 | 1349210 | 161 / 161 | yes | 5712.49 / 22.94483 | 6585.53 / 19.90302 |
| add_inplace | 13 | 304 | 1040612 | 61 / 61 | yes | 6260.68 / 20.93573 | 6580.66 / 19.91775 |
| fill_u64 | 13 | 304 | 1115636 | 61 / 61 | yes | 4737.46 / 27.66713 | 4924.63 / 26.61563 |
| find_zero | 12 | 227 | 392844 | 89 / 89 | yes | 5383.32 / 24.34782 | 7102.96 / 18.45315 |
| count_zero | 15 | 329 | 767045 | 82 / 82 | yes | 5645.75 / 23.21603 | 6074.35 / 21.57794 |
| sum | 21 | 391 | 748201 | 68 / 68 | yes | 10454.05 / 12.53792 | 9865.48 / 13.28592 |

## Contract and evidence

* `OwnedIr::emit` checks the body and emits a header and implementation.
  The scalar accumulator starts at zero. Add and multiply wrap modulo 2^64.
  Checked addition traps on carry. Loops traverse a slice forward or backward.
  A conditional return leaves the function immediately.
* Each slice occupies a pointer and a length in elements. Shared pointers are
  const, exclusive pointers are writable and restricted. The caller supplies
  aligned, accessible spans with exclusive mutable storage. Null is allowed
  for length zero. The generated extent checks follow k1-codegen.
* Use `check_call` with the same allocation ID for all views of a place.
  Shared loans can overlap. An exclusive loan conflicts with every other
  simultaneous loan of that place. Moves consume the source, and this subset
  rejects moves inside loops. There are no subrange proofs or escaping loans.
  Foreign C callers must respect the contract themselves.
* A loop witness applies only to the innermost index and its own slice.
  SameLength also allows a second slice with an explicit proof witness.
  Other accesses require an erased premise matching both parameter IDs.
  `Bound` means index < length. Its truth is a caller obligation. Passing
  an invalid index to such an unchecked C export can cause undefined behavior.
  The two-array copy fixture exercises both premises and checks the frame.
* The original three scalar exports pair fixed IR with axiom-free K1 definitions.
  `owned_sum(xs,n,seed)` adds the seed and every element. The erased
  precondition requires a total fitting u64. `owned_count_zero(xs,n)` counts
  zeros. `owned_find_zero(xs,n)` returns the first zero index or n on a miss.
  The seeded form lets strict K1 test overflow without iterating MAX times.
  Tests use kernel reduction for large zero-test inputs, a wide K1 result
  for the wrapping case and strict evaluation for checked overflow and
  composition across two arrays.
* The sum loop starts with the seed at i = n. At the loop head the accumulator
  equals the seeded sum of xs[i..]. Decrementing a positive i adds exactly
  the next head to that suffix. The remaining count drops by one. The
  empty and cons equations and length decrease are checked by K1 conversion.
  The bound uses the Church order on naturals, quantified over successor-closed
  predicates. K1 induction derives a squashed bound for every suffix from the
  squashed total bound. Consequently every mathematical addition fits and
  the carry trap is unreachable under the premise.
* `CompileCert` records the symbol, inferred ABI, root, complete wire prefix,
  erased premises, sum proof IDs, exact C implementation and exact ELF bytes.
  It records SHA-256 of the wire, C and entire object, including cold code
  and metadata. Compilation requires empty `nm -u` output. Use
  `verify_cert(&cert, &c_bytes, &object_bytes)` for files read back from disk.
  `verify` rebuilds and replays the fixed definitions, recompiles with the
  local GCC and compares the entire record. Compiler changes may invalidate
  the record. Tests reject changed object bytes, wire data and premises.

## Mutable exports

Each function in this table takes an exclusive destination pointer and element count first,
updates its contents and returns the count. The inferred K1 result is a
List Nat. The certificate records this source ABI separately from the native
u64 result, plus all parameter modes. Verification replays the definitions
and checks the entire record against the fixed kernel table.

| Native symbol | Remaining arguments | Pure result |
|---|---|---|
| `owned_fill_u64` | word v | map (constant v) over dst |
| `owned_add_inplace` | word v | map (+ v) over dst, projected modulo 2^64 |
| `owned_copy_slice` | shared src, src count | src |
| `owned_zero_u64` | none | clear all words |
| `owned_square_inplace` | none | square each word modulo 2^64 |
| `owned_scale_inplace` | word a | multiply by a modulo 2^64 |
| `owned_floor_inplace` | word lo | map max(x,lo) |
| `owned_cap_inplace` | word hi | map min(x,hi) |
| `owned_reverse_inplace` | none | reverse dst |

For copy, the ordered SameLength premise transfers the innermost destination
loop bound to the source. Generated C checks equality before touching either
span. The two allocations must be distinct. For reverse, FirstHalf visits
i < floor(n/2), so n−1−i is in range and strictly above i. A scalar temporary
preserves the old left word. The center stays untouched. The pure reverse
fold builds a function taking an accumulator list.

K1 addition is mathematical. The small-input oracle reduces to a wide value
before taking its low word, including when MAX + 2 yields 1. Unary reduction
has a fuel cap. Strict and boxed timing inputs stay in range. Tests compare
whole destinations, original sources and guard words, check the length trap,
and inspect undefined symbols with `nm -u`. The native kernels use no allocator,
libc calls, boxes or GC. K1 reference evaluation runs separately on the host.

## Multi-argument exports

| Native symbol | Arguments in ABI order | Result |
|---|---|---|
| `owned_dot_product` | a, n, b, m | Sum of pairwise products modulo 2^64 |
| `owned_axpy_inplace` | a, x, n, y, m | Store a*x+y modulo 2^64 in y and return m |
| `owned_memcmp_u64` | a, n, b, m | Return immediately at the first unequal index, otherwise n |
| `owned_clamp_inplace` | x, n, lo, hi | Store min(max(x,lo),hi) using selects and return n |

The first three require n = m. Their replayed declaration 5 computes
length and declaration 6 binds a squashed equality of the lengths before
calling executable declaration 4. The native entry checks the lengths
before the loop. Its second slice access needs a matching SameLength
witness. AXPY requires distinct allocations for x and y. Clamp returns
hi in every lane if lo exceeds hi.

Use `reduce_pair(a,b)` for dot and memcmp, `transform_words(y,a,x)` for
AXPY and `transform_words(x,lo,&[hi])` for clamp. Pure K1 uses natural
arithmetic with low-word projection at the boundary. The tests exercise
MAX + 1 in dot and MAX + 2 in AXPY through K1. They check multiplication
overflow directly in C because repeated unary addition of MAX exceeds
the practical reduction budget.

## Historical count_zero alignment experiment

GP reported 9735.48 vs 5802.78 ns at 16384 on EPYC. On this Xeon the
unchanged baseline also showed a gap (14896.06 vs 7601.48 ns unpinned).
`objdump -d owned.o hand.o` showed identical instructions in both objects,
82 hot bytes and a two-byte cold ud2. The loop at function offset 0x40 is

```asm
40: 48 83 3f 01    cmpq $1,(%rdi)
44: 48 83 d0 00    adc  $0,%rax
48: 48 83 c7 08    add  $8,%rdi
4c: 48 39 fa       cmp  %rdi,%rdx
4f: 75 ef          jne  40
```

There is no branch on data. Both use the same carry chain and loop branch.
In the old linked driver, calls at 0x1227 and 0x127d reached hand at
0x1550 and owned at 0x15b0 respectively. The owned loop began at 0x15f0,
so its jne spanned 0x15ff–0x1600. With CPU 2 pinned, swapping just the
two objects on the link line reversed the slowdown (owned/hand went from
28068.75/16082.10 to 16838.11/29690.50 ns). The mode rotation and data
were unchanged.

To vary placement independently, insert an assembly object containing
`.text`, `.balign 64` and 0/16/32/48 bytes of NOP padding between the
original main and hand objects. Link hand, owned and boxed in that order
and run `taskset -c 2 ./bench 16384 1` with the GP driver.

| Padding | Owned loop | Hand loop | Owned ns | Hand ns |
|---:|---:|---:|---:|---:|
| 0 | 0x1620 | 0x15c0 | 7209.79 | 7060.67 |
| 16 | 0x1630 | 0x15d0 | 13751.88 | 6630.00 |
| 32 | 0x1640 | 0x15e0 | 6609.33 | 7156.26 |
| 48 | 0x1650 | 0x15f0 | 7589.86 | 13381.39 |

The penalty followed offset 48 modulo 64, whichever function occupied it.
Raising both original .text section alignments to 64 with objcopy gave
7578.48/7234.07 ns. We now compile with `-falign-functions=64` so both
loops start on a 64-byte boundary. This can add padding between functions.
The experiment isolates code placement on this host. It cannot distinguish
specific CPU front-end mechanisms or establish the original EPYC addresses
without the historical executable.

## Historical Phase 3 run (before v2)

Intel Xeon Platinum 8573C, rustc 1.100.1 (20ddd0171 2026-11-25), GCC
(Debian 14.2.0-19) 14.2.0. The release command above ran without CPU
pinning on a shared host. GCC compiled each C object separately with
`-std=c99 -O2 -falign-functions=64 -ffreestanding -fno-builtin -Wall -Wextra -Werror`.
Driver and link used `-std=c99 -O2` without LTO.

Cells give **ns/call / effective GB/s**, counting 8n logical bytes per call
for every kernel. This excludes additional streams and boxing traffic.
Values are medians of five batches. C rotates modes and warms up once per
batch. Each native batch processes 33,554,432 elements. Boxed batches use
262,144 elements, reduced to 4,096 for the three paired-list folds.
Strict K1 warms up once per size and uses 65,536 elements per batch,
or max(1,8192/n) calls for clamp. Strict includes building and checking
lists. Replay, erasure, compilation and linking are outside timing.

Inputs contain n−1 ones then zero. Both streams match for dot, AXPY and
memcmp, so memcmp reads the full input. Sum starts at 0, fill/add/AXPY
use 1, clamp uses [1,2] and copy starts with a zero destination. Native
calls reuse their destination after warmup. Boxed calls reset the arena
and read original inputs. C checks returns and faults every call, then
checks all output and source words after each batch.

The strict interpreter reaches its 128-frame depth limit for reverse at
the two larger sizes and for all three paired folds at 64. Paired folds
project the second list's head and tail with eliminators at each step,
giving quadratic work under eager evaluation. We skip their strict and
boxed runs above 64. All native sizes run against independent hand C.

All 33 native cases agreed with hand C and all completed reference paths
agreed. The .text bytes matched for 10 of 11 kernels, including all four
new kernels. For reverse, objdump showed different address setup before
the byte-identical swap loop at offset 0x40. Both objects have 95 code bytes.

| Kernel | Elements | Strict K1 | Boxed K1 C99 | Owned | Hand C |
|---|---:|---:|---:|---:|---:|
| memcmp_u64 | 64 | DepthLimit | 237148.83 / 0.00216 | 35.65 / 14.36275 | 30.33 / 16.88131 |
| memcmp_u64 | 1024 | skipped | skipped | 463.52 / 17.67348 | 585.55 / 13.99018 |
| memcmp_u64 | 16384 | skipped | skipped | 20791.71 / 6.30405 | 17080.58 / 7.67374 |
| dot_product | 64 | DepthLimit | 561811.75 / 0.00091 | 72.52 / 7.06032 | 64.30 / 7.96282 |
| dot_product | 1024 | skipped | skipped | 1342.96 / 6.09997 | 1298.80 / 6.30734 |
| dot_product | 16384 | skipped | skipped | 18070.45 / 7.25339 | 20707.46 / 6.32970 |
| clamp_inplace | 64 | 1257041.88 / 0.00041 | 51056.25 / 0.01003 | 79.57 / 6.43465 | 85.02 / 6.02201 |
| clamp_inplace | 1024 | 19485940.88 / 0.00042 | 754009.89 / 0.01086 | 851.30 / 9.62292 | 935.50 / 8.75685 |
| clamp_inplace | 16384 | 295498790.00 / 0.00044 | 12694582.94 / 0.01033 | 13500.13 / 9.70894 | 16764.34 / 7.81850 |
| axpy_inplace | 64 | DepthLimit | 294439.77 / 0.00174 | 59.82 / 8.55942 | 60.59 / 8.45039 |
| axpy_inplace | 1024 | skipped | skipped | 549.01 / 14.92137 | 653.68 / 12.53210 |
| axpy_inplace | 16384 | skipped | skipped | 9802.05 / 13.37190 | 9744.74 / 13.45054 |
| reverse_inplace | 64 | 121634.11 / 0.00421 | 7598.78 / 0.06738 | 53.39 / 9.58898 | 46.87 / 10.92279 |
| reverse_inplace | 1024 | DepthLimit | 178769.61 / 0.04582 | 956.61 / 8.56357 | 988.31 / 8.28892 |
| reverse_inplace | 16384 | DepthLimit | 3071295.44 / 0.04268 | 14819.23 / 8.84472 | 17330.83 / 7.56294 |
| copy_slice | 64 | 32242.23 / 0.01588 | 2221.12 / 0.23051 | 79.68 / 6.42565 | 79.63 / 6.42970 |
| copy_slice | 1024 | 720094.34 / 0.01138 | 39743.74 / 0.20612 | 869.46 / 9.42199 | 979.68 / 8.36195 |
| copy_slice | 16384 | 11477395.00 / 0.01142 | 588765.62 / 0.22262 | 8310.60 / 15.77166 | 10201.11 / 12.84880 |
| add_inplace | 64 | 153860.12 / 0.00333 | 8761.39 / 0.05844 | 24.95 / 20.51947 | 24.95 / 20.51764 |
| add_inplace | 1024 | 2445881.31 / 0.00335 | 103081.43 / 0.07947 | 314.33 / 26.06176 | 398.66 / 20.54866 |
| add_inplace | 16384 | 35788192.50 / 0.00366 | 2025949.75 / 0.06470 | 6767.41 / 19.36812 | 5954.89 / 22.01083 |
| fill_u64 | 64 | 85553.04 / 0.00598 | 6215.62 / 0.08237 | 28.05 / 18.25086 | 23.84 / 21.47904 |
| fill_u64 | 1024 | 1836362.45 / 0.00446 | 83243.84 / 0.09841 | 283.97 / 28.84827 | 297.93 / 27.49645 |
| fill_u64 | 16384 | 25467958.75 / 0.00515 | 1667430.75 / 0.07861 | 5356.62 / 24.46916 | 5198.45 / 25.21366 |
| find_zero | 64 | 144031.21 / 0.00355 | 7122.71 / 0.07188 | 39.25 / 13.04615 | 42.35 / 12.08942 |
| find_zero | 1024 | 2241211.88 / 0.00366 | 119445.67 / 0.06858 | 463.52 / 17.67363 | 539.87 / 15.17407 |
| find_zero | 16384 | 28200481.00 / 0.00465 | 2854292.19 / 0.04592 | 11523.12 / 11.37470 | 9721.64 / 13.48250 |
| count_zero | 64 | 147903.20 / 0.00346 | 9616.49 / 0.05324 | 40.56 / 12.62259 | 33.92 / 15.09310 |
| count_zero | 1024 | 1824558.09 / 0.00449 | 158117.04 / 0.05181 | 636.40 / 12.87240 | 659.00 / 12.43089 |
| count_zero | 16384 | 30615962.50 / 0.00428 | 3075710.06 / 0.04262 | 10745.44 / 12.19792 | 9491.10 / 13.80999 |
| sum | 64 | 140963.26 / 0.00363 | 5434.00 / 0.09422 | 68.06 / 7.52264 | 59.51 / 8.60390 |
| sum | 1024 | 2185027.03 / 0.00375 | 123378.26 / 0.06640 | 1109.97 / 7.38036 | 1092.51 / 7.49831 |
| sum | 16384 | 34815251.50 / 0.00376 | 1720632.56 / 0.07618 | 15863.91 / 8.26228 | 14695.07 / 8.91945 |

Code sizes in bytes sum all .text* sections including cold traps via
`size -A`. The separate byte comparison uses `objcopy -j .text`.

| Kernel | Boxed | Owned | Hand C |
|---|---:|---:|---:|
| memcmp_u64 | 10179 | 162 | 162 |
| dot_product | 8195 | 173 | 173 |
| clamp_inplace | 14068 | 97 | 97 |
| axpy_inplace | 9004 | 168 | 168 |
| reverse_inplace | 4105 | 95 | 95 |
| copy_slice | 1788 | 163 | 163 |
| add_inplace | 4236 | 100 | 100 |
| fill_u64 | 3532 | 100 | 100 |
| find_zero | 3635 | 91 | 91 |
| count_zero | 3763 | 84 | 84 |
| sum | 3830 | 70 | 70 |
