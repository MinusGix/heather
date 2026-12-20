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

Native tests skip when GCC is unavailable. The benchmark requires GCC,
`/dev/stdout`, `/proc/cpuinfo` and `size`. To save a standalone export, use

```rust
use heather_k1_owned::Kernel;

let (module, cert) = Kernel::Sum.compile().unwrap();
cert.verify().unwrap();
std::fs::write("sum.h", module.header).unwrap();
std::fs::write("sum.c", module.implementation).unwrap();
std::fs::write("sum.o", cert.object).unwrap();
```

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
* The three scalar exports pair fixed IR with axiom-free K1 definitions.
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
  FNV-1a fingerprint, erased premises, sum proof IDs and exact ELF bytes.
  `verify` rebuilds and replays the fixed definitions, recompiles with the
  local GCC and compares the entire record. Compiler changes may invalidate
  the record. Tests reject changed object bytes, wire data and premises.
  The mapping from K1 to these IR bodies and GCC's machine code remain
  trusted. This record supplies source proofs and reproducibility checks.
  The design's full machine-level EndToEnd theorem remains open.

## Mutable exports

Each function takes an exclusive destination pointer and element count first,
updates its contents and returns the count. The inferred K1 result is a
List Nat. The certificate records this source ABI separately from the native
u64 result, plus all parameter modes. Verification replays the definitions
and checks the entire record against the fixed kernel table.

| Native symbol | Remaining arguments | Pure result |
|---|---|---|
| `owned_fill_u64` | word v | map (constant v) over dst |
| `owned_add_inplace` | word v | map (+ v) over dst, projected modulo 2^64 |
| `owned_copy_slice` | shared src, src count | src |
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

## Why count_zero slowed down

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

## Measured run

Intel Xeon Platinum 8573C, rustc 1.100.1 (20ddd0171 2026-11-25), GCC
(Debian 14.2.0-19) 14.2.0. Run the release command above prefixed with
`taskset -c 2` for the same affinity. The workspace release profile builds
the Rust harness. GCC compiles all three C objects separately with
`-std=c99 -O2 -falign-functions=64 -ffreestanding -fno-builtin -Wall -Wextra -Werror`.
Driver and link use `-std=c99 -O2` without LTO.

Medians of five batches, one strict warmup per size and one C warmup
per batch, rotating the three C paths. Batches process 65536 logical
elements for strict, 262144 for boxed and 33554432 for each native path.
Inputs are n−1 ones then zero, sum seed 0, fill/add scalar 1 and a zeroed
copy destination. Native batches reuse their destination after warmup,
so add accumulates and reverse alternates. Boxed calls read the original
input and write a separate output using a reset arena. Every C call checks
the result and fault flag. Each batch checks every output and source word
outside timing. Strict includes list construction and result traversal.
Replay, erasure, compilation and linking are outside timing.

100% agreement across completed paths. Strict reverse exceeds the
interpreter's 128-frame limit applying the accumulated closures at the two
larger sizes. Those timings are unavailable. Boxed reverse completed both.
Cells give **ns/call / effective GB/s** using 8n logical bytes per call,
excluding additional read/write and boxing traffic. Shared host load varies.

| Kernel | Elements | Strict K1 | Boxed K1 C99 | Owned | Hand C |
|---|---:|---:|---:|---:|---:|
| reverse_inplace | 64 | 94775.47 / 0.00540 | 5213.68 / 0.09820 | 29.28 / 17.48682 | 30.04 / 17.04330 |
| reverse_inplace | 1024 | DepthLimit | 101682.39 / 0.08056 | 463.57 / 17.67167 | 497.99 / 16.45025 |
| reverse_inplace | 16384 | DepthLimit | 1667955.00 / 0.07858 | 9515.01 / 13.77528 | 6346.90 / 20.65135 |
| copy_slice | 64 | 43241.18 / 0.01184 | 794.42 / 0.64449 | 30.17 / 16.97120 | 35.67 / 14.35437 |
| copy_slice | 1024 | 574995.38 / 0.01425 | 25245.19 / 0.32450 | 490.02 / 16.71764 | 465.10 / 17.61357 |
| copy_slice | 16384 | 10050369.00 / 0.01304 | 418926.56 / 0.31288 | 6666.78 / 19.66048 | 7030.08 / 18.64446 |
| add_inplace | 64 | 135879.92 / 0.00377 | 5023.38 / 0.10192 | 17.90 / 28.59686 | 20.01 / 25.58932 |
| add_inplace | 1024 | 2012299.66 / 0.00407 | 94270.06 / 0.08690 | 223.04 / 36.72887 | 264.68 / 30.95070 |
| add_inplace | 16384 | 34291668.00 / 0.00382 | 1811360.25 / 0.07236 | 6128.47 / 21.38738 | 5327.56 / 24.60264 |
| fill_u64 | 64 | 82972.14 / 0.00617 | 3898.37 / 0.13134 | 14.76 / 34.69082 | 14.47 / 35.39404 |
| fill_u64 | 1024 | 1319076.95 / 0.00621 | 77215.51 / 0.10609 | 225.88 / 36.26703 | 194.47 / 42.12407 |
| fill_u64 | 16384 | 22304691.50 / 0.00588 | 1437159.12 / 0.09120 | 4211.76 / 31.12048 | 4995.73 / 26.23681 |
| find_zero | 64 | 98606.76 / 0.00519 | 6553.72 / 0.07812 | 32.14 / 15.93079 | 29.21 / 17.52967 |
| find_zero | 1024 | 1883355.61 / 0.00435 | 114337.59 / 0.07165 | 439.54 / 18.63754 | 446.79 / 18.33513 |
| find_zero | 16384 | 29224466.00 / 0.00449 | 1747646.75 / 0.07500 | 6679.46 / 19.62314 | 7105.94 / 18.44542 |
| count_zero | 64 | 112820.49 / 0.00454 | 6729.99 / 0.07608 | 28.53 / 17.94694 | 30.48 / 16.79741 |
| count_zero | 1024 | 1614779.86 / 0.00507 | 113136.89 / 0.07241 | 442.98 / 18.49284 | 431.39 / 18.98979 |
| count_zero | 16384 | 28655894.75 / 0.00457 | 2042103.56 / 0.06418 | 7274.18 / 18.01880 | 6966.76 / 18.81392 |
| sum | 64 | 124408.91 / 0.00412 | 4900.22 / 0.10449 | 60.74 / 8.42900 | 58.88 / 8.69564 |
| sum | 1024 | 2041425.69 / 0.00401 | 92293.21 / 0.08876 | 908.91 / 9.01300 | 932.14 / 8.78834 |
| sum | 16384 | 33197099.75 / 0.00395 | 1604984.88 / 0.08167 | 13554.64 / 9.66990 | 14423.99 / 9.08708 |

Each entry below gives **.text* bytes / GNU size dec bytes**. The first
sums all code sections including cold traps via `size -A`. The second sums
GNU size's text, data and bss columns including read-only metadata.
Strict K1 has no separate per-kernel object.

| Kernel | Boxed | Owned | Hand C |
|---|---:|---:|---:|
| reverse_inplace | 4105 / 4649 | 95 / 159 | 95 / 159 |
| copy_slice | 1788 / 1980 | 163 / 227 | 163 / 227 |
| add_inplace | 4236 / 4844 | 100 / 164 | 100 / 164 |
| fill_u64 | 3532 / 3996 | 100 / 164 | 100 / 164 |
| find_zero | 3635 / 4147 | 91 / 155 | 91 / 155 |
| count_zero | 3763 / 4307 | 84 / 148 | 84 / 148 |
| sum | 3830 / 4398 | 70 / 134 | 70 / 134 |
