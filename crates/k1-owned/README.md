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
  Other accesses require an erased premise matching both parameter IDs.
  `Bound` means index < length. Its truth is a caller obligation. Passing
  an invalid index to such an unchecked C export can cause undefined behavior.
  The two-array copy fixture exercises both premises and checks the frame.
* The three built-in exports pair fixed IR with axiom-free K1 definitions.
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

## Measured run

AMD EPYC 9V74 80-Core Processor, rustc 1.100.1 (20ddd0171 2026-11-25),
gcc (Debian 14.2.0-19) 14.2.0. Rust used the workspace release profile.
All three C objects used `-std=c99 -O2 -ffreestanding -fno-builtin -Wall -Wextra -Werror`.
The separate timing driver used `-std=c99 -O2` without LTO.

Each cell gives **ns/call / effective GB/s**. All calls matched.

| Kernel | Elements | Strict K1 | Boxed K1 C99 | Owned | Hand C |
|---|---:|---:|---:|---:|---:|
| sum | 64 | 97674.28 / 0.00524 | 4336.12 / 0.11808 | 22.99 / 22.27522 | 24.12 / 21.22570 |
| sum | 1024 | 1544078.45 / 0.00531 | 75908.18 / 0.10792 | 331.15 / 24.73788 | 333.00 / 24.60051 |
| sum | 16384 | 25998112.62 / 0.00504 | 1059850.12 / 0.12367 | 4855.85 / 26.99258 | 4959.49 / 26.42855 |
| count_zero | 64 | 80176.57 / 0.00639 | 5821.74 / 0.08795 | 38.89 / 13.16450 | 24.76 / 20.67872 |
| count_zero | 1024 | 1308603.06 / 0.00626 | 94435.56 / 0.08675 | 642.24 / 12.75539 | 306.72 / 26.70809 |
| count_zero | 16384 | 22395476.25 / 0.00585 | 1517650.25 / 0.08637 | 9735.48 / 13.46333 | 5802.78 / 22.58778 |
| find_zero | 64 | 86355.95 / 0.00593 | 6063.94 / 0.08443 | 22.38 / 22.87948 | 26.85 / 19.06666 |
| find_zero | 1024 | 1368954.65 / 0.00598 | 102369.51 / 0.08002 | 300.45 / 27.26535 | 311.75 / 26.27723 |
| find_zero | 16384 | 22348305.38 / 0.00586 | 1720453.00 / 0.07618 | 5196.83 / 25.22152 | 5245.08 / 24.98952 |

GNU `size -A` totals in bytes for all `.text*` sections, including cold paths.
Strict K1 uses the interpreter and has no per-kernel object.

| Kernel | Boxed | Owned | Hand C |
|---|---:|---:|---:|
| sum | 3526 | 70 | 70 |
| count_zero | 3427 | 84 | 84 |
| find_zero | 3347 | 91 | 91 |

Each input contains n−1 ones followed by zero, forcing a full search.
Sum uses seed zero. Strict timing includes K1 list construction inside the
erased program. Boxed C converts the span to a list in a reset caller arena.
Owned and hand C read the same hot span with matching extent checks.
Every iteration checks its value and any arena fault. Compilation, linking,
K1 replay and erasure are outside the timer.

Values are medians of five batches after warmup, rotating the C paths.
Each batch processes 131072 logical elements for strict K1, 262144 for boxed
C and 33554432 for each native path. Effective bandwidth is 8n divided by
ns/call. It excludes boxing traffic and does not measure DRAM bandwidth.
The host was unpinned. Zero counting was slower than hand C on this run
despite matching code sizes.
