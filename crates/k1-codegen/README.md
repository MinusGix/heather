# Running the K1 self-checker in a static ELF

On x86-64 Linux with GCC and binutils, run

```sh
K1_KEEP_ELF=1 cargo test -p heather-k1-codegen --test selfcheck_elf full_replay -- --nocapture
```

The test prints the temporary directory containing the generated C99,
header, standalone ELF and three wire inputs. Add `K1_SANITIZE=1` without
a virtual memory limit to also run a hosted ASan and UBSan build on the
current checker. The sanitizer needs address space for its shadow mapping.

In the retained directory, run `./standalone < current.k1w > report`.
Exit 0 accepts, 1 rejects and higher codes indicate a fault. The caller
reads fewer than 256 KiB and provides 128 MiB of scratch space. Inspect
the six little-endian words with `od -An -tu8 report`. In order they give
the verdict, total allocations excluding copies, peak occupied cells in
one semispace, largest live graph at collection, collection count and
peak RSS in KiB. Each cell is 16 bytes.

## Execution model

`emit_lazy_bytes` checks the List<Nat> → Nat signature and uses the same
audited erasure as the strict backend. Generated C functions build graph
nodes for the selected bodies. Forcing an application or fold updates
the shared node. A loop keeps pending demands on the heap and copies
reachable cells between two halves of the caller's buffer. There is no
external runtime or per-declaration reset. The K1 decoder owns all wire
limits and proof checking.

This API supports direct recursive fields and Nat iteration. Unsupported
IR such as corecursion fails at emission. Only demanded arithmetic is
checked for overflow. Use the strict ABI when unused arguments must be
evaluated too. Heap exhaustion is inconclusive. The caller must bound
execution time separately for untrusted inputs.

At `8b2f1bfb7`, the current 208 declarations encode to 11,932 nodes.
The earlier 11,750-node version came from `3a00353db`. The regression
test regenerates the current wire from source and also reads the frozen
196-declaration `ff.k1w`. It replaces only the final proof in the negative
case and checks all three verdicts against native wire replay.

## Strict C99 decreases benchmark

Run `cargo run --release -p heather-k1-codegen --example decreases_bench`
on Linux with GCC, GNU size and prlimit. The strict backend loops over
self calls in result position, counting pending successors and checking
the final sum. Calls in match tests still consume depth. The strict Rust
interpreter retains its frame limit.

Intel Xeon Platinum 8573C, rustc 1.100.1 (20ddd0171), GCC 14.2.0
`-std=c99 -O2`. The driver links separately without LTO. Each stock call
runs the unmodified closed application with a fresh one-slot arena and
the default 128 frames. GCC simplifies both hand-written loops to
constant-time code. Stock timings include arena setup and result checks.

One warmup batch, then median of five process CPU times in ns/call.
Stock halve uses max(2000, 100000000/n) calls per batch, all others use
2 million. B is function object `.text` excluding the driver. KiB is
process peak RSS (Linux VmHWM). All calls matched floor(n/2) or zero
under a 64 KiB stack limit.

| Function | n | Stock ns | B | KiB | Hand ns | B | KiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| halve | 100 | 45.83 | 391 | 648 | 2.01 | 27 | 644 |
| halve | 1000 | 259.17 | 391 | 648 | 1.65 | 27 | 644 |
| halve | 10000 | 2365.68 | 391 | 644 | 1.40 | 27 | 644 |
| halve | 100000 | 27086.28 | 391 | 648 | 1.44 | 27 | 644 |
| countdown | 100 | 14.90 | 275 | 648 | 1.88 | 3 | 648 |
| countdown | 1000 | 24.12 | 275 | 648 | 1.34 | 3 | 644 |
| countdown | 10000 | 15.42 | 275 | 644 | 1.29 | 3 | 648 |
| countdown | 100000 | 14.26 | 275 | 644 | 1.35 | 3 | 644 |
