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

## Strict C99 tail calls and residual successors

`erase_decls` recognizes checked unfolding equations for functions with one
or more Nat parameters and a Nat result. The measure can be any one of
those parameters. The matcher checks the Acc minor, the equation and the
callback argument order. The declaration replay and dependency audit
include the opaque proof. A nearby reflexivity theorem is insufficient.

The step supports literals, locals, successors, generalized Nat matches
and saturated callbacks on a strict predecessor of the measured argument.
For example, `swap(a, n, b)` can recur as `swap(b, k, a)` when `n = Succ(k)`.
Each recursive argument is evaluated against the old environment before
any slot is updated. Curried entry calls consume one arena slot per argument.
The saturated loop copies these arguments into private slots once, so
partial applications can be reused. Stack and arena use are independent
of iteration count for tail calls in this fragment.

The loop counts pending `Succ` constructors and checks both the counter
and the final addition for overflow. Calls in match tests or argument
expressions still consume frames. The default limit is 128, including in
the strict Rust interpreter. Arbitrary arithmetic measures and modulo-based
GCD are outside this structural fragment. Lists use the existing fold and
closure loops, with arena space proportional to input length.

### Release benchmark

Run `cargo run --release -p heather-k1-codegen --example decreases_bench`
on Linux with GCC, GNU size and prlimit. Intel Xeon Platinum 8573C,
rustc 1.100.1 (20ddd0171), GCC 14.2.0, `-std=c99 -O2`. Driver and function
are compiled separately without LTO. Each executable runs under
`prlimit --stack=65536`. The table reports the median process CPU time
per call across five batches after one warmup batch. B is the function
object’s `.text` size excluding the driver. KiB is process peak RSS
from Linux `VmHWM`.

Every call checks the result inside the timed loop. Stock scalar calls use
unmodified closed applications with a fresh arena sized to their arity.
`halve` computes floor(n/2), `countdown` returns zero, `sum_acc(n, 7)`
returns n + 7, and `residual(n, 7)` increments the accumulator and wraps
each call in two successors, returning 3n + 7. GCC simplifies the hand
scalar loops to constant time. Stock scalar batches use
max(2,000, 100,000,000/n) calls except for countdown. Countdown and all
hand scalar batches use 2,000,000 calls.

`rev_acc` reverses [0, …, n−1] with an empty accumulator. The stock
`List<Nat>` slice export includes boxing, folding and copying into the
output array, using a static arena of 12n + 16 slots. Hand C reverses
directly into an array. Both check every output element. Batches use
500,000/n stock and 20,000,000/n hand calls. All 20 cases had 100%
output agreement.

| Function | n | Stock ns | B | KiB | Hand ns | B | KiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| halve | 100 | 58.59 | 391 | 644 | 2.19 | 27 | 648 |
| halve | 1000 | 290.40 | 391 | 644 | 2.00 | 27 | 648 |
| halve | 10000 | 2947.83 | 391 | 648 | 1.87 | 27 | 648 |
| halve | 100000 | 27230.29 | 391 | 644 | 1.69 | 27 | 644 |
| countdown | 100 | 30.10 | 317 | 644 | 1.41 | 3 | 644 |
| countdown | 1000 | 38.83 | 317 | 644 | 3.26 | 3 | 648 |
| countdown | 10000 | 41.23 | 317 | 648 | 2.55 | 3 | 644 |
| countdown | 100000 | 39.68 | 317 | 644 | 2.14 | 3 | 644 |
| sum_acc | 100 | 124.29 | 727 | 648 | 2.57 | 5 | 644 |
| sum_acc | 1000 | 418.49 | 727 | 648 | 1.61 | 5 | 648 |
| sum_acc | 10000 | 3806.77 | 727 | 648 | 1.35 | 5 | 648 |
| sum_acc | 100000 | 49574.71 | 727 | 648 | 1.92 | 5 | 648 |
| residual | 100 | 103.61 | 743 | 648 | 3.39 | 22 | 648 |
| residual | 1000 | 957.26 | 743 | 648 | 1.39 | 22 | 644 |
| residual | 10000 | 9616.70 | 743 | 648 | 1.82 | 22 | 648 |
| residual | 100000 | 85241.31 | 743 | 644 | 3.17 | 22 | 644 |
| rev_acc | 100 | 6494.25 | 4348 | 708 | 76.81 | 56 | 644 |
| rev_acc | 1000 | 70353.42 | 4348 | 1156 | 771.52 | 56 | 660 |
| rev_acc | 10000 | 1455040.26 | 4348 | 5732 | 7449.32 | 56 | 796 |
| rev_acc | 100000 | 10666152.60 | 4348 | 51436 | 120590.85 | 56 | 2208 |
