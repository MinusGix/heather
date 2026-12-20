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
