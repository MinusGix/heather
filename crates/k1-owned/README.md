# heather-k1-owned

A small first-order ownership checker and freestanding C99 emitter for Linux
x86-64 System V. Only the Rust driver, tests and benchmark harness need a host
runtime. The owned functions use scalar locals and caller memory.

## Reproduce

From the workspace root with stable Rust, GCC and GNU binutils on PATH, run

```sh
scripts/test -p heather-k1-owned -p heather-k1-cli -- --test-threads=4
cargo clippy --no-deps --all-targets -p heather-k1-owned -p heather-k1-cli -- -D warnings
cargo run --release -p heather-k1-owned --example bench
```

Native verification requires **GCC 14.2.0** (the pinned instruction templates
in `src/reference/templates.rs`), GNU nm, objcopy, sha256sum, /proc and
/dev/stdout. Newer GCC releases fail closed with `unsupported .text encoding`
when codegen differs — e.g. locally on **GCC 15.3.0**, only `sum` and
`find_zero` match byte-for-byte; the other 14 differ in alignment NOP ordering
(`count_zero`, `memcmp_u64`, `copy_slice`, `dot_product`), prologue/epilogue
register placement (`+3 B` on 9 kernels), or `reverse_inplace` (`93 → 127 B`).
A compiler-version-independent K1 x86 decoder is left for later.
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
target/debug/heather-k1 verify-cert --cert sum.cert --obj sum.o --emit-c sum.c --oracle
target/debug/heather-k1 replay sum.cert.k1w
target/debug/heather-k1 replay sum.cert.k1w --arena
```

The CLI also accepts `sum_u64` and `copy_u64` as aliases. Their canonical
symbols remain `owned_sum` and `owned_copy_slice`. The v2 manifest requires
the adjacent `<cert>.k1w`. Rebuild old v1 files in a fresh location.
Verification regenerates the canonical record, including SHA-256 of
the wire, C, hot text and whole ELF. It requires exact equality of the
manifest, C, **every object byte** and proof, then checks the supplied wire
with the CLI's existing `k1-arena` dependency, with expression interning
enabled. `--oracle` selects `heather_k1::wire::replay`. Both require zero
axioms. The standalone owned library's `compile`, `verify` and `replay_wire`
continue to use the reference checker. The CLI calls `Kernel::rebuild`
to avoid an additional full wire replay during regeneration. This still
runs the reference kernel to infer and check declarations as it builds
the proof. Only the freshly compiled object goes to
GNU objcopy and nm. Equality of whole objects binds the on-disk text,
relocations, cold trap and symbol table too. Replaying a wire alone checks
its declarations. It cannot authenticate an object or choose the intended
theorem. The certificate carries no signature or assertion of provenance.

## RIP proof boundary

All 16 exports have axiom-free K1 proofs of fetch at every instruction
boundary and exact reachability from RIP 0 through RET for arbitrary
lengths. Each certificate connects this execution to its source root 4.
Both text and JSON output from `verify-cert` report `rip-driven` for all
16 kernels. Rebuild old certificates in a fresh location.

### RIP execution

In `src/reference/model/machine/rip.rs`, the CPU consists of a byte offset,
a register file and a byte memory function. Fetch removes two nibbles per
byte of RIP from the same pinned raw stream as the block decoder. A single
decision tree for the image selects a handler. Execution takes no schedule
argument. A store updates the current memory immediately. The next load
reads that memory. A separate K1 equality at each proposed boundary checks
the fetched handler against a specialization with literal successor PCs,
for arbitrary registers and memory. The producer checks that direct branch
targets land on instruction boundaries. The tree only discriminates the
closed grammar. Full operand validation comes from the prefix checks below.
Fetching from the interior of an instruction is outside this theorem.

Fallthrough adds the encoding length. JE and JNE use ZF and JNC uses the
complement of CF. Hot displacements are relative to the end of the
instruction. Rust interprets the signed fields and K1 checks the resulting
addition or repeated predecessor against the proposed target. All actual
back edges here are conditional rel8. Synthetic tests also check backward
JMP rel8 and rel32 successor arithmetic. The only E9 in these templates
has a cold relocation. The text length marks RET and the following value
marks a cold exit. Both are absorbing. The model defines iteration by Nat
fuel and proves one-step absorption at RET.

The reachability proof quantifies over predicates on the step count and
CPU. Any predicate that holds initially and is preserved by `step` holds
at the specified count and final CPU. The proof transports each step
through the fetch equality. A wrong proposed path fails type checking.
With length zero, all kernels preserve the input memory and return zero
or the seed for sum. This takes four steps for single-buffer kernels,
six for copy and memcmp, nine for AXPY and ten for dot product.

For nonempty sum, `machine/rip/sum.rs` starts with RDI pointing to the
input, RSI equal to n and RDX holding the seed. It proves the 12 entry
instructions reach offset 48. Induction on n minus one generalizes over
the processed suffix, live flags and elapsed steps. Each iteration
decrements RSI, adds the corresponding little-endian word, passes the
assumed no-carry guard, tests RSI and takes JNE back to 48 or falls
through to RET at 67. The final state after 13 + 5n steps has unchanged
byte memory and RAX equal to root 4 applied to the collected list and seed.

For the other 15 kernels, `machine/rip/loops.rs` proves an exact final
CPU and elapsed step count against a fold of straight-line data effects.
The fold has no instruction fetch or PC input. Its base case includes
the final trip and the return instructions. Each induction step executes
one trip, including its branch, then applies the induction hypothesis.
The invariant generalizes over all registers, the current byte memory
and elapsed time. The proof checks the read and write operations as
parameters before instantiating them with the little-endian definitions.
The final application supplies a checked equality for every fetch offset,
including the offsets skipped by the successful path.

`machine/rip/counter.rs` proves that advancing the cursor by the stride
reduces the remaining distance by one trip. It derives the comparison
flag for both operand orders. Byte pointers advance by eight and element
indices by one. In the searches, the first instruction of the loop is
the data test or load. A case split on the resulting ZF either returns
immediately or advances and tests for exhaustion. Reverse splits on
the actual shifted length, so the singleton takes its own RET and each
swap commits both stores in machine order.

### From a reached CPU to the source result

For the 15 kernels using the transaction fold, the proof in
`machine/rip/loops/bridge.rs` applies a second induction to the **result
of the RIP theorem**. For any step-closed predicate P holding at entry,
it produces a time and a final register file and memory at RET satisfying
P. The same witness carries an equality between (RAX, memory) and the
snapshot result. Identity elimination along the checked snapshot theorem
then replaces that result by the source specification. The original
exact time and full CPU theorem remains available in the certificate.

* Count and dot return root 4 with unchanged memory. The searches split
  on the data comparison. After a successful comparison, the induction
  relates the absolute cursor to the relative count using
  `(i + 1) + r = i + (r + 1)`. On exhaustion the distance invariant
  identifies the length left in RAX by find-zero with the advanced cursor.
* Forward maps return the length and the entire memory obtained by
  committing the words of root 4 in order. Copy uses the destination
  pointer first at the ABI and the source pointer first in the snapshot
  lemma. AXPY checks both loads before its store.
* Reverse supplies one sequence of output pairs. Its two list views
  (without and with a center) equal root 4 on the corresponding input
  views. Committing that **same sequence** yields the reached memory.
  The zero-swap case consumes RET without entering the swap loop.

#### Preservation of future loads

`machine/rip/loops/bridge/frame.rs` represents separation of two word
addresses by a matrix of 64 byte-address equality tests, all zero.
K1 proves that reading an eight-byte word after a disjoint store gives
the original word. Substitution of the zero matrix removes all eight
conditional byte updates from each byte of the load.

The induction tracks a domain of word addresses on which the current
memory agrees with the initial snapshot. Initially it includes every
address by reflexivity. A store restricts the domain to words disjoint
from that store. Reverse restricts it twice, in instruction order.
A recursive premise on the cursors requires each load to belong to the
remaining domain. It depends only on addresses and trip count. K1 derives
the actual load equalities, including after earlier iterations. Fill and
zero require no separation premise. To limit replay cost, the induction
abstracts over read, write and the preservation lemma, then specializes
all three to their checked little-endian definitions.

### Decoded blocks and scheduled inductions retained from IB

1. **Bytes and decoding.** The producer embeds the hot section as a
   length-prefixed sequence of packed words for exact template equality,
   and as high then low nibbles in address order for decoding.
   `src/reference/model/machine.rs` generates a K1 decision tree over those
   nibbles for each block. Its leaves pair an exact instruction encoding
   with a state transformer. There is no opcode or operand tag input.
   Given raw stream `s` and a continuation with bytes `t`, the K1 prepend
   function requires an identity proof that `s` equals the selected
   encoding followed by `t`. This checks even the bytes skipped by tree
   discrimination. Rust proposes boundaries. A wrong length or operand
   fails conversion. K1 composes the transitions in stream order. Short
   stretches are checked against direct serialization with shared tails
   to stay within conversion depth. K1 also checks the backward short
   branch displacement plus block length is 256 and a scaled advance
   is eight bytes.
2. **Register and flag transitions.** The state has RAX, RCX, RDX, RSI,
   RDI, R8, R9, R10, live unsigned comparison conditions, a taken indicator
   and two address/value slots for stores. Registers are 64-bit word
   representatives in Nat. The flags include ZF, complement of CF, unsigned
   below-or-equal, and a zero/nonzero witness. CMOV may select the other
   operand on equality because both words coincide. CMP/ADC consumes
   carry for count. Search follows the data comparison and separately
   checks the index increment and length test. K1 proves the decoded
   data block equal to a faster fused transformer for **all** input
   register files and word readers. This equality is part of the final
   theorem. The Rust-generated fused expression cannot override decoding.
3. **Bytes and stores.** In `machine/bytes.rs`, memory is a total function
   from byte address to byte value. A load sums eight successive bytes
   with increasing powers of 256. Stores extract eight low bytes by
   iterated quotient and remainder and update a function at those
   addresses. Each block theorem compares cursor, branch and result or
   store log with the projected list step. For stores it also compares
   the committed byte at an arbitrary address. The two reverse writes
   occur in instruction order. The representative addresses used to
   define the list step are discharged by these symbolic address proofs.
4. **From System V arguments to root 4.** `machine/abi.rs` checks live
   register setup along the successful path and the first return path's
   RAX projection. The fixed-trip inductions start from the decoded
   setup with the designated argument registers populated. The final
   declaration bundles identity proofs using dependent pairs.
   * For ten forward maps, including copy and AXPY, `machine/maps.rs`
     proves equality of the return count and output memory function to
     the result of reading the input lists, applying root 4, and writing
     those words back. The induction generalizes over registers and
     output memory.
   * `machine/scalars.rs` threads the live sum accumulator, pointer and
     decreasing index with a generalized suffix invariant. Count and
     dot compose machine induction with their accumulator lemmas. Search
     returns the number of successful advances before a mismatch, zero
     word or exhaustion, with the input length as fuel.
   * `machine/swap.rs` proves the returned length and output memory
     equal the ordered commits for endpoint pairs gathered from the
     original bytes, starting at the base and end minus eight. The fuel
     is the modeled right shift of the length by one. The list proof in
     `model/reverse.rs` proves by induction on arbitrary outside-in pairs
     that applying the same two store projections and preserving an
     optional center gives root 4. The even and odd theorems generalize
     over a suffix and an accumulator. Relating this pair representation
     to a contiguous span of exactly the supplied length remains external.

### What still needs trust

* The closed grammar in `src/reference/templates.rs` covers the exact GCC
  encodings here. The meaning assigned to each complete encoding,
  including REX, ModR/M, SIB, scale, signed displacement and immediates,
  requires review against the Intel SDM. K1 checks application of the
  rules, with no independent proof of their fidelity to hardware.
  Additional GCC variants fail closed. Rust selects the rules, block
  splits, ABI inputs, observations and theorem statements. The wire
  checks neither ELF extraction nor that Rust serialized the same object
  in both representations. The CLI's fresh build and whole-file checks,
  the tools used for extraction, K1 replay and the source specification
  are part of the trust boundary.
* The target is Linux x86-64 System V with the specified argument
  registers. Unspecified initial registers are set to zero. RET terminates
  the model. The stack, saved return address, callee saves, dead flags,
  faults and asynchronous events are outside it. The cold UD2 trap path
  is outside hot `.text`. Relocated conditional guards assume successful
  fallthrough. SHR by 60, SETB/MOVZX and carry after address addition
  use successful extent and no-wrap assumptions.
* For mutable loops with loads, the caller must establish the address
  separation premise above. Deriving these byte inequalities from the
  C allocation and loan contracts remains external. For reverse, relating
  the two endpoint views to a contiguous span of the supplied length
  and selecting the view by parity also remain external.
* The caller supplies valid 64-bit scalar values, bytes in 0 through
  255, equal paired lengths and aligned accessible spans. A nonempty
  span needs a non-null base, `len <= PTRDIFF_MAX / 8`, and a
  representable exclusive end. Mutable spans are exclusive and do not
  overlap other inputs. Shared inputs may overlap. Null is allowed for
  zero length. Address arithmetic uses naturals with
  saturating subtraction. Valid cursor bounds, absence of wrap and
  termination of the actual instruction stream are caller/model
  obligations. No hardware frame, C provenance, aliasing, absence of C
  undefined behavior, linker or loader theorem is claimed.
* ADD and IMUL operate on mathematical representatives. The store
  function explicitly emits the low eight bytes. The relationship of
  intermediate truncation and register returns to modular arithmetic
  remains external, as does the interpretation of the byte operations
  as the ISA's little-endian words. Sum requires seed plus total to fit
  u64. The suffix-bound proof justifies the mathematical bound while
  the model assumes the corresponding carry trap is untaken.

## KF measurements

From the workspace root, run

```sh
cargo build --release -p heather-k1-cli --bin heather
cargo run --release -p heather-k1-owned --example replay -- target/release/heather
```

Each row measures one fresh release CLI process per engine with default
fuel, including process startup and file I/O. Construction is excluded.
The owned tests overlapped part of this run. The sizes cover the full wire,
including the source and existing block proofs. All 32 replays reported
zero axioms. For positive length n, i is the first zero or mismatch
index, starting at zero. The second search formula applies on exhaustion.
The counts expand the checked recurrences and include RET.

| Kernel | Steps for n > 0 | Nodes | Bytes | K1 ms | Arena ms |
|---|---|---:|---:|---:|---:|
| sum | 13 + 5n | 3378 | 35434 | 1608.861468 | 136.933252 |
| count_zero | 16 + 5n | 4374 | 45086 | 1124.532786 | 307.768904 |
| find_zero | 17 + 5i or 14 + 5n | 5445 | 55213 | 1484.228527 | 291.815570 |
| fill_u64 | 12 + 4n | 4526 | 45466 | 1083.669439 | 225.650760 |
| add_inplace | 12 + 4n | 4748 | 47760 | 1711.744923 | 280.500467 |
| copy_slice | 28 + 5n | 6706 | 67850 | 6753.449801 | 747.868815 |
| reverse_inplace | 17 + 8⌊n/2⌋ | 6816 | 70992 | 6218.265535 | 900.281985 |
| axpy_inplace | 29 + 6n | 7135 | 72527 | 7170.880220 | 977.227149 |
| clamp_inplace | 13 + 9n | 5803 | 58963 | 4341.103111 | 576.462984 |
| scale_inplace | 13 + 6n | 5250 | 53274 | 2679.278401 | 324.344530 |
| square_inplace | 13 + 6n | 5223 | 53003 | 2941.456303 | 344.615302 |
| zero_u64 | 13 + 4n | 4622 | 46522 | 1545.134800 | 340.121208 |
| cap_inplace | 13 + 7n | 5444 | 55328 | 2909.923453 | 378.662093 |
| floor_inplace | 13 + 7n | 5444 | 55328 | 3339.032836 | 382.372404 |
| dot_product | 31 + 6n | 6372 | 65792 | 4249.747629 | 1612.308331 |
| memcmp_u64 | 28 + 6i or 25 + 6n | 6995 | 71499 | 8562.936292 | 780.300951 |
| Total | | 88281 | 900037 | 57724.245524 | 8607.234705 |

The JX benchmark matched all 1,618 hot bytes against the independent
C in `examples/bench.rs` with GCC 14.2.0 and the pinned flags. In KF,
the release CLI verified all 16 rebuilt certificates with zero axioms,
`rip-driven` coverage and the sizes above. The image equality rejected
a one-bit flip at every byte position. Two induction tests bypass the pin and change
the increment register or retarget a JNE to another valid boundary.
Both fail in K1 even when the proposed fetch equalities use the altered
program. The cap test also bypasses the pin. Substituting floor in the
source conclusion fails the final composition. Substituting its CMOV
only in the fetched program fails the fold projection. Both mutations
preserve the ABI, instruction lengths and branch targets.

## Historical IH measurements

AMD EPYC 9V74, Debian GCC 14.2.0-19 and rustc 1.100.1 on a shared
host with tests and native benchmarks running concurrently. These are
medians of five fresh release CLI `replay` invocations per engine,
alternating which engine runs first. The reported time includes file
reading and wire checking. The arena uses interning. The ratio of the
sums of medians is **3.69×** (25,280.64 ms / 6,850.05 ms), below the 10×
target. These are replay timings. End-to-end `verify-cert` additionally
regenerates the proof and rebuilds the object. The new proofs are larger
and several take longer on the arena than the IB wire did on the oracle.

To repeat the independent audit, run the following from the workspace
root. The test driver uses the Python standard library and GNU binutils.

```sh
cargo build --release -p heather-k1-cli
python3 crates/k1-cli/tests/owned_release.py
```

RIP coverage in the table means an entry-to-RET proof. All rows also
have per-instruction fetch checks and scheduled refinement. GCC equality
uses the independent C in `examples/bench.rs` and the same flags as IB.
Every object has empty `nm -u`.

| Kernel | RIP calls | Wire nodes | Oracle ms | Arena ms | Speedup | Hot bytes | GCC identical | Rejected |
|---|---|---:|---:|---:|---:|---:|---|---:|
| add_inplace | empty only | 2308 | 581.02 | 166.88 | 3.48× | 61 | yes | 65/65 |
| axpy_inplace | empty only | 3936 | 2,746.88 | 771.88 | 3.56× | 166 | yes | 170/170 |
| cap_inplace | empty only | 2686 | 853.69 | 281.25 | 3.04× | 88 | yes | 92/92 |
| clamp_inplace | empty only | 2857 | 1,267.12 | 369.95 | 3.43× | 95 | yes | 99/99 |
| copy_slice | empty only | 3703 | 3,124.84 | 724.72 | 4.31× | 161 | yes | 165/165 |
| count_zero | empty only | 2647 | 775.02 | 217.63 | 3.56× | 82 | yes | 86/86 |
| dot_product | empty only | 4128 | 3,935.93 | 840.52 | 4.68× | 171 | yes | 175/175 |
| fill_u64 | empty only | 2305 | 587.91 | 201.07 | 2.92× | 61 | yes | 65/65 |
| find_zero | empty only | 2695 | 958.33 | 302.72 | 3.17× | 89 | yes | 93/93 |
| floor_inplace | empty only | 2686 | 1,250.58 | 354.59 | 3.53× | 88 | yes | 92/92 |
| memcmp_u64 | empty only | 3775 | 2,558.27 | 748.83 | 3.42× | 160 | yes | 164/164 |
| reverse_inplace | empty only | 3258 | 2,090.37 | 619.28 | 3.38× | 93 | yes | 97/97 |
| scale_inplace | empty only | 2600 | 1,002.53 | 291.53 | 3.44× | 85 | yes | 89/89 |
| square_inplace | empty only | 2575 | 1,188.54 | 324.69 | 3.66× | 85 | yes | 89/89 |
| sum | all lengths | 3168 | 1,596.43 | 353.89 | 4.51× | 68 | yes | 72/72 |
| zero_u64 | empty only | 2365 | 763.18 | 280.62 | 2.72× | 65 | yes | 69/69 |

Rejections count one low-bit flip per hot byte (1,618) and four other
changes per export (64). Both verifier modes reject a changed object,
swapped wire, corrupted wire or ill-typed final theorem. A valid swapped
wire can replay independently. The canonical identity check binds it to
the requested kernel. Both raw checkers also reject the malformed wire
and ill-typed theorem directly. The three synthetic K1 negative tests
change a branch displacement, JNE to JE and RET to NOP. They bypass
the ELF and packed-image comparisons.

The separate release CLI audit runs five negative invocations per export
(80 total), changing the first or last hot byte, substituting another
object or proof, or flipping the final proof byte.

## IB measurements (historical)

AMD EPYC 9V74, GCC Debian 14.2.0-19 and rustc 1.100.1 on a shared host.
Tests ran concurrently with this measurement. The release benchmark
takes the median of 11 calls to `replay_wire` including canonical byte
comparison, wire decoding, axiom scan and replay. Times below convert
integer nanoseconds to milliseconds. Nodes count the complete wire DAG.
The benchmark requires empty `nm -u`, exact hot-section equality with
the independent C implementation built with the same GCC flags as HY,
and successful linked caller checks. Hot bytes exclude the cold UD2.

The CLI test runs its on-disk artifact check with a regenerated record
per kernel. Each row counts one low-bit flip per hot byte, plus four
rejections for a swapped object, swapped valid wire, corrupted wire and
a well-formed wire with the final proof body replaced by zero. The last
also fails direct K1 replay. A separate decoder test bypasses both ELF
and packed-image checks for every byte of the fill loop.

Across the 16 objects the artifact checks rejected 1,618 byte flips and
64 other changes. A separate release CLI run built, verified and replayed
each export. Each invocation of `verify-cert` regenerated the canonical
certificate. It rejected all 80 negative cases in that run, five per
export (two hot-byte changes, another export's object, another export's
valid proof and a final-byte proof change).

| Kernel | Decoded proof | Theorem | Nodes | Replay ms | Hot bytes | GCC identical | Rejected / tried |
|---|---|---:|---:|---:|---:|---|---:|
| memcmp_u64 | bounded search | 160 | 2317 | 138.939136 | 160 | yes | 164/164 |
| dot_product | fixed trips | 172 | 2537 | 600.931349 | 171 | yes | 175/175 |
| floor_inplace | fixed trips | 101 | 1742 | 411.035598 | 88 | yes | 92/92 |
| cap_inplace | fixed trips | 101 | 1742 | 365.617110 | 88 | yes | 92/92 |
| zero_u64 | fixed trips | 90 | 1512 | 153.076665 | 65 | yes | 69/69 |
| square_inplace | fixed trips | 98 | 1661 | 369.044621 | 85 | yes | 89/89 |
| scale_inplace | fixed trips | 98 | 1687 | 280.293094 | 85 | yes | 89/89 |
| clamp_inplace | fixed trips | 107 | 1855 | 558.368704 | 95 | yes | 99/99 |
| axpy_inplace | fixed trips | 160 | 2411 | 1064.657298 | 166 | yes | 170/170 |
| reverse_inplace | paired swaps | 123 | 2134 | 918.576857 | 93 | yes | 97/97 |
| copy_slice | fixed trips | 153 | 2335 | 792.849022 | 161 | yes | 165/165 |
| add_inplace | fixed trips | 87 | 1486 | 257.135879 | 61 | yes | 65/65 |
| fill_u64 | fixed trips | 87 | 1484 | 199.505362 | 61 | yes | 65/65 |
| find_zero | bounded search | 110 | 1639 | 47.531163 | 89 | yes | 93/93 |
| count_zero | fixed trips | 103 | 1673 | 113.922929 | 82 | yes | 86/86 |
| sum | fixed trips | 100 | 1595 | 33.683926 | 68 | yes | 72/72 |

Replay costs rose substantially from HY. AXPY took about 1.06 seconds
at the median on this host. The additional work includes conversion of
the decoded and fused transitions and the byte-memory inductions. The
benchmark measures verification time separately from native execution.

## HY measurements (historical)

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
