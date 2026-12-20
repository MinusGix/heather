# K1 GL, GM and GN audit and release measurements

Reviewed at `c080a820e376` with GL `ddabf1b7a`, GM `f13493f31` and GN `a7a9feed3`. No production fixes. **GL — WITHHOLD** for a false negative in ground search. **GM — WITHHOLD** for two changes to program behavior. **GN — SIGN OFF** within its documented input and resource bounds. No CRIT finding or evidence that K1 accepted a false proof. HIGH includes incorrect elaboration and loss of executable behavior on small checked inputs.

## Ranked findings

Locations are relative to `crates/`. E means `elab-v2-arena/src`, M means `k1-modules/src`, C means `k1-codegen/src`. Executable probes are in `k1-bench/src/scale_audit.rs`. The driver prints observed outcomes so future fixes can change them.

|Severity|Lane and location|Evidence and effect|Fix sketch|
|---|---|---|---|
|HIGH|GM C/decreases.rs:16,35–42,104–105 and C/lib.rs:149–154,182–185|Reproduced in `gm_probes` at line 285. A valid adjacent reflexive equation replaces terminating countdown with unconditional self-recursion. K1 gets 0 at 3, strict generated IR hits DepthLimit.|Require the actual supported wrapper and its own step, check the callback domain and relation, and establish a strictly smaller recursive argument before emitting Recur. Decline specialization on uncertainty.|
|HIGH|GM E/block.rs:195–205 and E/lib.rs:796–798|Reproduced at line 322. Designate left projection for less-than. The expression `0 < 3` evaluates to Nat zero, yet `while 0 < x decreasing x` drains 3 to 0. Both Refl checks succeed. A false guard executed the body.|Resolve designations before recognizing built-in positivity. Test the same guard as an expression and in a loop.|
|HIGH|GL E/instance.rs:82–91,161–166,222–226|Reproduced in `probe` at line 131. Adding a failing alternative changes a successful query to "no instance". Both D(Box(0)) and D(Box(1)) map to [D, Box]. Failure is consulted even before locals.|Use a full stable zonked goal key including levels and every argument, scoped to the solver context. Skip memoization on unresolved levels or unstable locals. Keep the trie as a candidate filter.|
|MED|GM C/lib.rs:105 and C/c99.rs:47|Stock C stops at the 128-frame budget for both fixtures at 1,000 and 10,000. Strict IR already hits its limit at 100. These are explicit resource errors.|Compile supported tail calls as loops and use a checked continuation stack for residual successors. Keep the default guard until then.|
|MED|GL M/storage.rs:212–223,309,462–465|Reasoned interleaving. Two builders with the same segment key but different instance slot layouts can write sidecars A, B then segment A. A's final reopen can reject B. A crash between renames can leave the same mismatch. Each rename is atomic individually.|Use immutable sidecars named by digest and publish the referencing segment last, or serialize per key and retry validation. Sync the directory if crash durability matters.|
|MED|GM E/decreases.rs:334,513–521,589,846|Rewrite starts with shadowed=false before header elaboration. In `fn f(f: Nat, n: Nat) -> Nat decreases n { f }` the plain parameter reference is rejected as a bare recursive reference. The block catch-all also copies while/for statements without visiting their children.|Seed scope from header names and traverse loop children with capture scopes, or rewrite resolved self references.|
|LOW|GM E/instance.rs:162 and E/decreases.rs:741–751|Reproduced at line 341. A failing body calling read() with missing D(Nat) leaves D in RegistryReads. A caller continuing after the error can stamp an unnecessary dependency.|Stage reads with the declaration and merge only on success, or restore the previous set on failure.|
|LOW|GL M/storage.rs:237–249,309|A dangling sidecar symlink survives empty cleanup because try_exists follows its target. Optional load follows existing links and interprets NotFound as empty. Standalone load does not bind the delta to a segment.|Use the existing idempotent unlink for empty cleanup under writer synchronization. Require regular files and a trusted cache directory. Use no-follow opens where the platform supports them.|

## Audit trail

### GL

* The discriminator takes only seven arguments and only their heads. The executable case installs hit for D(Box(1)), good requiring that hit, then bad requiring D(Box(0)). Bad wins the initial tie by recency, fails unification in the child and poisons good after candidate rollback. The eighth argument is another alias source. E/solve.rs:87–100 rejects term metas and returns false beyond 4,096 distinct nodes. Global levels are not traversed. Groundness alone cannot recover lost structure.
* E/instance.rs:177–226 cuts off class revisits without decreasing application weight and caps depth at 24. Failure through a cyclic child propagates to the parent and suppresses its negative insertion. Resource errors escape. These conservative limits can reject a finite equal-weight chain. The reproduced failure needs no cycle. Search orders by priority, specificity and newest insertion. RegistryView uses heads and ID for deterministic presentation at E/registry.rs:249–256. Consumers should use search for winner selection.
* E/registry.rs:351–384 compares recorded presence and hashes, including priority and specificity in the class digest. Designations are outside those maps. E/linked.rs:45–70 validates projections, rejects conflicting links and constructs the qualified method name. E/lib.rs:796–814 commits to linked dispatch when present. A failing linked call does not retry built-in arithmetic. The loop exception is above.
* M/registry_cache.rs:23–92 relocates IDs, mixes ordered symbols, interfaces and unfoldings into class hashes, handles explicit dictionary names and folds operator and qualified method into context. M/lib.rs:390–415 includes direct import names and interfaces and collects the deduplicated transitive order. M/storage.rs:351–366,425–431 deliberately omits instance rows from ordinary context/export. Recorded reads are validated and changed slots rebased at lines 301–305 and 441–456. I found no stale hit from an ordinary priority, designation or import edit through this path. A raw matches_hashes call alone cannot validate designations.
* E/registry.rs:142–210 checks checksum, sizes, UTF-8 and trailing bytes. M/storage.rs:226–234 bounds reads, lines 312–313 verify the expected delta digest and lines 441–456 turn failed opens into rebuilds. Missing nonempty sidecars fail binding. Temporary files use create_new, write_all and sync_all before rename. A destination symlink is replaced on Unix. Partial temporary writes do not replace a good file. Race and symlink observations above are source analysis, without fault injection.

### GM

* E/decreases.rs:683–693 reserves qualified function, step and equation names. Lines 696–751 preflight in a separate arena, reset dispatch and discard the failed environment, pending declarations and newly installed support. E/omega.rs:57–72 rebuilds the prefix. The retry probe saw unchanged module length, no callback, no names, an empty delta and successful reuse of the name. Commit at lines 754–806 still contains fallible imports and incremental callbacks after preflight. No reproducible post-preflight rejection was found.
* The generated equation uses the function applied to the parameter spine and the step with a canonical callback at E/decreases/equation.rs:228–234,281–288. Its proof compares accessibility witnesses by induction. Lambda, pattern, IH and local shadowing have explicit handling at E/decreases.rs:548–569,572–610. I found no accepted wrong generated theorem. The codegen probe instead replaces only the adjacent theorem with a separately checked one. Define again(n, cb) = cb(n, 0) before countdown. Then f(n) = again(n, λ y (_ : Nat). f(y)) holds by reflexivity. The optimizer accepts a Nat binder as evidence and emits Recur on n. Kernel replay succeeds. This establishes lost termination under specialization, with an explicit runtime limit rather than a demonstrated wrong numeral.
* E/block.rs:88–123 tracks assignment by visible binding ID. Lines 143–192 reassemble branch outputs in slot order and exclude branch locals. Lines 293–326 take only the input prefix, hide body locals for measure rechecking and pass updated values with an omega proof of strict decrease. No unchecked back edge or branch-slot exchange was found. The guard error changes which iterations execute.

### GN

* k1-derive/src/lib.rs:92–160,164–250 rejects unsupported telescopes and indexes uniform parameters from the reverse prefix after subtracting preceding fields. Recursive fields require empty telescopes. Universe parameters are forwarded, the motive level is appended at lines 378–381 and comparison uses max(level, 1). Lines 251–261 check both generated declarations in the original environment before returning.
* k1-derive/src/term.rs:35–59 resolves fresh locals by reverse pointer identity and lowers binder domains before extending scope. Closed atoms must already be closed. Fields are positional, with no field names in K1, so duplicate source names are a frontend concern. At lib.rs:350–383,449–519 empty families use zero minors, nullary equal constructors have no tests, unequal tags transport unit into empty and field rejection projects a hypothetical path. Ext requires exactly one constructor and builds positional equality premises at lines 270–299, including zero premises for an empty record.
* k1-derive/src/lib.rs:30–65 canonicalizes expression sharing before hashing wire bytes. k1/src/wire.rs:203–225 serializes universe count, parameters, members, indices, sort and ordered constructors. Binder spelling is absent and exchanging structurally identical constructors cannot change the block. The hash probe gave five distinct keys for baseline, reversed unequal constructors, sort, universe count and parameter count. The existing sharing test also passed. FNV-1a is a 64-bit filter. Compare the full block and import identity on hits and include the requested member and derivation kind when caching results. No unchecked cache consumer was identified here.

## Release benchmark

Run `cargo run --release --locked -p heather-k1-bench -- --scale-audit` from this checkout on Linux with Bash and GCC. The launcher builds locked local libraries and links the standalone Rust driver with rustc -O. This keeps Cargo manifests and lockfile unchanged. For a separate lint of the driver run `AUDIT_RUSTC=clippy-driver bash crates/k1-bench/scale-audit.sh`.

AMD EPYC 9V74 80-Core Processor, rustc 1.100.1 (20ddd0171 2026-11-25), GCC 14.2.0, warm build cache. Peak driver VmHWM **231,668 KiB**, cumulative across cases excluding compiler and C child processes. No CPU pinning. Rust timings use wall time, doubling warmup batches until at least 2 ms and reporting the median of five batch means including result destruction, except for the single-query diamond described below.

### Registry

Half instance rows, half table rows, 128 classes and 128 tables, 13 priorities. Merge partitions a fixed total into 10 or 50 disjoint deltas outside timing. Lookup compares independently allocated identical maps. Pair reads one class and one table, all reads 128 of each.

|Rows|Bytes|Encode µs|Decode µs|Class µs|Table µs|Merge 10 µs|Merge 50 µs|Pair ns|All ns|
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1000|41562|180.49|264.74|169.97|217.20|133.85|123.68|36.51|20996.06|
|10000|425330|1877.47|2638.55|1158.35|1698.22|2024.74|1956.07|33.18|20195.80|
|50000|2170942|9060.36|12997.02|6000.82|7739.85|10931.21|11500.31|34.88|20089.62|
|100000|4352962|19517.66|25956.51|12119.27|16873.32|30351.75|33593.81|33.44|18998.22|

Doubling from 50k to 100k cost about 2.9× for either merge and 2.0× for decode. E/registry.rs:232–274 clones owned strings then sorts and deduplicates. Profile allocations and sorting before attributing the increase. Pair latency stayed near 35 ns with fixed map cardinality.

### Shared ground dead ends

Real arena Module::extend on one parsed query per fresh preloaded module. One warmup and median of five queries. Each layer has width distinct concrete candidates converging on the next class at Nat. The last class has no candidate. A generic fallback inserted last at the root must lose on specificity. The harness verifies reads of all depth + 1 classes. This exercises negative memoization without counters or a disabled-cache control. Public surface insertion uses priority zero (E/lib.rs:502). Nonzero priorities are exercised in merge and separately checked by the private trie ordering test, outside query timing.

|Depth|Width|Query µs|
|---:|---:|---:|
|4|4|19.98|
|12|16|129.47|
|22|64|893.01|

### Decreases

Fresh module per elaboration including support and equations, excluding parsing and reference conversion. Replay uses the encoded standalone batch with default limits. Neither operation depends on runtime n.

|Function|Elaborate µs|Wire replay µs|Wire bytes|
|---|---:|---:|---:|
|halve|57895.99|49675.13|37223|
|countdown|42514.42|25237.14|34302|

|Function|n|Stock C ns|Raised C ns|Full Acc K1 µs|
|---|---:|---:|---:|---:|
|halve|100|257.50|183.00|2654.53|
|halve|1000|Depth|2654.00|27950.53|
|halve|10000|Depth|31157.00|299819.52|
|countdown|100|445.50|418.50|3953.54|
|countdown|1000|Depth|6448.50|44977.85|
|countdown|10000|Depth|71129.00|464423.02|

C99 uses GCC -O2 -fno-inline, a fresh one-slot arena per invocation, one warmup batch then median of five batches of 2,000 calls by process CPU clock. Each completed call checks the expected Nat. Depth means a stock depth fault, with no completion timing. Raised C changes only the temporary emitted entry budget from 128 to 20,000. Large values depend on available stack. No production change is implied.

The full non-erased comparison is K1 Env::def_eq on the original application against the expected Nat with 20 million fuel. All six returned true. This includes conversion work. Strict Program::run on specialized IR returned DepthLimit on all six. Omitting the final equation to disable specialization failed lowering with Opaque(60) on all six. There is no successful non-specialized strict IR runtime to report. The two timed columns use different engines and timing methods, so they cannot isolate the speedup due to erasure alone.

### Verification scope

Bench package tests (5) and all-target no-deps Clippy with warnings denied passed. Also exercised decreases_acc, both private instance tests, 28 module project tests and 20 derive replay tests. The standalone driver passed clippy-driver with warnings denied. The full workspace suite was outside this run.
