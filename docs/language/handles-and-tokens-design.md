# Handles, state tokens, and resource linearity

Status: **design analysis & active implementation (2026-12-30)** — records shared analysis, tradeoffs, a critique of naive approaches, and the unified IR resource-algebra architecture for Heather's Linux `Thing` model, stateful C FFI, inspectable handles, dynamic splitting/lifetimes, pinning, and compiler-proved resource linearity.

Related documents:
- [Programs and the outside world](outside-world-design.md) — Heather's current `Thing` / `&mut` / `Proceeds` model for Linux programs.
- [Ownership for the new compiler](ownership-k1-design.md) — place-based references, `Apart`, and proved ownership checking in `lib/native/owning`.
- [Operations on places](../native/place-operations.md) — compiler IR operations for `&mut`, `&`, and `owners`.
- [The separation algebra](../library/separation-algebra-design.md) — `Pcm<A>`, `Sep`, and fractional `Share` in `lib/std/algebra`.
- [ELF object files and executables](../native/elf-design.md) — `extern C fn`, proved C99/Rust ABI bindings, `heather inspect`, and automatic foreign x86-64 auditing.
- Issues: [runtime-extern-c-abi](../../issues/runtime-extern-c-abi.md), [defer-and-results-that-nobody-looks-at](../../issues/defer-and-results-that-nobody-looks-at.md), [c-functions-are-axioms](../../issues/c-functions-are-axioms.md), [foreign-binary-contracts](../../issues/foreign-binary-contracts.md), [runtime-erased-field-answers](../../issues/runtime-erased-field-answers.md).

---

## 1. Assessing Heather's current Linux model ("Things, not a World")

Heather's existing I/O model ([`lib/std/world/thing.hthr`](../../lib/std/world/thing.hthr), [`lib/std/world/disk.hthr`](../../lib/std/world/disk.hthr), [`lib/native/value.hthr`](../../lib/native/value.hthr), [`lib/x86/Thread/Proceeds.hthr`](../../lib/x86/Thread/Proceeds.hthr)) deliberately rejected both a single global `RealWorld` / `Io` token and algebraic effects:

- Each external resource is a zero-register value `Thing { answers: List<Linux::Reply>, asked: List<Linux::Request> }`, lowered as `Native::Ty::thing(k: Lent)` (0 registers, 0 bytes at runtime).
- Effectful operations use `&mut` (`W → Text → Result<Unit, Error> × W`), so programs stay ordinary pure mathematical functions in K1.
- Independent resources (`out`, `errors`, `disk`, `clock`) are passed as separate values (`apart_is_enough`), while [`Proceeds`](../../lib/x86/Thread/Proceeds.hthr) reconnects separate answer streams into a single interleaved syscall trace via `Numbers::about`.
- Used-once is a compiler obligation (version-tracking places, refusing stale `used_up` and dropped `lost` updates), not a kernel typing rule.

### What works well and is worth keeping

| Strength | Why it matters in Heather |
| --- | --- |
| **Local framing & least privilege** | A function taking `out: &mut O` cannot even mention `disk` or `errors`. Frame conditions for untouched subsystems come for free without separation-logic boilerplate. |
| **Abstraction & mockability** | One proof over `Write` / `Read` / `Files` / `Terminal` covers in-memory `Text`, `Buffered`, `Logged`, adversarial mocks (`Someone`, `EINTR`, full disk), and real Linux. |
| **Tiny, non-linear K1 kernel** | K1 stays pure MLTT; proofs freely compare pre- and post-states (`w0`, `w1`, `w2`) without linear type rules or multiplicity annotations. |
| **Named, minimal assumptions** | `TakesPart`, `Gives`, and `Renames` appear as explicit hypotheses on theorems instead of hiding behind an opaque `IO` monad. |

### Where the current model strains (for both Linux and C)

Five concrete pressure points appear as soon as we move beyond single-file CLI filters or connect to stateful C libraries (SQLite, SDL, OpenSSL, `liburing`, allocators):

1. **The single-handle bottleneck ([`StandardDisk`](../../lib/std/world/disk.hthr)):**
   `StandardDisk::open` moves the Linux disk and its page into a linear `OpenedFile`. The file has to come back before a second open can succeed. [`SplitDisk`](../../lib/std/world/split_disk.hthr) gives each file its own stream so that a program can borrow two handles for `copy` or keep a vector of handles for `paste`.
2. **Closed set of `Lent` and `Request` kinds:**
   [`Linux::Request`](../../lib/std/world/thing.hthr) and [`Native::Lent`](../../lib/native/value.hthr) are closed inductive types hardwired into the compiler. That fits Linux's fixed syscall table, but cannot scale to open-ended C libraries or user-defined stateful subsystems without modifying the compiler for each library.
3. **Prophecy streams (`answers: List<Reply>`) and awkward edge-case laws:**
   Encoding external nondeterminism as a pre-recorded list of future replies (`Thing.answers`) works for adversarial byte streams, but carries real friction:
   - **Weirdness around edge cases:** Laws such as `TakesPart`, `Gives`, `Renames`, signal-termination measures (`left`), empty-answer padding (`[] => word 0`), and `Error::impossible` guards are subtly coupled to the prophecy encoding, and subtle OS edge cases (e.g. concurrent modification of a directory, partial/short I/O, fd reuse, signals during `close`) remain tricky to formalize either way—prophecy does not actually eliminate those edge-case headaches.
   - **Inverted fit for stateful libraries:** For an in-process stateful abstraction (a C hash map, B-tree, SQLite connection, compressor, or allocator), threading a prophecy list of future replies feels artificial. What proofs actually want is an **abstract state-transition model** (an opaque state type whose operations satisfy algebraic or relational laws, e.g. `get(put(m, k, v), k) = Some(v)`), reserving external nondeterminism for operations that genuinely observe an external adversary (I/O, clocks, randomness, OS allocation failure).
4. **Cross-resource ordering & hidden C global state:**
   As [outside-world-design.md §10](outside-world-design.md#10-costs) notes, splitting two resources early prevents stating ordering between them without re-bundling (`Terminal`, `Logged`, `Beside`). Real C libraries routinely have parent–child dependencies (`sqlite3_stmt` depends on `sqlite3`; `SDL_Texture` depends on `SDL_Renderer`) and hidden shared globals (`errno`, `malloc` heap, global PRNG/OpenSSL state).
5. **Forgetting to close handles across `?` and early returns:**
   Returning the page on `close` used to be the only check on a missing close. Both `OpenedFile` and the split file types are now linear, so the checker can also reject a missing close at a `?` exit. See [defer and ignored results](../../issues/defer-and-results-that-nobody-looks-at.md).

### Comparing the three macro-models

| Model | Strengths | Drawbacks | Fit for Heather |
| --- | --- | --- | --- |
| **Single `RealWorld` / `Io` token** | Total global ordering by construction; trivial to represent arbitrary C global state (`errno`, `malloc`, syscalls). | Destroys local framing, capability least-privilege, and per-subsystem mocking; every effectful function can silently touch everything. | Poor as the default (still expressible by bundling tokens when truly needed). |
| **Algebraic effects & handlers** | Minimal parameter plumbing; composable handlers. | Introduces a second kind of function and a second kind of proof; complicates K1/compilation and hides capabilities from plain function signatures. | Poor as the core model (lightweight context-passing sugar over `&mut` can reduce plumbing later without changing semantics). |
| **Generalized "Things" (user-definable state tokens)** | Keeps local framing, mockability, pure K1 functions, and explicit capabilities; opens up beyond Linux's closed `Lent` enum. | Needs clean answers for multi-handle APIs (§3), cross-token ordering, hidden C aliasing, and resource closing (§5). | **Strongest fit** — directly evolves Heather's existing architecture. |

---

## 2. User-definable state tokens (erased and content-carrying)

To lift the closed `Native::Lent` bottleneck, Heather can generalize `Thing` into **user-definable state tokens**—nominal types representing an external or stateful subsystem that thread through functions via `&mut`.

A crucial design point: **state tokens are *usually* empty at runtime, but not *always*.**

| Token kind | Ghost / proof state | Runtime payload | Examples |
| --- | --- | --- | --- |
| **Pure erased token** | Abstract logical state, history, or prophecy | **0 bytes / 0 registers** | Syscall capability (`LinuxDisk`, `Output`), C global-state capability (`&mut LibcErrno`, `&mut GlContext`), abstract permission witness |
| **Content-carrying token** | Abstract logical state / invariants | **Real words, pointers, or buffers** | `StandardDisk` carrying scratch pages / fd table; `SqliteDb` carrying `sqlite3*`; `Arena` carrying bump pointer + limit; `Forward` clock carrying `last_time`; `Buffered` writer carrying its byte buffer |

Rather than inventing two unrelated mechanisms ("erased tokens" vs. "normal structs"), both unify under one rule:

> **A state token is an ordinary Heather struct/type whose ghost/logical fields erase at compile time and whose runtime fields (0 bytes when empty, or normal machine words/buffers when present) compile as usual.**

Heather already moves in this direction: dead/proof-only fields such as `Logged.order` erase during compilation ([outside-world-design.md §11.7](outside-world-design.md#11-the-open-questions-one-by-one), [runtime-erased-field-answers.md](../../issues/runtime-erased-field-answers.md)). Treating an empty state token as the 0-byte special case keeps the representation uniform across pure Linux capabilities, buffered wrappers, allocators, and stateful C libraries.

### Specifying token semantics beyond prophecy

Generalizing tokens also lets libraries pick the right specification style for the job instead of forcing prophecy everywhere:
- **Algebraic / abstract-state specs** for deterministic stateful libraries: declare an abstract state type `S` (or opaque token `Db`) and axioms/theorems relating operations (`exec`, `query`, `begin`, `commit`) directly on `S`.
- **Relational / nondeterministic step specs** for fallible or externally observable operations: model a step as advancing an opaque state token with an unconstrained result subject to named invariants (e.g. `errno` range, monotonicity, or length preservation), without forcing callers to manufacture finite `List<Reply>` prophecies unless they actually want trace refinement like `Proceeds`.
- **Trace / `Proceeds` specs** where exact syscall-level trace equivalence down to Linux `SYSCALL` instructions is required (like `Standalone` programs).

---

## 3. Multi-handle ownership: token-owned handles vs. dynamic token splitting

Fixing the single-handle bottleneck requires decoupling **the subsystem token** from **individual handles**. Two patterns emerge, with distinct power and complexity:

### Pattern A: Token-owned handles (strong primary default)

A subsystem token owns the logical state for all handles created from it, while each handle is a lightweight runtime value (an fd, a C pointer, or a slot handle):

```heather
let mut src := disk.open(src_name)?;
let mut dst := disk.create(dst_name)?;
let chunk := disk.read(&mut src, &mut buf)?;
disk.write(&mut dst, chunk)?;
disk.close(src);
disk.close(dst)?;
```

- **What this solves immediately:**
  - Arbitrarily many open handles at once (`copy`, `paste a b c`, multiple `sqlite3_stmt`s, `epoll` sets, graphics textures).
  - Total ordering across handles belonging to the same subsystem (`disk.write(&mut dst, ...)` and `disk.rename(...)` are ordered automatically through `&mut disk`; `db.step(&mut stmt)` is ordered against `db.exec(...)`).
  - Natural parent–child lifetime relation (`stmt` cannot be stepped without `&mut db`, and `db.close()` can require no live statements remain).
- **Drawbacks:**
  - Extra `&mut disk` / `&mut db` parameter plumbing at call sites.
  - Two handles from the same parent cannot easily be passed independently into a generic function like `copy<R: Read, W: Write>(&mut r, &mut w)` that expects two *separate* `&mut` capabilities, nor handed to two concurrent threads.
  - A generic wrapper like `Buffered<File>` cannot own a self-contained `File` without also threading `&mut Disk` or borrowing it per call.

### Pattern B: Dynamic token splitting (higher power, higher complexity)

In dynamic token splitting, an operation splits a **child capability/token** out of a parent token (`(parent', child)`) so `child` becomes temporarily self-contained, and a matching operation later merges it back (`parent.merge(child)` / `close`):

**What dynamic splitting enables that token-owned handles alone cannot:**
1. **Generic multi-handle composition:** `copy(&mut file_a, &mut file_b)` works unchanged when `file_a` and `file_b` are distinct files split out of `disk`—each implements `Read` / `Write` standalone, and wrappers like `Buffered<File>` or `Lines<File>` own their handle cleanly.
2. **Concurrency / multi-threading:** Two split handles (`socket_a`, `socket_b` or two disjoint slices of an arena) can be moved to separate threads because their tokens carry a proof of disjointness (`Apart`).
3. **Fine-grained framing inside one pool:** Proving that mutating `file_a` (or arena chunk `a`) leaves `file_b` (or chunk `b`) unchanged without reasoning about the whole parent container.

**Why it is complicated:**
- **Real-world aliasing:** On POSIX, opening `"a"` and `"b"` can refer to the same underlying file (hard links, symlinks, `/proc/self/fd`), and in C two pointers can alias internal structures. Splitting two files into independent tokens is only sound if either (a) the split states an explicit `Apart` / non-aliasing assumption (or runtime check like `(st_dev, st_ino)`), or (b) each split token only promises per-fd stream properties (like `Proceeds`'s `About::file(n)`), *not* cross-file filesystem non-interference.
- **Re-merging & partial lifetimes:** Merging a split child back into its parent—especially when handles open and close in arbitrary non-LIFO order or live in a `Vec<Handle>`—requires tracking which children are outstanding and how their updates re-combine into the parent state.

### Design speculation: unifying dynamic token splitting with lifetimes / places

Dynamic token splitting looks strikingly similar to **borrows and lifetimes**, and Heather's place-based ownership design ([ownership-k1-design.md](ownership-k1-design.md)) suggests a surprisingly clean unification:

- In Heather's ownership design, a reference `&mut xs[i]` is not a primitive kernel lifetime—it is a **place** (a path into an owner) plus an ordinary proposition **`Apart(p, q)`** proving two active places do not overlap (e.g. `&mut xs[i]` and `&mut xs[j]` are simultaneously usable whenever `i ≠ j` is proved, and `one_at_a_time` governs aliasing).
- Notice that **scoped borrows (lifetimes)** and **unscoped dynamic token splits** are two modes of the *same* underlying split-and-remerge algebra:

| Mode | Scope & lifetime | Example | How parent regains control |
| --- | --- | --- | --- |
| **Scoped split (borrow / lifetime)** | Lexical / stack-disciplined | `&mut xs[i]` + `&mut xs[j]` (`i ≠ j`); borrowing a view of `db` or two disjoint `disk` handles for a call to `copy` | Automatic at end of loan (including across `?`); parent stays frozen or disjointly accessible while loan is live. |
| **Unscoped split (first-class linear handle/token)** | Dynamic / non-LIFO; storable in structs or `Vec`; sendable across threads | `let (disk, h) := disk.split_open(name)?;` … `disk.merge_close(h)?;` | Explicit linear consumption (`merge` / `close`), enforced by the compiler's linearity check (§5). |

Under this unified view:
- Both modes share the same **separation/framing primitive** (`Apart` on places, ranges, or resource IDs—mirroring `Range::Apart` in `lib/x86/Thread` and `separate` in `lib/native/object`).
- You only pay the ergonomics of first-class linear splitting when lifetimes actually overlap dynamically or cross threads; lexical cases stay ergonomic borrows.
- **Open question for later:** What is the minimal trait/interface for a "splittable container or token" (something like a lens/partial-commutative-monoid with `split`, `merge`, and an `Apart` predicate) so that slices, arenas, `StandardDisk`, and C subsystems all plug into the same ownership rules?

---

## 4. The handle spectrum and pinning

Not every foreign handle should be opaque—real C callers routinely need to inspect fields or raw descriptor numbers. Handles naturally divide into **three tiers**:

| Tier | Examples | Runtime / ABI representation | Capabilities & tradeoffs |
| --- | --- | --- | --- |
| **1. Pure opaque pointer handle** | `FILE*`, `sqlite3*`, `SSL*`, `EVP_MD_CTX*` | Nominal 64-bit pointer (`Option<Handle>` encodes nullable `NULL` ↔ `None`) | Heather never dereferences it; non-nullness can be checked in `ForeignWrap`; inspection goes through C accessors (`fileno`, `sqlite3_errcode`) or ghost spec projections. |
| **2. Value / integer handle** | `int fd`, `GLuint`, `pid_t`, `pthread_t` | Nominal struct wrapping `u32`/`u64` (e.g. `struct Fd { raw: u32 }`) | Directly inspectable (`.raw()` for logging, `pollfd`, hash tables); zero heap-aliasing assumptions; supports non-zero sentinels like `-1`. |
| **3. Inspectable & semi-opaque `#[repr(C)]` struct** | `struct stat`, `SDL_Event`, `timespec`, `z_stream`, `uv_loop_t` | Pointer (`&S` / `&mut S`) to a C-layout struct proved by [`lib/native/c_abi/layout.hthr`](../../lib/native/c_abi/layout.hthr) | Heather reads/writes public fields directly; private C fields live in an opaque/private field or trailing byte region that Heather preserves untouched. |

### Synergy with `heather inspect --audit`

For Tier-3 inspectable structs (`const Struct *` or `Struct *`), `c_abi/layout.hthr` already gives the exact C99 `sizeof(Struct)` and field offsets. At the x86-64 machine level, passing a pointer to a `Struct` is simply a fixed-size memory range `[ptr, ptr + sizeof(Struct))`—so automatic machine-code auditing ([`audit.rs`](../../crates/k1-cli/src/inspect/audit.rs)) can directly verify that a C helper reading or mutating that struct stays within its byte bounds with zero axioms.

### Pinning (address stability)

Inspectable and semi-opaque C structs immediately raise **pinning**:
- Many C libraries (`libuv` handles, `io_uring`, POSIX timers, intrusive linked lists, self-referential C structs) record the struct's memory address internally or store interior pointers into it.
- In Heather's value semantics, structs have no identity by address—the compiler is ordinarily free to move a struct between stack slots, registers, or buffers. Moving a live C-registered struct silently corrupts C's internal pointers.
- **Future direction:** Pinning belongs alongside Heather's place-based ownership ([ownership-k1-design.md §2](ownership-k1-design.md#2-what-a-reference-is)), where a reference is already tied to "does it still hold the present address of its place?" A pinned place adds the dual obligation on the owner: *while pinned, the owner cannot relocate or deallocate that backing storage until it is explicitly unpinned/consumed* (e.g., via a linear unpin/destroy call). This also lays the groundwork for future Heather self-referential structs, async state frames, and DMA/ring buffers.

---

## 5. Linearity as a language/compiler property backed by generated proofs

Linearity is genuinely useful for resources (`OpenedFile`, `Draft`, `BufferedWriter`, `SqliteStmt`, `MallocBuf`, `MutexGuard`, pinned handles), **and** keeping it out of K1's core type theory avoids turning Heather into a complex substructural type system where every higher-order function and library combinator must track multiplicity annotations.

### The two-layer design

1. **Surface language / compiler check (usability & diagnostics):**
   - Resource types opt into a **must-consume** rule ("cannot leave scope unconsumed"; see [defer-and-results-that-nobody-looks-at.md](../../issues/defer-and-results-that-nobody-looks-at.md)).
   - Propagates structurally: a struct or `List` holding a must-consume value is itself must-consume until destructured or drained.
   - Pairs naturally with:
     - **Explicit consumption** (`disk.close(file)`, `disk.place(draft, name)` vs `disk.discard(draft)`).
     - **`defer`** for uniform cleanup across `return` and `?` (desugaring explicitly in the source semantics so proofs see the exact cleanup order, and refusing silently discarded `Result`s from fallible `close`).
     - **Scoped combinators** (`with_file(disk, name, Closure(...))`) when stack discipline suffices.
2. **Automatically generated K1 proofs (zero trust in the surface checker):**
   Following Heather's core principle—a bug in a surface checker must never silently produce an unsound compiled program—the compiler should back linearity with **automatically generated proofs checked by K1**, without adding linear logic to K1:
   - **No stale use / no dropped mutation (`used_up` / `lost`):** Already follows Heather's proved in-place compilation architecture (`examples/compiler-sketch/in_place.hthr`, [`lib/native/owning/rules.hthr`](../../lib/native/owning/rules.hthr), `OnlyWrites`). A compiled routine literally cannot construct its machine-code correctness proof if it reads a stale version of a mutated place or discards an in-place update.
   - **No leaked handles (must-close on every exit path, including `?`):** Provable in K1 using ghost accounting on the owning token (e.g., an open-handle multiset / ticket set where `open` inserts a fresh ticket `h` and `close(h)` removes it). When a function opens a local handle and is not returning it, the compiler automatically generates a K1 proof obligation `open_set(token_out) = open_set(token_in)` (or that every newly minted ticket was either consumed by `close` or explicitly transferred in the return value) across every control-flow branch, including `?` error returns.
   - **What stays a theorem vs. surface lint:**
     - *Certified by generated K1 proof:* every handle opened locally is closed or returned on every path; no double-close or use-after-close against that token; every in-place mutation is preserved.
     - *Still requires an explicit user theorem (when cared about):* boundedness of long-lived dynamic collections (e.g. a server that stores handles in a `Vec` never drops them, so it satisfies linearity, yet can still exhaust file descriptors unless bounded by an invariant).

---

## 6. Unified IR resource-algebra architecture (and critique)

A central architectural question is how to unify **ownership/lifetimes, dynamic token splitting, pinning, and linearity** inside Heather's compilation pipeline *without* adding ~30k lines of elaborator logic, *without* putting substructural rules into the K1 kernel, and *without* requiring Heather-in-Heather meta-checkers before the compiler itself is ready.

### 6.1 Initial proposal — and a 7-point critique

The tempting first sketch is to extend [`Places::Short::Row`](../../lib/native/owning/table.hthr) directly with two booleans (`must_consume: Bool`, `pinned: Bool`) and five transitions (`use`, `borrow`, `split`, `consume`/`merge`, `invalidate`). Auditing that sketch against the actual proved codebase (`lib/native/owning/table.hthr`, `check.hthr`, `proofs/settles.hthr`, `memory.hthr`, `lib/x86/Thread/Proceeds.hthr`, `lib/std/algebra/pcm.hthr`) exposes **seven real flaws**:

1. **Lattice polarity inversion at joins and loops:**
   Every field of `Places::Short::Row` is **monotone-shrinking** (`use_: v && u`, `mine: w && m`, `Know: apart → beside → nothing`, `from` growing), and termination (`never_restless` in `proofs/settles.hthr`) depends on strict monotone descent of `row_most`.
   Linearity has the **opposite** semantics: if `if c { close(h) } else { }` joins `must_consume` with `&&`, the `else` branch silently leaks `h`; if it joins with `||`, the `then` branch double-closes `h`. Exact linear obligations instead need a `{ absent, live, consumed }` discipline with **exact agreement at joins and loop back-edges** (a branch mismatch is an error unless wrapped in a linear sum like `Option<Handle>`). Moreover, exact back-edge agreement is a **1-pass check** (zero fixed-point iteration and no `restless` risk).
2. **Blasting the 16,500-line `Places::Short` proof stack:**
   `lib/native/owning/` already has 16,500 lines of tightly coupled 0-axiom proofs (`references_right`, `one_at_a_time`, `reads`, `never_restless`) proving memory-place address validity. As [ownership-k1-design.md §12](ownership-k1-design.md#the-plan-for-the-move) warns, reopening that proof stack for an orthogonal concern repeats the disease of the old checker. Notice that [`lib/native/owning/memory.hthr`](../../lib/native/owning/memory.hthr) (`InHeap`) *already* tracks linear heap blocks (`ours` / `spent`) as a separate pass over IR rather than mutating `Places::Short::Row`.
3. **A `pinned: Bool` bit on a reference row is both too weak and too coarse:**
   - *Too weak:* If `uv_timer_init(&mut loop, &mut x)` records `&x` inside C's heap, no Heather reference variable points to `x` afterward, yet `x` is still pinned—returning from `x`'s stack frame or calling `swap(&mut x, &mut y)` corrupts C's pointer even with zero live `&mut` references.
   - *Too coarse:* Two independent pins on disjoint fields (or two concurrent async reads `Reading(buf)`) on the same owner `x` cannot be tracked by a single boolean without either forbidding the second pin or prematurely unpinning `x` when the first pin is released.
   - *Fix:* Pinning is not a bit on a reference—it is a **first-class linear `Pin` obligation** carrying `pins: [target]` (and `deps: [target]`). Owner `target` is pinned iff *any* currently live linear obligation includes `target ∈ pins`. Multiple pins compose automatically; `target` cannot be moved, swapped, reallocated, consumed, or frame-popped until *every* live `Pin` targeting it is consumed; returning a `Pin` targeting a *caller-lent* parameter works naturally (`pin_of(param)`), while returning a `Pin` targeting a *local* stack owner is caught by `Why::pin_escapes`.
4. **Dead-value thinning (`Code::only` / `thin`) silently leaks linear resources:**
   `Places::Short` drops unreferenced names at joins/loops (`thin`) and `only(keep)` because dropping a plain `&mut` is harmless. A linear resource cannot be thinned or overwritten in a register (`h := open("b")` while `h` holds an open handle must fail with `Why::overwritten_live`).
5. **Sum types, containers, and hand-over-hand loops (`Option<Handle>`, `Result<Handle, Error>`, `Pair`, `tx := step(tx)`):**
   - Fallible constructors (`open` → `Result<Handle, Error>`) map directly to multi-way exits (`Native::Code`'s `ways`): `Ok` mints a live obligation, `Err` does not.
   - Storing a handle or `PinGuard` inside `Option<T>`, `Result<T, E>`, or a struct `Pair` is handled uniformly by two operations: **`pack`** (consumes sub-obligations into one composite obligation that *inherits the union of their `deps` and `pins`*, so `swap(&mut x, &mut y)` is still refused while `Pair { g: pin(&mut x), .. }` is live!) and **`unpack`** (consumes the composite obligation and distributes its sub-obligations across the match arms). For `None` at type `Option<PinGuard(x)>`, `pack` carries the same conservative `deps`/`pins` shape so both arms of `if c { Some(pin(&mut x)) } else { None }` agree exactly at the join and release the pin once `match opt` consumes `opt`.
   - Hand-over-hand loops (`while cond { tx := step(tx)?; }`) consume the old token and mint a fresh one into the same register. Matching **per-register resource shape** `(tag, deps, pins)` rather than raw runtime token IDs allows hand-over-hand loops to pass in 1 pass while the PCM invariant guarantees exact conservation across arbitrary iteration counts.
6. **Dynamic splitting vs. non-commutativity and POSIX aliasing:**
   If a resource's mathematical value is a single sequential trace (`asked: List<Request>`), two independently mutated split children *cannot* be re-merged into one interleaved trace because sequential concatenation is not commutative. Dynamic splitting is sound for exactly two regimes:
   - **Genuine commutative PCMs (Tier 2):** `split` decomposes `s ≈ s_parent ⋄ s_child`, mutations are frame-preserving `Pcm::Update`s, and `merge` recomposes `s_parent ⋄ s_child'` in **any (non-LIFO) order** by `Pcm.comm` and `Pcm.assoc`.
   - **Per-channel / per-ticket independent streams (Tier 0/1):** like [`Proceeds`](../../lib/x86/Thread/Proceeds.hthr)'s `About::apart`, where each opened file instance `#n` has its own stream `World.thing(About::file(n))` independent of `About::disk` (`open` syscalls) and other open instances `About::file(m)`. Crucially, this does **not** falsely assert that POSIX paths `"a"` and `"b"` cannot be hard links—it isolates descriptor-instance lifecycles while keeping cross-file filesystem laws in explicit world hypotheses.
   - Where strict global interleaving across handles *is* required (e.g., two SQLite statements inside one transaction), **Pattern A (token-owned handles)** is the exact mathematical model.
7. **Unifying all three semantic strength tiers under `lib/std/algebra/pcm.hthr`:**
   Rather than inventing three separate proof frameworks, **all three semantic tiers are instances of Heather's existing [`Pcm<A>(op, valid)`](../../lib/std/algebra/pcm.hthr)**:

   | Tier | PCM carrier | What it proves | Examples |
   | --- | --- | --- | --- |
   | **Tier 0: Ticket / Protocol Linearity** | [`Tickets`](../../lib/std/algebra/pcm_ticket.hthr) (finite disjoint set of minted token IDs + clash bit) | No leaks on any normal or `?` exit; no double-close or use-after-close; parent–child lifetime ordering; pin steadiness; non-LIFO close order | POSIX fds (`MultiDisk`, `SplitDisk`), Tier-1 opaque C handles (`FILE*`, `sqlite3*`, `SSL*`), locks, `PinGuard` |
   | **Tier 1: Spatial Footprint Isolation** | [`Footprint`](../../lib/std/algebra/pcm_footprint.hthr) over `SpanSet`, composed via `Pcm::product(Tickets, Footprint)` | Everything in Tier 0 **plus** spatial byte-range disjointness connecting to `OnlyWrites` / `Range::Apart` | DMA/async buffers (`Reading(buf)`), Tier-3 inspectable `#[repr(C)]` structs (`[ptr, ptr + sizeof(S))`), `heather inspect --audit` |
   | **Tier 2: Full Separation / State-Splitting** | Any user `Pcm<A>` (e.g. [`Share`](../../lib/std/algebra/pcm_share.hthr), `Access`, disjoint slices, arenas) | Everything in Tier 0–1 **plus** fractional `&`/`&mut` borrowing, frame-preserving `Pcm::Update`, and commutative state re-merging | Slices, arenas, memory cells, concurrent shards, custom verified resource algebras |

### 6.2 Resulting architecture: a sibling proved IR pass

Keep the elaborator thin (zero substructural type checking in K1; minimal surface rules: `&mut` = borrow, by-value on a linear type = consume, returning a linear type = mint/split/pin) and place resource checking as a **clean sibling IR pass** beside `Places::Short`:

```text
  Source (plain K1 types + linear/split/pin signatures)
       │
       ▼
  Native::Code IR (multi-way exits for Ok/Err, SSA values, calls)
       ├──► Places::Short (lib/native/owning)     — aliasing, Apart, Turn, address validity (unchanged!)
       └──► Resource::check (lib/native/resource) — exact linearity, split/merge deps, multi-pin steady, pack/unpack
                │
                ▼
       Generic K1 soundness theorem `resource_sound` parameterized over ANY `Pcm<A>`
       (zero axioms; instantiated for Tier 0 `Tickets`, Tier 1 `TicketFootprint`, Tier 2 `Share`/user PCMs)
```

**Why this stays small and scales cleanly to Heather-in-Heather later:**
1. **Zero elaborator bloat:** The elaborator only tags routine signatures (`ParamMode` / `WaySpec` in [`lib/native/resource/syntax.hthr`](../../lib/native/resource/syntax.hthr)) and lowers `pack`/`unpack`/`split`/`merge`/`pin`/`unpin` into IR operations—no region solver, no multiplicity polymorphism, no substructural unification.
2. **One generic soundness proof ([`lib/native/resource/sound.hthr`](../../lib/native/resource/sound.hthr) over [`semantics.hthr`](../../lib/native/resource/semantics.hthr)):** Parameterized over `A: Setoid` and `Pcm<A>(⋄, valid)`, so every new user resource algebra only proves its small `Pcm` instance (~100 lines, like `pcm_share.hthr` or `pcm_ticket.hthr`) and gets the full control-flow, branch, loop, early-exit, and multi-call soundness theorem for free (exercised across all 3 tiers and 37 `Refl()` positive/negative checks in [`lib/native/resource/examples.hthr`](../../lib/native/resource/examples.hthr)).
3. **Clean path to Heather-in-Heather:** Today, the compiler runs the proved IR checker ([`lib/native/resource/check.hthr`](../../lib/native/resource/check.hthr)) on an outline of `Native::Code` ([`lib/native/resource/native_bridge.hthr`](../../lib/native/resource/native_bridge.hthr), proved to simulate `Native::Goes` in [`lib/native/resource/native_bridge_sound.hthr`](../../lib/native/resource/native_bridge_sound.hthr)), matching how `lib/native/owning/outline.hthr` + `proofs/outline_right.hthr` bridge `Native::Code` to `Places::Short`. Later, user-declared resource types simply attach a `Pcm` instance in Heather itself—no changes to K1, and no 30k-line elaborator rewrite.

---

## 7. Axiom and FFI surface (`.h`, `--rust`, `--contract`, and `--audit`)

When Heather imports (`extern C fn`) or exports (`heather build`) functions involving handles and state tokens, a clean, predictable baseline keeps C and Rust callers type-safe without inventing exotic ABI rules:

| Heather construct | SysV AMD64 ABI | Generated C99 (`.h`) | Generated Rust (`--rust`) | Assumptions & proofs |
| --- | --- | --- | --- | --- |
| **Erased state token** (`&mut CState`, 0 runtime bytes) | **0 registers** (omitted) | Omitted from C parameter list; documented in function comment as assumed capability/side-effect | Omitted in `pub mod raw`; surfaced in `/// # Safety` (or optionally a zero-sized `&mut Token` in wrappers) | Surfaced in `--contract`, `.note.heather`, and `proof.hthr`; disjointness between separate C tokens is an explicit `extern C` assumption unless audited. |
| **Content-carrying token** (`&mut Db`) | Lowered as its runtime payload (e.g. `Db *` or `struct Db *`) | Normal C parameter for the runtime payload; ghost fields omitted | Normal Rust parameter / wrapper; ghost fields omitted | Runtime payload layout proved via `c_abi/layout.hthr`; ghost invariants remain explicit assumptions or proved caller invariants. |
| **Pure opaque handle** (`Handle` / `Option<Handle>`) | 64-bit pointer register | `typedef struct Handle Handle;` + `Handle *` / `const Handle *` | Standard opaque `#[repr(C)] pub struct Handle { _data: (), _marker: PhantomData<(*mut u8, PhantomPinned)> }` + `*mut Handle` | Typed incomplete structs prevent mixing two distinct handle types in C and Rust; `Option<Handle>` checks `NULL` in `ForeignWrap`. |
| **Integer handle** (`struct Fd { raw: u32 }`) | Normal `u32`/`u64` scalar | `uint32_t` / `typedef` or single-field struct | Transparent/newtype `u32`/`u64` | Inspectable; no heap aliasing; sentinel checks explicit in Heather/wrapper. |
| **Inspectable / semi-opaque struct** | Pointer (`const S *` / `S *`) or SysV struct return | `struct S { ... };` (private opaque bytes as fixed array or opaque pointer) | `#[repr(C)] pub struct S { ... }` | Layout proved by `c_abi/layout.hthr`; C functions touching `S` are directly auditable for `[ptr, ptr + sizeof(S))` bounds via `heather inspect --audit`. |

### Connecting back to `heather inspect --audit`

With [`lib/native/object/foreign_checked.hthr`](../../lib/native/object/foreign_checked.hthr) and `heather inspect --audit` now in place, the axiom surface for `extern C fn` splits cleanly into two layers:
1. **Machine-safety layer (increasingly dischargeable with 0 axioms):** dual Intel+AMD decoding, System V ABI + callee-saved preservation, stack bounds, `OnlyWrites` containment within passed buffers / Tier-3 inspectable structs, and termination (or partial safety).
2. **Semantic / foreign-heap layer (explicitly assumed unless proved):** behavior inside C's private heap behind Tier-1 opaque handles, external OS/hardware effects, and functional input–output equivalence to a Heather specification.

---

## 8. Considerations beyond C FFI

Because world tokens and handles sit at the heart of Heather's programming model—not just C interop—four broader questions should stay in view as the design matures:

1. **Callbacks & reentrancy:**
   If a C function `qsort`, `sqlite3_exec`, or an event loop calls back into Heather while holding `&mut Token`, naive reentrancy would let the callback mutate the same token (or alias a parent handle) while the outer C frame still assumes invariants about it. Heather's closure model ([outside-world-design.md §8](outside-world-design.md#8-functions-that-take-a-function)) already separates plain `A → B` from stateful `Closure<S, A, B>`—the callback boundary needs to state explicitly which token state (if any) is lent *into* the callback versus held *by* the C caller across the callback.
2. **Concurrency, threads, and async:**
   Separate tokens map naturally to separate threads (disjoint capabilities), and `AnyOrder` ([outside-world-design.md §8](outside-world-design.md#8-functions-that-take-a-function)) already sketches commutativity. Sharing a token across threads (mutexes, atomics, lock-free queues) requires connecting token splitting/locking to `lib/x86/Thread`'s multicore model (beyond `Undisturbed`).
3. **Evolving `lib/std/world` itself:**
   Linux `StandardDisk` / `OpenedFile`, sockets, `epoll`, timers, and `Growing` memory are the best dogfooding testbed inside Heather itself. [`lib/std/world/multi_disk.hthr`](../../lib/std/world/multi_disk.hthr) exercises both Pattern A (`MultiDisk` + `FileHandle` with ghost `Tickets` PCM conservation) and Pattern B (`SplitDisk` + `SplitFile` matching `Proceeds`'s `About::apart`, composing directly with generic `copy`).
4. **Error-path ergonomics (`?`, `defer`, fallible `close`):**
   Linearity only feels good in day-to-day code if cleanup on error paths is ergonomic (`defer`, `defer for h in handles { ... }`, and clear diagnostics when a fallible `close` returns an unchecked `Result`).

---

## 9. Agreed surface & API decisions (2026-12-31)

1. **Surface syntax — Option B (types say *whether* it is linear; signatures say *who* it depends on / pins):**
   - Resource types opt in with `linear struct` / `linear inductive` (propagating structurally to any struct, enum, or `List` holding a linear field). **No lifetime parameters (`'a`) appear in K1 types**, so `Read`, `Files`, `copy`, and proofs stay completely ordinary.
   - Clean defaults mean standalone linear handles need **zero signature keywords**: by-value linear parameter = `consume`, `&T`/`&mut T` = `borrow`, returning a linear type = `fresh`.
   - Mode keywords appear only on the rare routines that express parent–child splitting, pinning, or forwarding:
     - `split(parent)` / `merge(parent)` on open and close operations (`SplitDisk::open_read` / `SplitDisk::close_read`)
     - `steady` on `&mut steady T` + `pin(target)` / `unpin` on address-stability guards (`register` / `unregister`)
     - `forward` on linear identity/passthrough helpers
   - Polymorphic functions (`Option::map`, `Result::map_err`, `List::map`) accept linear instantiations when they use `T` linearly; functions that duplicate or drop `T` (`List::replicate`) require non-linear (`plain`) `T`.
2. **`defer` kept distinct from `apply`:**
   - `defer stmt;` (and `defer for x in xs { ... }`) is direct block-exit desugaring before every `return`, `?`, `break`, `continue`, and fallthrough — refusing discarded non-`Unit` results (e.g. a fallible writable `close` requires manual closing or explicit `defer let _ := ...`; see [defer-and-results-that-nobody-looks-at.md](../../issues/defer-and-results-that-nobody-looks-at.md)).
   - Keeping `defer` distinct from continuation-passing `apply f(...); rest` ([working-on-goals-design.md](working-on-goals-design.md)) avoids locking `&mut disk` inside an active callback frame when opening multiple files in sequence, avoids threading every extra `&mut` local through `Closure<S, ...>` in proofs, and supports flat `break`/`continue`/`for` loops over dynamic handle lists. `apply` remains complementary for result-transforming bracketed scopes (`with_transaction`, `with_arena`, `with_buffered`) and proofs.
3. **Dynamic linear collections (`List<Linear>`):**
   - A `List<LinearT>` (needed by `paste a b c` and multi-file tools) is itself a single linear obligation carrying the union of its elements' `deps` and `pins`.
   - In the IR (`lib/native/resource/`), empty creation uses `Op::pack(dst, [], tag, deps, pins)`, pushing an element uses `Op::absorb(bag, elem)` (consuming `elem` while keeping `bag`'s obligation shape fixed so loops still check in 1 pass), popping/draining one element uses `Op::extract(bag, dst, elem_ob)`, and finishing an empty collection uses `Op::unpack(bag, [])` (requiring the remaining PCM state to be `≈ d.unit`).
4. **Choosing a file model**
   - **Pattern B gives each open file its own channel.** On Linux, [`SplitDisk`](../../lib/std/world/split_disk.hthr) lends its input page to one `BufferedReadFile` at a time. That handle implements `Read`, and `WriteFile` implements `Write`. The [streaming copy](../../examples/world/file_copy.hthr) calls `copy(&mut src, &mut dst)` without borrowing the disk. Closing a reader returns `Unit`. Closing a writer returns `Result<Unit, Error>` so the caller can report a delayed failure.
   - **For many readers, share a scratch page.** `open_read` returns a `ReadFile` that takes the page as an argument to `read_into`, `read_line` or `copy_to`. The [paste example](../../examples/world/paste_files.hthr) keeps one such handle per column in a `RoomVec<ReadFile>`.
   - The same split model suits Windows file handles and WASI preopened directories. See `About::apart` and `About::file(n)` in [`Proceeds.hthr`](../../lib/x86/Thread/Proceeds.hthr). **Pattern A keeps a shared token** when one queue or transaction determines the order of requests, as with `io_uring`, Windows IOCP, `epoll`, `kqueue` and `About::together`. Both Linux file models use the existing [`Lent::disk`](../../lib/native/outside.hthr) at the program boundary.

---

## 10. Implementation progress, evidence, and known gaps

### Current status

| Component | Files | Status | Notes / Verification |
| --- | --- | --- | --- |
| Tier-0 & Tier-1 PCMs | [`pcm_ticket.hthr`](../../lib/std/algebra/pcm_ticket.hthr), [`pcm_footprint.hthr`](../../lib/std/algebra/pcm_footprint.hthr) | **Done (0 axioms)** | `Tickets::pcm`, `Footprint::pcm`, `TicketFootprint::pcm`; default & `--arena` K1 replay passed. |
| Unified 1-pass resource checker, dynamic linear collections & generic `Pcm<A>` soundness | [`syntax.hthr`](../../lib/native/resource/syntax.hthr), [`check.hthr`](../../lib/native/resource/check.hthr), [`semantics.hthr`](../../lib/native/resource/semantics.hthr), [`sound.hthr`](../../lib/native/resource/sound.hthr), [`examples.hthr`](../../lib/native/resource/examples.hthr) | **Done (0 axioms)** | `PcmProof::resource_sound`, `non_lifo_merge_sound`, `step_use_unpinned`, `Op::absorb`/`Op::extract` (`step_absorb_sound`, `step_extract_sound`); 37 `Refl()` positive/negative tests (incl. `paste` file-list & pin-list) + 3-tier PCM instantiations; default & `--arena` K1 replay passed. |
| Modular whole-program `CallSpec` composition | [`compose.hthr`](../../lib/native/resource/compose.hthr) | **Done (0 axioms)** | `Prog`, `ProgChecked`, `HeatherCallStep`, `ComposeProof::heather_call_preserves`, `prog_call_spec(depth)`, `program_resource_sound` (discharges Heather-to-Heather calls including self/mutual recursion, leaving `CallSpec` only on FFI/syscall leaves); verified recursive `Example::prog_tx` (`tx_session_tickets_sound`); default & `--arena` K1 replay passed. |
| `Native::Code` outliner bridge & `Native::Goes` simulation | [`native_bridge.hthr`](../../lib/native/resource/native_bridge.hthr), [`native_bridge_sound.hthr`](../../lib/native/resource/native_bridge_sound.hthr), [`asked.hthr`](../../lib/native/resource/asked.hthr) | **Done (0 axioms)** | Outlines typed `Native::Code` (`block`, `branch`, `repeat`, 1/2-way `call`) with preorder node IDs, per-jump `jump_at`, per-branch `branch_at`, and sound constant-`Op::flag` dead-branch elimination; proves `erasure_to_goes`, `outline_simulates`, `native_goes_resource_sound`, `native_goes_program_sound`, plus `Tickets::pcm` instantiations; default & `--arena` K1 replay passed. |
| Multi-file disk abstractions | [`multi_disk.hthr`](../../lib/std/world/multi_disk.hthr), [`split_disk.hthr`](../../lib/std/world/split_disk.hthr), [`channel.hthr`](../../lib/std/world/channel.hthr) | **Compiled Pattern B** | `multi_disk` compares the two models in Heather. Use `std::world::split_disk` in a Linux program. A file owns a channel, so each read or write borrows just that file. |
| **Track 1A — Core proof gaps** | [`syntax.hthr`](../../lib/native/resource/syntax.hthr), [`compose.hthr`](../../lib/native/resource/compose.hthr), [`native_bridge_sound.hthr`](../../lib/native/resource/native_bridge_sound.hthr) | **Done (0 axioms)** | All three gaps closed: (1) `Op::absorb`/`Op::extract` for `List<Linear>`, (2) modular `CallSpec` discharge for Heather-to-Heather calls & recursion, (3) `Native::Goes` ↔ `Runs` simulation & erasure theorems. |
| **Track 3 — Surface syntax, `defer`, `heather check`/LSP checker, `heather build` wiring & Linux CLI dogfooding** | [`resource.rs`](../../crates/elab-v2-arena/src/resource.rs), [`resource_check.rs`](../../crates/elab-v2-arena/src/resource_check.rs), [`leave.rs`](../../crates/elab-v2-arena/src/leave.rs), [`loops.rs`](../../crates/elab-v2-arena/src/loops.rs), [`resources.rs`](../../crates/k1-cli/src/build/native/resources.rs), [`asked.hthr`](../../lib/native/resource/asked.hthr), [`executables_with_resources.rs`](../../crates/k1-cli/tests/executables_with_resources.rs) | **Done (0 kernel changes)** | Contextual `linear struct`/`linear inductive`, Option B modes (`split(p)`, `merge(p)`, `steady`, `pin(p)`, `unpin`, `forward`), `register resource_primitive <path>;`, check-time linear resource checker + multi-span LSP diagnostics (`heather check` & `heather-k1-lsp`), multi-exit `defer` hoisting (`leave.rs` flat & nested `Leaving` joins) + automatic post-`while` negated-condition facts (`Loop::repeat_rule`), generic `RoomVec<LinearT>` lowering (`Native::unwrap_block`/`unwrap_slot_get` in [`slots.hthr`](../../lib/native/slots.hthr) + `Op::pack`/`Op::absorb`/`Op::extract`/`Op::unpack`), and `heather build` emitting kernel-checked whole-program `Compose::ProgChecked` + `PartProgramSound` certificates in `proof.hthr` with `[checked] resources` / `[presumed] resource-primitive` in `--contract`, `--note`, and `heather inspect --proof --notes` (zero change to non-resource builds). The Linux cases cover `cat`, simultaneous open files, streaming copy, `RoomVec<ReadFile>`, pin steadiness and refusals. |
| **Track 2 — C FFI handles & `--audit` bridge** | `extern C fn` / `.h` / `--rust` / `inspect --audit` | **Later** | Tier-1 opaque pointer handles, Tier-3 `#[repr(C)]` structs, auto-discharging `Footprint`/`OnlyWrites` from `--audit`. |

### Remaining tracked gaps & subtleties
1. **Closed `Native::Lent` enum.** [`InFiles`](../../lib/native/owning/files.hthr) implements dynamic file channels over the existing `Lent::disk`. The six fixed subsystems in [`outside.hthr`](../../lib/native/outside.hthr) remain unchanged. Extensible C subsystems are a separate question.
2. **Multi-way (>2 exit ways) calls in `Native::Resource::Code`:** [`outline_call`](../../lib/native/resource/native_bridge.hthr) and [`CallGoesWithPcm`](../../lib/native/resource/native_bridge_sound.hthr) currently cover 1-way (`Code::call`) and 2-way (`Code::call2`, e.g. `Result`/`Option`) `Native::Code::call` sites (0-way calls cannot return). Supporting `≥3`-way enum-returning calls directly without an intermediate tag match is a straightforward generalization (`Code::call_many`) when needed.
3. **Default-kernel replay budget for `std::world`:** All of `lib/native/resource/` replays in seconds under both default and `--arena` kernels, while `lib/std/world/multi_disk.hthr` (and `disk.hthr` itself, ~6.4k entries due to `std::tactic::ground` + `BitVec`) requires `--arena` replay (~2.26s) under the default `scripts/capped` budget.
4. **Field-level precision on structs returned across functions:** Returning a struct `Both { f: SplitFile, g: PinGuard }` from a callee conservatively unions `deps`/`pins` under a single return mode unless optional field-level signature modes (`→ Both { f: split(disk), g: pin(timer) }`) are added later.

---

## 11. Global architectural audit & next waves (2026-12-31)

Stepping back across both the ELF/C-ABI/`--audit` stack ([`elf-design.md`](../native/elf-design.md)) and Track 1A + Track 3 above highlighted six concrete seams between our proved core and everyday ergonomics/trust boundaries:

1. **Check-time checking & source-level diagnostics (Done — Wave A):** [`resource_check.rs`](../../crates/elab-v2-arena/src/resource_check.rs) runs during `heather check` and `heather-k1-lsp` ([`worker.rs`](../../crates/k1-lsp/src/worker.rs)) with multi-span diagnostics naming source variables, binding sites, prior closes/pins, and leak exit points (including `?` early returns, discarded linear values, branch mismatches, wrong parents, pin steadiness, unregistered buggy primitives, and generic `RoomVec<LinearT>`).
2. **Closing untrusted Rust seams in [`resources.rs`](../../crates/k1-cli/src/build/native/resources.rs) (Done — Wave A):**
   - Elaborated `linear` types, `ResourceSig`, `Lends`, parameter metadata, and explicit `register resource_primitive <path>;` registrations are read directly from `k1-modules` (`Client::resource_summary()`) rather than re-parsing source ASTs.
   - Only explicitly registered `resource_primitive` functions may bypass body checking; every used primitive is surfaced as `[presumed] resource-primitive <name>` alongside `[checked] resources` in `--contract`, `--note`, and `heather inspect --proof --notes` (while non-resource builds remain byte-for-byte unchanged).
   - `heather build` emits a composed whole-program `Compose::ProgChecked` + `PartProgramSound` certificate ([`asked.hthr`](../../lib/native/resource/asked.hthr)) in `proof.hthr` discharging Heather-to-Heather calls and recursion down to the declared primitives.
   - Generic `RoomVec<LinearT>` (`new`, `push`, `pop`, `pop_back`, `drop_empty`) lowers `Slots<A, n>` for [word-sized items](../../lib/native/slots.hthr) and [descriptors paired with a channel](../../lib/native/channels.hthr). It verifies ownership via `Op::pack`/`Op::absorb`/`Op::extract`/`Op::unpack` without bespoke wrapper types.
3. **Independent Linux files (Wave B).** [`SplitDisk`](../../lib/std/world/split_disk.hthr) returns linear `ReadFile`, `WriteFile` and `BufferedReadFile` handles. Only opens and closes require the parent. The buffered reader borrows its own page, so a [streaming copy](../../examples/world/file_copy.hthr) can open the destination while the source remains open. Use `RoomVec<ReadFile>` for a [dynamic collection](../../examples/world/reverse_files.hthr). This replaces the former descriptor and descriptor-list modules. [`StandardDisk`](../../lib/std/world/disk.hthr) keeps its single-reader interface with a linear `OpenedFile`.
   - The [handle proofs](../../lib/std/world/split_disk_right.hthr) identify the name and mode of each open attempt, including retries. They show that successive opens receive distinct channel slots, that `copy` preserves both handles on every exit, and that closing one file returns its history to its slot and leaves every other slot alone.
   - [`InFiles`](../../lib/native/owning/file_code.hthr) lowers channels and blocks of handles before heap placement. A slot contains just its descriptor at runtime. `Slots::take` transfers ownership out and leaves the logical slot empty.
   - [`close_reads`](../../lib/std/world/read_files.hthr) drains a `RoomVec<ReadFile>` on its disk. Initially the vector carries the empty obligation, so deferred cleanup works even when the first open fails. A vector holding readers must return to their parent. The [paste example](../../examples/world/paste_files.hthr) temporarily moves the files between two vectors and restores the order even on a read error. The [checker examples](../../lib/native/resource/examples.hthr) cover the empty transfer and the rejection of a different parent.
   - [`files_right`](../../lib/native/owning/proofs/files_right.hthr) connects the independent reply streams to the Linux disk transcript. [`keeps_with_files` and `keeps_with_files_on_linux`](../../lib/native/owning/program_with_files.hthr) cover programs without and with heap placement. `Outcome::ordered`, `Outcome::replayed` and `Outcome::recorded` show when each channel can be used, reconstruct the Linux requests and replies, and identify the histories in the returned pool. The resource checker reports trusted split and merge signatures as `[presumed] resource-primitive` in the contract.
4. **`defer` multi-exit duplication (Done — Wave A):** [`leave.rs`](../../crates/elab-v2-arena/src/leave.rs) hoists multi-exit `defer` bodies into a single post-body cleanup block via flat and nested `Leaving` joins (avoiding duplicated loop/cleanup bodies across `?`/`return`/`break`/`continue`), and [`loops.rs`](../../crates/elab-v2-arena/src/loops.rs) records `Loop::repeat_rule` post-`while` negated-condition proofs for `omega` so `files.drop_empty(by omega);` after `while 0 < files.len` discharges automatically.
5. **Joining the two pillars (Track 2 — C FFI handles & `--audit` in `heather build`):** Wiring `heather inspect --audit` ([`foreign_checked.hthr`](../../lib/native/object/foreign_checked.hthr)) into `heather build` to discharge `extern C fn` memory-safety axioms, and adding opaque handles (`FILE*`), erased/content-carrying state tokens, and Tier-3 `#[repr(C)]` structs across `extern C fn`, `.h`, `--rust`, and `Native::Resource::Bridge`.
6. **Build turnaround time:** Re-proving shared `std`/`cli`/heap routines on every executable build ([`library-routines-are-proved-again-in-every-program.md`](../../issues/library-routines-are-proved-again-in-every-program.md)) dominates native test latency; tracked alongside ongoing compiler performance work.

### Active execution order
- **Wave A (Hardening Track 3 — Done):** #1 (check-time resource checker + pretty multi-span diagnostics), #2 (close `resources.rs` metadata/`resource_primitive`/`ProgChecked` seams + generic `RoomVec<LinearT>` `absorb`/`extract`), and #4 (multi-exit `defer` hoisting + post-`while` `Loop::repeat_rule` facts).
- **Wave B (Compiled Pattern B files)** covers #3, including Linux `open_write` and `write_file`, the checked file pass and native linear file handles.
- **Wave C (Track 2):** #5 (C FFI handles/tokens & `--audit` discharge in `heather build`).
