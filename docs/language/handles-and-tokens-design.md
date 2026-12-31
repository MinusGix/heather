# Handles, state tokens, and resource linearity

Status: **design analysis & open exploration (2026-12-30)** — records shared analysis, tradeoffs, and open design questions from reviewing Heather's Linux `Thing` model alongside stateful C FFI, inspectable handles, dynamic splitting/lifetimes, pinning, and compiler-proved resource linearity. Nothing here commits to final surface syntax yet; it is a reference for future language, ownership, and FFI design rounds.

Related documents:
- [Programs and the outside world](outside-world-design.md) — Heather's current `Thing` / `&mut` / `Proceeds` model for Linux programs.
- [Ownership for the new compiler](ownership-k1-design.md) — place-based references, `Apart`, and proved ownership checking in `lib/native/owning`.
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
   `StandardDisk::open` moves `self.raw` (`LinuxDisk`) and `self.page` into `OpenedFile` and sets `busy = true`, and `disk.close(file)` hands them back. Because the subsystem owns a single `Thing` and a single 4 KiB scratch page, a program can only hold **one file open at a time**. That blocks `copy(src, dst)`, `paste a b c`, multi-socket servers, and multiple simultaneous database cursors/statements. (At the machine level, `Proceeds` already models multiple files via `About::file(n)` and `Numbers`, but the surface `StandardDisk` representation does not expose multi-handle ownership.)
2. **Closed set of `Lent` and `Request` kinds:**
   [`Linux::Request`](../../lib/std/world/thing.hthr) and [`Native::Lent`](../../lib/native/value.hthr) are closed inductive types hardwired into the compiler. That fits Linux's fixed syscall table, but cannot scale to open-ended C libraries or user-defined stateful subsystems without modifying the compiler for each library.
3. **Prophecy streams (`answers: List<Reply>`) and awkward edge-case laws:**
   Encoding external nondeterminism as a pre-recorded list of future replies (`Thing.answers`) works for adversarial byte streams, but carries real friction:
   - **Weirdness around edge cases:** Laws such as `TakesPart`, `Gives`, `Renames`, signal-termination measures (`left`), empty-answer padding (`[] => word 0`), and `Error::impossible` guards are subtly coupled to the prophecy encoding, and subtle OS edge cases (e.g. concurrent modification of a directory, partial/short I/O, fd reuse, signals during `close`) remain tricky to formalize either way—prophecy does not actually eliminate those edge-case headaches.
   - **Inverted fit for stateful libraries:** For an in-process stateful abstraction (a C hash map, B-tree, SQLite connection, compressor, or allocator), threading a prophecy list of future replies feels artificial. What proofs actually want is an **abstract state-transition model** (an opaque state type whose operations satisfy algebraic or relational laws, e.g. `get(put(m, k, v), k) = Some(v)`), reserving external nondeterminism for operations that genuinely observe an external adversary (I/O, clocks, randomness, OS allocation failure).
4. **Cross-resource ordering & hidden C global state:**
   As [outside-world-design.md §10](outside-world-design.md#10-costs) notes, splitting two resources early prevents stating ordering between them without re-bundling (`Terminal`, `Logged`, `Beside`). Real C libraries routinely have parent–child dependencies (`sqlite3_stmt` depends on `sqlite3`; `SDL_Texture` depends on `SDL_Renderer`) and hidden shared globals (`errno`, `malloc` heap, global PRNG/OpenSSL state).
5. **Forgetting to close handles across `?` and early returns:**
   Currently `StandardDisk` only notices an unclosed file because `OpenedFile` stole `disk`'s `Thing` + `page`. Any handle that does not steal its parent token (sockets, `malloc`, `sqlite3_stmt`, locks) can be silently dropped, especially along `?` early-return paths ([defer-and-results-that-nobody-looks-at.md](../../issues/defer-and-results-that-nobody-looks-at.md)).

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

## 6. Axiom and FFI surface (`.h`, `--rust`, `--contract`, and `--audit`)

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

## 7. Considerations beyond C FFI

Because world tokens and handles sit at the heart of Heather's programming model—not just C interop—four broader questions should stay in view as the design matures:

1. **Callbacks & reentrancy:**
   If a C function `qsort`, `sqlite3_exec`, or an event loop calls back into Heather while holding `&mut Token`, naive reentrancy would let the callback mutate the same token (or alias a parent handle) while the outer C frame still assumes invariants about it. Heather's closure model ([outside-world-design.md §8](outside-world-design.md#8-functions-that-take-a-function)) already separates plain `A → B` from stateful `Closure<S, A, B>`—the callback boundary needs to state explicitly which token state (if any) is lent *into* the callback versus held *by* the C caller across the callback.
2. **Concurrency, threads, and async:**
   Separate tokens map naturally to separate threads (disjoint capabilities), and `AnyOrder` ([outside-world-design.md §8](outside-world-design.md#8-functions-that-take-a-function)) already sketches commutativity. Sharing a token across threads (mutexes, atomics, lock-free queues) requires connecting token splitting/locking to `lib/x86/Thread`'s multicore model (beyond `Undisturbed`).
3. **Evolving `lib/std/world` itself:**
   Linux `StandardDisk` / `OpenedFile`, sockets, `epoll`, timers, and `Growing` memory are the best dogfooding testbed inside Heather itself. Fixing `StandardDisk`'s single-file limitation with token-owned handles (and later testing `paste a b c` and `copy(src, dst)`) exercises every piece of this design without needing C first.
4. **Error-path ergonomics (`?`, `defer`, fallible `close`):**
   Linearity only feels good in day-to-day code if cleanup on error paths is ergonomic (`defer`, `defer for h in handles { ... }`, and clear diagnostics when a fallible `close` returns an unchecked `Result`).

---

## 8. Summary of current alignment and open questions

### Broadly agreed direction
- Keep **"Things, not a single global `RealWorld`"** and keep K1 non-linear.
- Fix the **single-handle bottleneck** (`StandardDisk`) and remove the **closed `Lent`/`Request` bottleneck**.
- Support **user-definable state tokens** that are *usually* erased (0 bytes) but may carry **runtime content** when needed, with ghost/proof fields erasing uniformly.
- Support the **three-tier handle spectrum** (opaque pointer, inspectable integer handle, inspectable/semi-opaque `#[repr(C)]` struct) and eventually **pinning** for address-stable structs.
- Use **token-owned handles** as the straightforward default for multi-handle subsystems.
- Keep **linearity as a language/compiler property backed by automatically generated K1 proofs**, rather than adding linear types to K1.
- Move away from requiring prophecy streams everywhere when an abstract state-transition or relational specification is cleaner.

### Open design questions to revisit before implementing
1. **Dynamic token splitting & lifetimes:** Can scoped borrows (place + `Apart`) and unscoped linear token splits share one clean surface/algebra, and which concrete programs (`copy`, `paste`, multi-threaded sockets, arenas) actually need splitting vs. token-owned handles?
2. **Ghost-state proof synthesis for linearity:** What is the smallest, fastest K1 proof shape for automatically certifying "every locally opened handle was closed or returned on every exit path" (ticket multiset vs. structural linear-consumption witness)?
3. **Pinning rules in `lib/native/owning`:** What is the simplest place-level invariant for pinning that prevents relocation while live without complicating non-pinned code?
4. **Token/handle syntax & C ABI boundary:** Concrete syntax for declaring user tokens, opaque handles, inspectable C structs with private regions, and how `heather build` bridges `--audit` certificates to discharge `extern C fn` ABI/write-frame obligations automatically.
