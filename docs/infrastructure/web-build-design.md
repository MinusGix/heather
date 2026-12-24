# Heather in the browser: the WebAssembly build and the web editor

> **History.** This describes the toolchain before 19 December 2026 (tag `legacy-final-2026-12`).
> `crates/web` and `scripts/web-build` are gone, and the page is not built today ([wasm-build](../../issues/wasm-build.md)).

Status: first round landed 2026-12-09 (`crates/web`, `web/`,
`scripts/web-build`). The open directions are in
[wasm-build](../../issues/wasm-build.md) and the issues it links; this doc
describes what exists and why it is shaped that way.

## 1. What it is

Heather's checker, compiled to WebAssembly, running in a Web Worker behind
a page with an editor, an infoview (goals and messages) and tutorial
*worlds*: sequences of levels in the manner of Lean's Natural Number Game.
Nothing runs on a server; the page is static files.

```
web/dist/
  index.html, app.js, style.css   the page (web/src/app.js)
  worker.js                       the checker's thread (web/src/worker.js)
  heather.wasm                    crates/web for wasm32-wasip1
  worlds/*.hthr, worlds/index.json
```

Build and serve:

```bash
scripts/web-build                       # release module + page into web/dist
python3 -m http.server -d web/dist 8000
node web/test/progress.mjs              # the gating rules (no module needed)
node web/test/smoke.mjs                 # the module, driven as the page drives it
node web/test/browser.mjs               # the page in headless Chromium (Playwright)
```

## 2. The pieces

| Piece | Where | What it does |
|---|---|---|
| Session | `crates/web/src/lib.rs` | Modules held in memory by name; a check resolves the root's import closure among them, elaborates it on a fresh prelude elaborator, and reports diagnostics with byte, UTF-16 and line/column positions and structured goals. |
| World format | `crates/web/src/world.rs` | Parses a tutorial world (§4) and assembles a level's checked text from the player's body. |
| Protocol | `crates/web/src/host.rs` | The request/answer protocol over two byte buffers, as safe Rust; tested natively. |
| Exports | `crates/web/src/exports.rs` | `#[unsafe(no_mangle)]` forwarders to the protocol, built for WebAssembly only. |
| WASI shim | `web/src/wasi.js` | The ~16 WASI preview-1 calls the module imports: clock, randomness, empty environment, stdout/stderr; the rest answer `ENOSYS`. |
| JS API | `web/src/heather.js` | `Heather` (one module instance) and `HeatherHost` (replays state onto a fresh instance after a trap). Runs unchanged in Node. |
| Page | `web/src/app.js`, `web/index.html` | CodeMirror 6 editor, infoview, world and level navigation, progress in `localStorage`. |

## 3. Decisions

### 3.1 `wasm32-wasip1`, not `wasm32-unknown-unknown`

Both targets compile the elaborator (`cargo check` passes on both). The
difference is at run time: `wasm32-unknown-unknown` has no clock, and
`std::time::Instant::now()` *panics* there. The elaborator reads the clock
on every phase entry (`crates/elab/src/stats.rs`), in `module_pass`, the
kernel pool and the probe deadlines, so that target would need every call
site moved behind a shim (or `web-time` plus `wasm-bindgen`). WASI gives the
module a clock, an environment and stderr through imports that a 200-line
first-party shim provides, and the code runs unchanged. WASI also keeps the
door open to building the C dependencies with wasi-sdk later
([wasm-sat-solver](../../issues/wasm-sat-solver.md)).

### 3.2 A raw export ABI, not `wasm-bindgen`

The protocol is small (a dozen calls, strings in, JSON out), so it is two
buffers and `extern "C"` functions (`host.rs` describes it). That keeps the
crate at zero external dependencies, keeps the JS side readable, and avoids
pairing a `wasm-bindgen` CLI version with the crate's. The cost is one
module with `#[unsafe(no_mangle)]`, under the workspace's usual
`deny`-plus-one-`allow` pattern (as `crates/cache`, `crates/cli`).

### 3.3 What a WebAssembly build leaves out

Gated on `target_family = "wasm"`, one place each, all outcome-neutral or
loudly refused:

- **CaDiCaL** (`crates/sat`): C++, no C library to build against. `solve`
  answers `SatError::Unavailable`; the `Sat` host request turns that into a
  refusal naming the build. The solver is an untrusted oracle, so nothing
  that checks elsewhere checks differently here; only SAT-decided goals
  (`bv_decide`) are refused.
- **mimalloc** (`crates/elab-lib`, `crates/elab-unit`): C. The module keeps
  Rust's own allocator.
- **The untrusted machine for tactics** (`crates/elab/src/host.rs`,
  `Evaluation::DEFAULT`): it runs on a thread of its own, and WASI preview 1
  has no threads. Tactic trees run on the kernel's evaluator, which the
  machine falls back to on any failure anyway, so only the speed differs.
  The machine's other users (`heather_run::Session`) already fall back when
  a thread cannot be spawned.
- **Kernel workers**: the session sets one worker, which spawns nothing
  (`crates/elab/src/pool.rs`).
- **64-bit layout assertions**: the `const` size checks written for 64-bit
  pointers are under `#[cfg(target_pointer_width = "64")]`, as
  `crates/kernel/src/value.rs`'s and `crates/run`'s already were.

The module's stack is 16 MiB (`scripts/web-build`, `-zstack-size`), against
the 1 MiB WebAssembly default; a native main thread has 8 MiB.

### 3.4 The session caches the import prefix

A check elaborates the prelude and the root's imports, then the root. The
elaborator after the imports is kept, keyed by the imports' names and
sources, and cloned for the next check with the same imports, so typing in
a buffer re-elaborates the buffer only. This is the in-memory analogue of the
CLI's semantic images, without their persistence.

The library comes as those images
([wasm-library-images](../../issues/wasm-library-images.md)).
`scripts/web-build --library <roots>` checks the roots with the native
`heather check --cache`. `heather web-bundle` then writes
`web/dist/library`: each closure module's source, its image (the `.hmi` the
store holds for that exact source), and `library.json`, which lists each
module's imports as the CLI's loader resolved them (leading imports, the
modules its qualified paths name, and the implicit `common`).

The worker reads only `library.json` at start and gives the session each
module's imports, so the session knows every bundled module by name before
it has any source ([wasm-library-lazy-fetch](../../issues/wasm-library-lazy-fetch.md)).
A check whose closure reaches modules with no source yet checks nothing
and answers `missing`: all of them at once, in dependency order, walked
through the manifest's imports. `HeatherHost` fetches those modules'
sources and images and runs the check again, so resolution stays in Rust
and one round of fetches serves a check. The files are named by a hash of
their bytes (`sources/<module>.<hash>.hthr`), so the worker keeps them in
Cache Storage across visits and reads them from there before the network.
Each visit revalidates the manifest alone, and the worker drops kept files
it no longer names.

A manifest retains both edges of a mutual import. The bundle writer and
the session use the same strongly connected component ordering. Dependencies
between groups come first. The session checks the sources of a mutual
group together, even when image trust is enabled. Declarations from the
group can interleave, so an image that requires a contiguous range for one
of those modules must fall back to source.

A check replays an import's image instead of
elaborating it (`crates/web/src/images.rs`) when all of these hold:

- its world record's modules are loaded already, in its dependency
  identity's order;
- its key is the key of the source the session shows;
- its replay re-checks in the kernel, since a page has no verdict store and
  an image is downloaded input.

An image was built over its own canonical world, so it is moved here by
module. A refused image falls back to source, and `Session::loads` says
why, and how long each phase took. Buffers follow the loader's rules too,
so with `common` in the bundle every playground buffer imports it
implicitly, as on the command line. A tutorial level does not: it imports
what its world's `import` lines name and nothing else, neither `common` nor
a module a qualified path names, which a player could otherwise write in a
body (`Session::check_level`). A world that builds its own numbers then
teaches with the prelude's tactics alone, and none of the library's lemmas
or automation solves a level early.

**Trusted first, verified after.** About nine tenths of a replay is the
kernel's re-check (§5), so the page splits it into two steps.

1. The checker's session trusts its images (`Session::set_trust_images`).
   It replays them under a gate that vouches for the replay and its
   statements only, never for a declaration a check elaborates. Its report
   lists the imports it `trusted`.
2. The page then asks a second worker, made the first time a report
   trusted anything, to `verify` those modules. That worker replays the
   same closure in the same order with the re-check, and keeps the result
   as its import prefix, so verifying the same imports again costs nothing.

Until the verifier agrees, the status line says "verifying the library…",
the banner does not call the buffer checked, and no level is marked
solved. If an image fails the re-check, the checker stops trusting images
and checks again. The buffer itself goes through the kernel in both
workers either way. The price is a second module instance's memory.

### 3.5 Checking off the page's thread

The module checks synchronously, so it runs in a module Web Worker. The page
debounces edits, coalesces checks so only the latest text is checked, and
restarts the worker if a check passes 60 s (the module cannot be interrupted
mid-check; [wasm-check-cancellation](../../issues/wasm-check-cancellation.md)).
`HeatherHost` replays the session's modules and world onto the fresh
instance, and does the same after a trap (a panic or stack overflow), turning
the trap into an error report that quotes the panic message from stderr.

## 4. Worlds

A world is one `.hthr` file under `web/worlds/`. It is an ordinary module,
so `heather check` checks it and `scripts/fmt` formats it; comments mark the
levels:

```text
//! # The natural numbers, from nothing     ← the world's title
//! Introduction (Markdown), any number of //! lines.

inductive MyNat { Z, S(MyNat) }             ← given code: everything outside a level

// @level Computation                       ← a level, and its title
// Its introduction (Markdown).
// @hint One hint per mark, shown one at a time; plain
// lines right after it continue it.
// @starter ?goal                           ← the body the editor opens with (default ?goal)
// @introduces rewrite                     ← new here: no earlier level may write it
// @forbid match                            ← not in this level
theorem add_zero(a: MyNat): add(a, Z) = a { ← the statement: through the first line ending in {
    refl                                    ← the reference solution
}                                           ← a line that is exactly } ends the level
```

`web/worlds/order.txt` lists the worlds in the order the page shows them.
Today that is propositions, natural numbers (addition), multiplication,
lists and proofs about programs, 49 levels in all. Each world builds what it uses from nothing or
imports it from another world, and imports no library module, so a level
checks over the prelude alone (§3.4).

**The world graph.** A world builds on another by importing it:
multiplication and lists both start with `import natural_numbers;`. The
import does two jobs. It brings that world's numbers, functions and every
level's lemma into scope, proved by the reference solutions, and it is the
edge the page draws. The page's session holds each world as a module named
by its file's stem. Before a world opens, the page gives the session every
world that world imports, directly or through others. A level's import walk
gives none of them the common prelude either (`Walk::implicit`), so
building on a world fetches nothing from the library. Heather's imports
are not transitive, so a world sees the lemmas of the worlds it imports
itself.

`web/build.mjs` reads the worlds through the built module (so it runs after
`scripts/web-build` has put `heather.wasm` in place). It writes
`worlds/index.json`: for each world its id, title, `requires` (its imports
that are worlds) and its levels' names, titles and statements. The page
reads the index before any world is opened, for these things:

- **The map**, the front page (`#map`, and a URL with no fragment): one
  node per world, in a column one past the deepest world it builds on,
  with an arrow from each world it imports, unless another import already
  leads there (`mapEdges`: programs imports natural numbers and lists, and
  lists imports natural numbers, so the map draws natural numbers → lists
  → programs and no arrow behind the lists node). Each node shows the
  player's progress (levels solved, kept in `localStorage`).
- **Gating**, by the rules in force (`web/src/progress.js`, pure functions
  tested by `web/test/progress.mjs`):
  - **Relaxed:** everything opens. A world whose prerequisites are
    unfinished is marked (muted on the map and in the navigation) and opens
    with a notice naming what it builds on and how far the player got
    there. The lemmas it uses are the reference solutions', so playing out
    of order loses nothing but the teaching order.
  - **Strict:** a world opens once every world it builds on is finished,
    and a level once every level before it in its world is solved, as in
    the Natural Number Game's regular rules. A closed world is a locked
    card, not a link. Its address shows the map with a notice. A closed
    level's address shows the first unsolved level, saying why, and
    neither adds a history entry. "Next level" waits for the level to be
    solved, and there is no "Show a solution" to skip with. What the
    player already solved reopens under either rules (a solved level, a
    world with a level solved), so switching to strict never locks a
    player out of their own work.

  The game picks the rules a player starts with in `web/worlds/game.json`
  (`"gating": "strict"` or `"relaxed"`; this repository's game is
  relaxed), carried to the page in `worlds/index.json`, which is now
  `{ gating, worlds }`. A player can change them under the map, and the
  choice is kept in `localStorage`. The page runs in the player's browser,
  so the gate guides the player; it cannot enforce. A course that must
  know who solved what needs a server to check the proofs again.
- **The inventory** (Unlocks, below) lists what the level unlocks. It ticks
  the lemmas the player proved, in this world or the one they come from.

The worlds test holds the graph to its rules. `order.txt` lists every world
once, each after the worlds it imports, which also rules out cycles. A world
introduces no word (see Restrictions below) that a world it builds on, however
far back, already introduced. No world has a library module's name, which
would shadow the module in the session.

A level is checked as the worlds its world imports, then everything before
its statement (the given code and every earlier level *with its reference
solution*), the statement, the
player's body and `}`. So a level may use every earlier level's lemma, and
the player's own earlier proofs do not matter. A body is a solution when it
checks and the parsed file still has exactly one item from the statement on,
the level's declaration (`Level::shape_error`): a body that closes the brace
to declare an `axiom` is refused.

The goal display is the elaborator's own, two ways. The goal at the cursor
comes from the info tree (docs/elaborator/info-tree-design.md): each check
records the expected type and context of every checked expression, and the
page asks the worker for the one at the cursor whenever it moves, and for the
type under the mouse on hover, with no new check (`goalAt`, `typeAt`). And a
`?name` hole that no `on` discharges is an `UnsolvedGoals` error carrying its
statement and context; the infoview lists those after the cursor's goal.
Both render as hypotheses over `⊢ goal`.

**Restrictions** are on the words a body writes, read by the lexer, so
words in comments and strings don't count. A word is a form (`match`,
`rewrite`, `calc`, `λ`, which `fun` and `⊢` also spell) or a name (a
lemma, a constructor). A word a level `@introduces` is unavailable in every
earlier level of the world. A level's `@forbid` holds for that level alone,
as "No induction needed" forbids `match`. A body that writes such a word
checks as usual, but it is not a solution: each use is an error at the word
(`Level::restriction_errors`), and the error names the level that
introduces it ("`match` is not available yet: the level "Induction"
introduces it"). The page shows a level's words above the statement ("New
here", "Not available here"). This is a check on the text, not on name
resolution. A world that imports a library could still reach a forbidden
lemma through a tactic that finds it by itself, so a world that restricts
names should import no automation. Today none imports anything.

**Unlocks and the inventory.** A lemma is *unlocked* at a level when it is
in scope there and the level does not hold it back. In scope means one of
these:

- an earlier level's lemma, from the next level on;
- a given declaration, from the first level whose statement comes after it
  in the file;
- anything of a world the world imports.

Holding back is the restrictions' own: a word a later level `@introduces`,
or one this level `@forbid`s. So `// @introduces add_comm` on a level
unlocks a given or imported `add_comm` there, and the lemma is locked
before. This is how a world can hand out given lemmas one level at a time
(propositions does the same with the given `Both` and the constructors of
`Either`).

`crates/web/src/inventory.rs` computes each level's inventory in three
parts:

- **moves**: the words introduced so far that are not declarations, such
  as `refl`, `rewrite`, `match`, `λ` and `sym`, with those of every world
  it builds on;
- **lemmas**: this world's, then each imported world's;
- **definitions**: the given code in scope, with an inductive's
  constructors that are still held back.

Each entry is new here, available, or locked (with the level that unlocks
it). "New" means introduced here, the lemma of the level just before, or
given code that comes into scope here. `Host::load_world` attaches the
inventories to the world's JSON, reading the imported worlds from the
session's modules, and the page renders them in the sidebar. Because locks
are the restrictions, the inventory and the checker cannot disagree. The
worlds test checks this level by level: every unlocked name, written alone
as a body, gets no "unbound name" and no restriction, and every locked one
is refused with the reason the inventory gives. As a negative control, the
next level's lemma is absent and reported unbound.

`crates/web/tests/worlds.rs` gates every world: the whole file checks, every
reference solution solves its level, every starter does not, and a `?`
starter shows a goal inside the player's body. Every introduced word is one
a solution from that level on writes, and every self-forbidden word is one
the world writes, so a misspelled mark fails the test instead of forbidding
nothing. `web/test/smoke.mjs` checks the
same through the built module.

### Writing a world

- Proofs by induction are recursive theorems over `match`: the recursive
  call on the smaller argument is the induction hypothesis.
- `cong(p)` anti-unifies against the goal as written and does not unfold
  definitions: a goal like `add(Z, S(k)) = S(k)` needs `rewrite add_succ(Z, k), …;`
  or a `calc` step `:= refl` first. Teach `rewrite` before `cong`.
- A world that imports library modules needs the page built with them
  (`scripts/web-build --library <roots>`, §3.4).
- To reuse another world's lemmas, import the world rather than restating
  them. Then add the world to `order.txt` after it.

## 5. Measured shape (2026-12-09, release module, Node 22)

- Module: about 15 MB uncompressed (no `wasm-opt`); 4.2 MB with gzip -9,
  2.9 MB with brotli at quality 11.
- Prelude plus a small buffer: tens of milliseconds; a level re-check with a
  cached prefix: single-digit to tens of milliseconds.
- `examples/readme/sums.hthr` with its 19-module library closure (`logic`,
  `nat`, `algebra`, `tactic`, `ring`, …) from source: about the native CLI's
  single-threaded CPU time, cold; a re-check of the buffer after that: under
  10 ms. Peak memory about 90 MiB.
- `import omega; import grind; import simp;` (a 33-module closure) from
  source: about 20 s cold against about 17 s of native wall time at eight
  kernel workers; a re-check of the buffer: about 13 ms. Peak memory about
  135 MiB.
- With `lib/std/data/sorting.hthr`'s 22-module closure bundled (7.4 MB of
  images, about 0.8 MB gzipped, and 0.7 MB of sources), `import sorting;`
  replays the closure, kernel re-check included, in about 1.1 s against
  7.9 s elaborating it from source, then re-checks in about 2 ms. A buffer
  without imports replays `common`'s 20-module closure on its first check
  in about 0.9 s. Fetched lazily, that first check needs `common`'s closure
  only, not the whole bundle.
- Where a replay's time goes, for `sorting`'s 22 images in Node: decoding
  about 80–100 ms, moving about 10–15 ms, and replaying, which is the
  kernel's re-check, about 750–1000 ms.
- In headless Chromium (2026-12-11, `node web/test/measure.mjs`, local
  server, the site bundle), the first answer and then when the library is
  verified:

  | buffer | first visit | reload |
  |---|---|---|
  | a level (prelude only) | 120 ms | 120 ms |
  | no imports (`common`'s 20 modules) | 330 ms, verified 1.0 s later | 280 ms, verified 1.0 s later |
  | `import omega` | 370 ms, verified 1.0 s later | 320 ms, verified 1.0 s later |
  | `import grind` | 500 ms, verified 2.4 s later | 390 ms, verified 2.4 s later |

  Before images were trusted first, the same answers took 1.2 s (no
  imports) and 2.6 s (`grind`). A reload fetches no library file, but it
  replays the images again: Cache Storage saves the download, not the
  replay. DevTools' CPU throttling slows the page's thread and not the
  worker's, so it is no stand-in for a phone (4× throttling left these
  numbers within noise).
- `wasm-opt` (binaryen 132): `-O2` takes the module from 15.5 MB to
  11.7 MB, but only from 2.90 MB to 2.80 MB as brotli and 4.28 MB to
  3.97 MB as gzip. Check and replay times did not move beyond noise. The
  build does not run it (it would add minutes for about 3% of the download).

## 6. Hosting the page elsewhere

`web/dist` is the whole site and every path in it is relative
(`heather.wasm`, `worker.js`, `worlds/index.json`), so it can be published
under a subpath of another site, such as a `/play/` on the project's own
domain, unchanged. What the host has to provide:

- **`application/wasm`** for `heather.wasm`, so the browser compiles it
  while it downloads (`WebAssembly.compileStreaming`). A host that says
  otherwise still works, a little slower: the worker falls back to
  compiling the whole buffer.
- **Compression.** The module is 15 MB as built and 2.9 MB as brotli; a
  host that negotiates `Content-Encoding` for `.wasm` is most of the first
  visit's cost. Content-hashed names with long cache lifetimes make every
  later visit free. The library's files are already named by their bytes
  and kept in the worker's Cache Storage (§3.4), so they cost only the
  first visit even on a host that caches for minutes, as GitHub Pages does.
  Where the host takes headers, `Cache-Control: immutable` on
  `library/sources/*` and `library/images/*` lets the HTTP cache do the
  same. `library.json` must not be cached long, since it names the current
  files.
- **Cross-origin isolation, for cancellation.** Stopping a check without
  losing the session
  ([wasm-check-cancellation](../../issues/wasm-check-cancellation.md)) needs a
  `SharedArrayBuffer`, which a page has only when it is served with
  `Cross-Origin-Opener-Policy: same-origin` and
  `Cross-Origin-Embedder-Policy: require-corp` (or `credentialless`).
  Hosts that take a headers file (`_headers` on Netlify and Cloudflare
  Pages) can set them; GitHub Pages cannot, and there a small service
  worker that adds them to its own responses (the `coi-serviceworker`
  pattern) is the usual answer. Isolated, the page hands its worker an
  `Int32Array` over a `SharedArrayBuffer` and sets it on every edit while a
  check runs; the module asks it through its one import,
  `heather.interrupted`, and the check stops with the session intact
  (`Elaborator::set_interrupt`). Without isolation the page still works: a
  check that runs too long is stopped by the watchdog, which restarts the
  worker and loses the cached imports. `web/test/browser.mjs` serves the
  page isolated and asserts it is.
- **Share links** keep the program in the fragment (`#code=…`), which no
  request carries, so they need nothing from the host.

The build belongs in this repository's CI, which has the toolchain and the
library the page bundles; the site's repository should take a built
`web/dist` (a release artifact of a commit) rather than build Heather
itself, so the published page names the commit it was built from.
`.github/workflows/web.yml` does that on every master push that touches
the page, the library or the crates: `scripts/web-build --site`, the Node
smoke test and the Chromium end-to-end test, `web/test/measure.mjs`'s table
in the run's summary, and `web/dist` as the artifact `heather-web-<commit>`.
The site's library is the closures of `web/library-roots.txt`.
