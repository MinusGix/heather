---
title: Semantic module images in the browser instead of elaborating the library from source
status: closed
labels: [wasm,web,cache,images]
area: infrastructure
created: 2026-12-09
updated: 2026-12-09
---

In the browser every check of a buffer that imports the library elaborates
its closure from source on first use ([[wasm-library-bundle]]). For a
`sums.hthr`-sized closure that is seconds; for `import tactics;` it is most
of the library. The CLI avoids exactly this with semantic module images
(`docs/infrastructure/semantic-module-images-design.md`): the elaborated
world, written once and replayed, with kernel re-checking or a vouching
cache.

## What it would take

- **Ship images**: `scripts/web-build` writes the images of the library
  modules the page offers, built by the native CLI (the format is the
  same on both; check that nothing in it is pointer-width or endianness
  dependent, since wasm32 is 32-bit little-endian).
- **Replay without threads**: image decode runs on dedicated big-stack
  threads (`crates/elab/src/module_image.rs`, `run_on_decode_stack`,
  `DECODE_THREAD_STACK`), and WASI preview 1 has no threads. Decode on the
  calling thread inside the module's 16 MiB stack, or raise the stack for
  that, and measure what depth decode needs.
- **Trust**: replay re-checks bindings in the kernel, which is the property
  the page needs (a downloaded image is untrusted input). Keep it; the
  vouching declaration cache has no place in a browser.
- **Fetch lazily**: an image per module, fetched when an import needs it,
  cached by the browser (HTTP cache or IndexedDB keyed by the image's hash).

## What it assumes from elsewhere

- **[[wasm-build]]** owns the session. Assumed here: only that the session
  can start from an elaborator other than a fresh prelude one.

## Log

- 2026-12-09: audited and measured, with the groundwork in; the session's
  loader is next.
  - **Portable.** The image bytes hold nothing tied to pointer width,
    endianness or the host. Lengths are u64 LE read back through
    `usize::try_from`. Pointers are only in-process memo keys. No paths,
    times or process ids are stored, and the x86 SHA-256 path gives the same
    digest as the portable one. A key covers the format, module, source,
    lint profile and dependency interfaces, not the build or target. The
    one truncating read (`WorldRecord::decode`, `u64 as usize`) now
    saturates, so a 32-bit target refuses an overflowing count rather than
    wrapping it.
  - **No threads.** The decode paths that always spawn a big-stack thread
    (a lazy declaration over 512 nodes, `relocate_events`, a sealed proof's
    load) and the decode worker run on the caller's stack under
    `cfg!(target_family = "wasm")`. The module links a 16 MiB stack
    against the decoder's 9 MiB at the default depth. Natively they still
    spawn, because a lazy decode can start deep inside elaboration.
  - **Bytes, not files.** `ModuleImageCache::decode` is `load` without the
    file read, and `heather-cache` builds for `wasm32-wasip1`.
  - **Measured** natively on `lib/std/data/sorting.hthr`'s 22-module
    closure:

    | | time |
    |---|---|
    | elaborate from source | 7.9 s |
    | replay, kernel re-checking every declaration | 0.61 s (decode 57 ms, recheck 358 ms) |
    | replay vouched for by the verdict store | 0.07 s |

    The re-checked replay is what a page gets, since it has no verdict
    store, and it is still about 13 times faster than elaborating. The
    images are 7.6 MB raw and 0.82 MB gzipped, against 0.64 MB of source
    and a 15 MB module.
  - **The loader, planned.** Replay re-checks everything, so a wrong map
    can only fail, never mislead. That lets the session move an image by
    module name rather than recompute the CLI's keys:
    1. Read the image's world record (`WorldRecord::modules`, `base`);
       every module it names must already be loaded.
    2. Check `ModuleDependencyIdentity` against those modules' interface
       hashes, in the record's order; on a mismatch, fall back to source.
    3. Decode the image over a stand-in prefix of `base` bindings.
    4. Relocate it with a move map: old ranges are the prelude, then each
       record module's binding count; new ranges are the session's world.
    5. `replay_module_delta`.

    A module checked from source has no interface hash unless it is
    elaborated through `elab_module_delta`, so images above it fall back
    to source too. Images with expected refusals, or built over a
    tactic-only world, are skipped.
  - **The bundle.** Plan: `heather check --cache --cache-dir D` over the
    modules the page offers, then copy each module's image, found through
    its `.src` pointer (`SourceKey::for_source`), with a manifest of name,
    source and image. The page fetches them lazily (HTTP cache, or
    IndexedDB keyed by content hash), and the session takes them through
    a `heather_set_image(name)` export.
- 2026-12-09: The loader and the bundle are in.
  - **Session.** `Session::set_image` takes an image, and the session
    replays it (`crates/web/src/images.rs`) when two things hold. Its world
    record's modules, after the CLI's `<base>` (the prelude), must all be
    loaded already, with interface hashes, in the record's order, and they
    must equal its dependency identity. Its key must be this source's key
    over those dependencies. It is then moved by module and replayed, which
    re-checks it in the kernel. Anything else is refused with a reason
    (`Session::loads`), and the source is checked instead.
  - **Bundle.** `heather web-bundle --cache-dir D -o OUT <roots>` writes
    each module's source and image, found through the store's `.src`
    pointer, and `library.json` with each module's imports as the loader
    resolved them. Those imports include qualified-path modules and the
    implicit `common`, which the session's own walk now also follows for
    buffers. `scripts/web-build --library <roots>` builds the images with the
    native CLI and ships the bundle; the worker loads it at start.
  - **Tested.**
    - `crates/cli/tests/web_bundle.rs` covers a world that needs a move, an
      edited source, a damaged image, and `sorting`'s real closure.
    - `web/test/smoke.mjs` replays the bundle in the wasm module.
    - `web/test/browser.mjs` passes with the bundle shipped.
  - **Measured** in Node: `import sorting;` replays its 22 images in 1.1 s
    against 7.9 s elaborating from source, then checks in 2 ms.

  What remains (fetching by import, caching across visits, which bundle the
  site ships) is [[wasm-library-lazy-fetch]].
