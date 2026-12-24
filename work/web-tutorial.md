---
title: Get from a browser link to a first working proof
reviewed: 2026-12-23
---
## Done when
You can open a lesson on a phone or laptop, edit a proof, see why it failed and finish the exercise without installing Heather. Coming back to the lesson is quick.

## Evidence
The page and four of its five worlds don't work with today's checker. The WebAssembly module was built from `crates/web`, which is gone, and those worlds use the old proof syntax. `propositions.hthr` still checks as it was. The earlier page had playable levels and fetched library files as needed, so its design is known to work.

## Remaining
Build the checker for the browser again, port the other four worlds, and then try the first lesson on a fresh browser and on a phone. Find out whether the wait is in downloading, starting Heather or checking the proof.

## Resume
Port `web/worlds/natural_numbers.hthr` first. That needs no browser: `heather check` says what's wrong, and `propositions.hthr` shows the style. Its goal texts depend on `?goal`. Then try `cargo build --target wasm32-wasip1` on `crates/elab-v2-arena` and `crates/k1-modules` and note what stops it.

## Handoff
See [[k1-legacy-examples-and-web]], [[wasm-build]], [[web-tutorial-worlds]] and [[wasm-module-size-and-startup]]. `docs/infrastructure/web-build-design.md` has the decisions that still hold: the target, the interface to the page, and checking in a worker. The old module is `git show legacy-final-2026-12:crates/web`. `scripts/web-build` still names it.
