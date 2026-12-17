---
title: Get from a browser link to a first working proof
reviewed: 2026-12-17
---
## Done when
You can open a lesson on a phone or laptop, edit a proof, see why it failed and finish the exercise without installing Heather. Coming back to the lesson is quick.

## Evidence
The tutorial already has playable levels, and the browser fetches library files as needed. We have startup measurements for Chromium. We still need to see what a first visit feels like on a phone.

## Remaining
Try the whole first lesson on a fresh browser and again with a warm cache. Find out whether the wait is in downloading, starting Heather or checking the proof. Check which imports actually work.

## Resume
Build with `scripts/web-build --site`. Trace a real lesson through the worker alongside `web/test/measure.mjs`. Retest historical exclusions in `web/library-roots.txt` before assuming those source failures persist.

## Handoff
See [[web-tutorial-worlds]], [[wasm-module-size-and-startup]] and `docs/infrastructure/web-build-design.md` §5. Record actual device and browser. Desktop throttling misses worker costs.
