---
title: Install Heather v0.1 and run your first program
reviewed: 2026-12-23
---
## Done when
Someone new to Heather can follow one page on a fresh Linux machine, check a proof, change the program and run the result. They can start their own file outside the Heather checkout and import the standard library.

## Evidence
The README shows how to build Heather from source and run examples in the repo. `heather new hello` makes a project anywhere, and its first check takes about a second.

## Remaining
Try the whole thing from a new user’s account. Decide what to ship together, make long waits understandable and tell people up front which parts of Heather are ready to use in v0.1.

## Resume
Walk through “Trying it” in `README.md` on x86-64 Linux without a populated cache. Repeat from an unrelated directory with a small edited example. Record missing tools, library discovery, time to first result and the second run.

## Handoff
Minus wants a usable, impressive first release ahead of longer-term work like ML. [Projects](../docs/infrastructure/projects-and-packaging-design.md) work outside the checkout, with a transcript and the decisions for Minus (§6). `scripts/package-release` and `scripts/warm-release-cache` still build `heather-cli`, which is gone, so no release can be made with them. An install is the program and `lib`, copied. The packaging format is open. Compare the documented install with what a release actually contains. Keep instructions reproducible and include known limitations. See [[readme-and-presentation-upkeep]].
