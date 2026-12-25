---
title: Seven object-file tests each check the compiler if the cache is empty, and run out of memory
status: open
labels: [testing,memory]
area: infrastructure
milestone: [none]
created: 2026-12-24
updated: 2026-12-25
---

After a change to the checker, `scripts/test -p heather-k1-cli --test objects` runs out of memory on a machine with 15 GB. Its tests start seven `heather build` at once. Each finds `target/k1-cache` empty for the new
version of the checker, and checks the whole compiler by itself, with 1.8 GB each. The system kills one or two of them. Then a test fails, and its output ends after "Checking the compiler, which is a part of the library,
before its first use", without a reason. It happened twice in a row on 2026-12-24.

A full `scripts/test` doesn't have the problem, because its check of `lib/` fills the cache first. What helps in a focused run:

```bash
scripts/capped target/release/heather check --root lib --cache target/k1-cache lib/native
```

## Done when

One of these holds: a focused run of these tests fills the cache once before they start, or processes that need the same modules at the same moment wait for the first one.

## Log

- 2026-12-25: On 2026-12-25 documented_commands_work in front_door failed once for the same reason: after a new build of the checker, with several test targets one after the other, heather run printed the note into an output that the book documents. Alone, with the cache filled, it passes.
