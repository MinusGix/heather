---
title: Recording a loop goal can reach the editor time limit
status: open
labels: [editor,lsp,performance]
area: infrastructure
created: 2027-01-01
updated: 2027-01-01
---

A question about a loop can take the whole 30 s available to the editor
when several compiler builds are running. The check had already found the
invariant. Recording the goals at the cursor elaborates the declaration
again and can stop before it finds that invariant.

Use the program and positions in
[`a_loop_shows_what_it_keeps`](../crates/k1-cli/tests/lsp.rs).
Start the debug language server with its default time limit and open the
file. The one diagnostic should be the counterexample in `search_ends`.
Ask `heather/goal` at line 8, character 14, twice. Look for
`the loop keeps : hi <= xs.len()` in both answers. Then ask at line 16,
character 40. These positions count from zero.

## Log

On 2027-01-01, with four CPU cores busy, the first two requests took
32.673 s and 30.292 s on `0de8f4cb663c`. Both gave `m : Nat` without
the invariant. The third took 28.614 s and included the invariant on
`now`. On clean master at `1ab363b1e600`, the same requests took
31.273 s, 32.545 s and 24.694 s with the same results. The suite test
failed on Wave B and passed on master. All 26 language server tests on
Wave B passed a serial retry.

`EditorSession::info_at` checked for a stop before caching the result
but returned the unfinished recording to the caller. It now discards the
recording too. With the same 30 s deadline, requests taking 33.405 s,
31.289 s and 31.259 s returned no goal. At normal scheduling priority the
first request returned the invariant in 17.473 s. The second answered
from the cache in 0.104 s. The request in the broken proof still showed
the invariant on `now` and took 19.032 s.

## Remaining

Measure how much of the request goes into loading imports, finding the
invariant and recording the context. The goal should show the same
invariant as the check within the ordinary time limit, including on a
cold request. Keep the test's assertions on both the program and its
proof.
