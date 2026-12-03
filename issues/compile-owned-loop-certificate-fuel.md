---
title: compile-owned: a loop kernel's lowering certificate is out of kernel fuel (SHA-256 schedule, a case folder)
status: closed
labels: [ownership,native,certificate,performance]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-03
---

`compile-owned`'s certificate (`<p>_lowered`, [[compile-owned-end-to-end-certificate]])
is one `refl` over the program's lowering at its plan. A loop kernel of
moderate size runs out of kernel fuel there ("the proof is right, but checks
only with up to 8 times the budget"), so `compile-owned` refuses to write it
unless given `--no-certify`:

- `fold_lower` (`lib/_tests/lang/ownership/owned_bits_tests.hthr`: four
  nested tests and an or in a counted loop), whose `lowers(…) = True` (the
  lowering without the start code) is a `refl` within fuel,
- `schedule` (SHA-256's message schedule over `&mut List<u32>`: four loads,
  six rotations, two shifts, four xors and three adds a pass), whose own
  `lowers(…) = True` is out of fuel by `refl` too.

Both run natively under `--no-certify` and answer what the source does
(the schedule of "abc", W(16)..W(63), matches `sha2_tests.hthr`). The
straight-line SHA-256 functions certify.

Wanted: the certificate split into stage theorems the way
`sha2_tests.hthr` splits a vector (each routine lowered on its own, then
put together), so its cost is per routine rather than per program; or the
lowering's own cost on a long leaf measured and cut ([[bytes-level-run-valuation-sharing]]
is the bytes level's run, not this).

## Log

- 2026-12-03: Done with [[compile-owned-certificate-fuel]]: a loop routine is staged per pass (`Body::emit_by_loop_of`: taken, entry, the inner body's emission at the plain head, the close) and per Seq / leaf chunk within it. The SHA-256 message schedule (`schedule` in examples/owned-native/kernels.hthr) and the case folder (`fold_lower`) compile with certificates and are linked against C references in crates/cli/tests/native_owned.rs (W16..W63 of "abc").
