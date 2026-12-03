---
title: ownership: level 2 stops at a world statement; tie I/O to the source meaning
status: open
labels: [ownership,io,soundness]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-03
---

A world statement (`body::Stmt::Sys`: `io::read`, `io::write`,
`io::exit`) is checked (`SysOp::verdict`, its buffer an exclusive loan
for a read, a shared one for a write), placed (placement.hthr: the
bytes level's `SysCall::Read` / `SysCall::Write` / `Exit`, the count cut
to the buffer's length), planned and lowered, and `check_sound`,
`placement_sound` and `ownership_end_to_end` stay axiom-free. But level 2
(run.hthr) stops at one: its run answers `Going(m.io)`, and the pure
meaning (`body.hthr`) gives every world statement the word zero. So what
is proved of an I/O program is the bytes level's certificate, not the
source function's meaning: there is no theorem tying `io::read`'s pure
body to the compiled program's I/O, and `place_complete`'s fragment leaves
world statements out (`Stmt::fragment` answers `None`; `place_why` walks
past them as placed).

Wanted: level 2 runs a world statement against an `Io` (as the bytes
level does: `Io::call`), `placement_sound` relates the two runs' I/O, and
`place_complete` covers world statements whose words are `u64`s and whose
buffer is a byte sequence. Then a compiled I/O program's certificate can
state its trace against the source.

## The I/O round's other follow-ups

[[compile-owned-certificate-fuel-io]], [[owned-io-if-prop-sees-pure-answer]],
[[owned-mut-word-loop-state]], [[owned-callees-not-in-program]],
[[owned-io-wc-c]], [[owned-io-fresh-buffers]], [[owned-io-argv]].
