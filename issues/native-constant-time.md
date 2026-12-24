---
title: Prove that code takes the same time for every secret
status: open
labels: [native, x86, security, lost-in-cutover]
area: heather-in-heather
created: 2026-10-30
updated: 2026-12-24
milestone: [hih-crypto]
---

Code that handles a secret key must not take longer for some keys than for others. Minus wants
Heather to be able to prove and require this for cryptography (2026-10-30, after BearSSL's pages on
constant-time code). Nothing on master states it today.

`docs/surveys/constant-time-survey.md` has the design. In short:

- **The property:** two runs that differ only in the secret make the same jumps, touch the same
  addresses, and give the same operands to instructions whose time depends on them.
- **The list of such instructions is an assumption with a name.** For x86-64 it is Intel's list
  (DOIT). `MUL` and `CMOV` are safe there, `DIV` and the bit scans are not.
- **It must survive the compiler.** An optimizer can turn a selection into a jump, so each pass has
  to keep the property and not only the answer.

Order: first the statement over the steps of `lib/x86/Thread`, before the second cryptographic
function is compiled. Then a check of the source with labels for what is secret. Then a first
function that compares two tags.

SHA-2 is the easy case, since no jump and no address depends on the message's content. Poly1305 and
X25519 are the hard ones. [[native-secret-erasure]] would use the same labels.

The old library had a first list and statement:
`git show legacy-final-2026-12:lib/native/perf/x86_64_ct.hthr` and `bytes_level_ct.hthr` beside it.

The text before the move to K1: `git show legacy-final-2026-12:issues/native-constant-time.md`.
