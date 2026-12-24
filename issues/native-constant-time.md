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

## What the old library had

A check that computes, with its theorem, on two levels: for the compiler's language (`ct_check`) and for a
list of x86 instructions (`asm_ct_taint`). One wrote which parameters are public:

```
theorem ct_eq_ok: ct_check(ct_eq, [Public, Public, Public]) = True { refl }
```

The theorem `ct_check_sound` says: if the check says yes, two runs that end and agree on the public
arguments leave the same list of jumps, addresses and operands of divisions. Secrets in arguments and in memory
may differ. It found by itself which variables of a loop become secret. The tests had a comparison of two
buffers, a selection and a round in the style of SHA-256, and refused a secret in a jump, an address or a division. It was
tried on such small programs, and never on the SHA-256 that was compiled. It said nothing of runs that don't end.

About 6,000 lines: `git show legacy-final-2026-12:lib/native/perf/x86_64_ct.hthr`, `bytes_level_ct.hthr` beside it, and
`legacy-final-2026-12:lib/_tests/native/perf/perf_ct_tests.hthr`. The instruction cases don't carry over to `lib/x86`. The
way it goes does. There, `Act` already lists the addresses and jumps of each step (`lib/x86/Thread/Act.hthr`), and
[[cache-lines-touched]] needs the same list.

The text before the move to K1: `git show legacy-final-2026-12:issues/native-constant-time.md`.
