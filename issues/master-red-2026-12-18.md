---
title: Master red 2026-12-18 — native_owned.rs (2 tests), bisect inconclusive
status: open
labels: [testing, sentinel]
area: infrastructure
created: 2026-12-18
updated: 2026-12-18
---

Nightly sentinel on master `552a514fc` (Prove short branch selection, placement decoding and preservation of successful lowering).

Suite line: `== suite: 5061 passed, 2 failed, 6 ignored ==` in 3436 s (exact images). 369 of 370 targets passed.

The sentinel itself exited 2: `Sentinel stopped in audit. RuntimeError Relocation audit failed`. The suite and the bisect had finished by then; the report header reads `# Sentinel RED at 552a514fcfca (audit)`.

An earlier run the same night on the previous head `60f3cd57d` was stopped by the cloud session's two-hour background limit at 341 of 370 targets (`Sentinel stopped in suite. KeyboardInterrupt SIGTERM`), with no failing target among those 341; `native_owned.rs` had started but not finished. Master moved to `552a514fc` meanwhile, so the run reported here is on that head, on the same box with the first run's build and stores present (not a cold box).

## Failing targets

- `crates/cli/tests/native_owned.rs` — `FAIL (exit=101, 2 failed)`, `test result: FAILED. 39 passed; 2 failed; 0 ignored` (2208.92s):
  - `owned_guarded_indirect_results_from_c`
  - `owned_native_utf8_matcher_agrees_with_a_decoder`

Failure from `target/sentinel/suite.log`:

```
---- owned_guarded_indirect_results_from_c stdout ----

thread 'owned_guarded_indirect_results_from_c' (29260) panicked at crates/cli/tests/native_owned.rs:57:5:
guarded_pack ["--stack", "4096", "--asm", "/home/user/heather/crates/cli/../../target/native-owned-guarded-results-11330-1797592444005277093/guarded_pack.s"]:

error: the probe for `guarded_results::guarded_pack` was refused (a defect of `compile-owned`):
91:5: `parts` here is both `Planning::parts`, reached through the receiver's type, and a name in scope on its own — write one of them: `Planning::parts(…)` for the member, or the bare call `parts(…)` with the receiver as an argument

---- owned_native_utf8_matcher_agrees_with_a_decoder stdout ----

thread 'owned_native_utf8_matcher_agrees_with_a_decoder' (15681) panicked at crates/cli/tests/native_owned.rs:57:5:
word_scan ["--asm", "/home/user/heather/crates/cli/../../target/native-owned-utf8_matcher-11330-1797593649064965570/word_scan.s"]:
`word_scan` (matchers): placed as 2 routines, planned and lowered: 4278 bytes of code, the start code 36 bytes after it (stack budget 1048576)
signature: word_scan(p1: &[u8]) -> u64

error: the kernel refused the certificate for `matchers::word_scan` (nothing was written; the unchecked certificate is …/word_scan_certificate.unchecked):
error[kernel/out-of-fuel]: the kernel rejected `matchers_word_scan_k0_t60` (OutOfFuel): Deciding whether `emit_in(matchers_word_scan_k0_n5, matchers_word_scan_k0_g32, matchers_word_scan_k0_ps46, matchers_word_scan_k0_sl57, matchers_word_scan_k0_sh33, 2, 76, matchers_word_scan_k0_ip54, matchers_word_scan_k0_if55, [], matchers_word_scan_k0_il56, 6, Some(matchers_word_scan_k0_pe53))` equals `Some(matchers_word_scan_k0_fe59)`, which differs at `emit_in(…
  --> …/word_scan_certificate.unchecked:497:371
    |
497 | theorem matchers_word_scan_k0_t60(): matchers_word_scan_k0_n5().emit_in(…, Some(matchers_word_scan_k0_pe53())) = Some(matchers_word_scan_k0_fe59()) { refl }

failures:
    owned_guarded_indirect_results_from_c
    owned_native_utf8_matcher_agrees_with_a_decoder

test result: FAILED. 39 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out; finished in 2208.92s
```

## Bisect

Per `target/sentinel/report.md`:

```
First failing merge since the last green run (6ccb4eecf4a3):

- `crates/cli/tests/native_owned.rs`: inconclusive probe
```

No merge is blamed. The last green run is `6ccb4eecf4a3` (2026-12-08); 584 first-parent commits lie between it and this head. The bisect probes the whole target, and the target was red for other tests at intermediate commits. Probes, in first-parent order (`target/sentinel/bisect-<sha>.log`):

| # of 584 | commit | `native_owned.rs` result |
|---|---|---|
| 146 | `37e6daebc006` | `21 passed, 0 failed` |
| 156 | `43cb8dc7809a` | `24 passed, 0 failed` |
| 161 | `6226eaeb63e0` | incomplete — the run stopped before the target: `library modules nothing imports and no test names: ['lib/std/text/regex/regex_longest.hthr', 'lib/std/text/regex/regex_matcher.hthr', 'lib/std/text/regex/regex_utf8.hthr', 'lib/std/text/regex/regex_utf8_string.hthr']` |
| 165 | `c185a449e6a9` | `23 passed, 1 failed` — `owned_regex_run_matches_checked_tables_from_c` (`` `regex_run` is not an `owned fn` of `regex/native` ``), neither of tonight's tests |
| 183 | `f628709841e6` | `0 passed, 24 failed` |
| 219 | `16e15f165a89` | `16 passed, 8 failed` |
| 292 | `a1310f1dac02` | `7 passed, 18 failed` |

`owned_native_utf8_matcher_agrees_with_a_decoder` is among the failures at `f628709841e6`, `16e15f165a89` and `a1310f1dac02`. `owned_guarded_indirect_results_from_c` is not reported failed in any probe log. The probe at `6226eaeb63e0` is the one that ended the bisect as inconclusive.

The report also notes: `Relocation audit from 6ccb4eecf4a3: a library check failed (target/sentinel/relocation-audit/check.log)`. That log ends with ``error[load/ambiguous-module]: module `bool` is in two search directories (`…/lib/std/core/bool.hthr`, `…/target/sentinel/relocation-audit/old/lib/std/core/bool.hthr`) … remove one copy or drop one `-L` `` — the same message [[master-red-2026-12-06]] recorded for its audit.

## Assessment

The two tests fail with different messages in the log (an ambiguous `parts` name refusing the `guarded_pack` probe; a kernel `OutOfFuel` on the `word_scan` certificate), so they read as two separate failures, and the bisect gives no commit for either.

## Log
