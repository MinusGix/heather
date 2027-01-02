---
title: A processor profile keeps the previous measurements on its next run
status: closed
labels: [native,testing,perf]
area: heather-in-heather
milestone: [none]
created: 2027-01-01
updated: 2027-01-02
---

Run `scripts/capped target/release/heather processor --quick --from zen3 --out first.toml` and repeat with `--from first.toml --out second.toml`. Run in a temporary directory with absolute paths to the script and executable. The second profile has two `[measured]` sections, so a TOML reader rejects it. Each repetition adds a complete section.

## 🔴 ALSO FAILING ON MASTER

Duplicate tables occurred in all four runs on master at `1ab363b1e600165c73351bb27f336e1a42542938` and all four with the Wave A test binary.

In the Wave A workspace run, `a_measured_profile_can_be_read_again` read 2.15 cycles for addition from the *first* run. The second measured 0.99. The timing assertion itself passed in all four isolated repetitions on each build. Keep the checks on addition, multiplication and the relative cost of memory. Test replacement of old measurements independently of the processor speed.

## Fix

Discard all old measurements while copying the profile, keeping any tables that follow them. In four pairs of runs, Python's TOML reader accepted all four second profiles. Each contained one measurement table, with addition between 0.99 and 1.00 cycles. All four also passed the multiplication and memory checks.

## Log

- 2027-01-02: Verified on perf/100x-wave-a (1d5c704c): `crates/k1-cli/tests/processor.rs` passed 2/2 in release focused run (3.91s) and in the full standalone `scripts/test` suite (2.2s / 2.8s CPU / 0.3 GiB).
