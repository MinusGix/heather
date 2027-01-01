---
title: A processor profile keeps the previous measurements on its next run
status: open
labels: [native,testing,perf]
area: heather-in-heather
milestone: [none]
created: 2027-01-01
updated: 2027-01-01
---

Run `scripts/capped target/release/heather processor --quick --from zen3 --out first.toml` and repeat with `--from first.toml --out second.toml`. Run in a temporary directory with absolute paths to the script and executable. The second profile has two `[measured]` sections, so a TOML reader rejects it. Each repetition adds a complete section. This occurred in all four runs on master at `1ab363b1e600165c73351bb27f336e1a42542938` and all four with the Wave A test binary.

In the Wave A workspace run, `a_measured_profile_can_be_read_again` read 2.15 cycles for addition from the *first* run. The second measured 0.99. The timing assertion itself passed in all four isolated repetitions on each build. Keep the checks on addition, multiplication and the relative cost of memory. Test replacement of old measurements independently of the processor speed.
