---
title: A stale match prevents running the chosen kernel mutations
status: closed
labels: [tests,kernel]
area: infrastructure
milestone: [none]
created: 2027-01-01
updated: 2027-01-01
---

## 🔴 ALSO FAILING ON MASTER

At `1ab363b1e600`, `scripts/kernel-mutants --list --kind chosen` failed in a clean checkout (1 of 1). The condition in `unlike` now starts with `if p.id`. The mutation still demands `&& p.id`, so even listing the tests stops before testing the VM.

## Done when

Each chosen change matches once and the tests catch the version of `unlike` that ignores universes.

## Verified

`scripts/kernel-mutants --list --kind chosen` finds 55 changes. In the fast kernel run, `tests::calls_compare_by_their_arguments` caught the mutation that ignores levels in `unlike`. The gate tests also caught the mutation that conflates closure keys.
