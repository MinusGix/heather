---
title: Closing an unsaved import can keep its type after returning to the disk file
status: closed
labels: [editor,lsp,tests]
area: language
milestone: [none]
created: 2027-01-01
updated: 2027-01-02
---

## Reproduce

Run `scripts/test -p heather-k1-cli --test lsp unsaved_typing_and_unsaved_imported_overlay`. Make the helper file more than two seconds old before opening it, for example with `File::set_modified`. No wait is needed. The main file calls `val()`. Change the helper in memory to take an argument and then close it without saving. The type error in the main file should disappear.

## 🔴 ALSO FAILING ON MASTER

The same messages to `scripts/capped target/release/heather lsp` at `1ab363b1e600165c73351bb27f336e1a42542938` failed in one of two attempts with a newly written file, and one of one with the timestamp set one minute in the past. The older file also reproduced the error in one of one attempts on the Wave A test build through `fedc95fe3`.

## Fix

`Found::new` used to save the disk timestamp and length for the imported file even if it took the text from the editor. When the editor closed that file, the old disk stamp still agreed and `Found::holds` accepted the unsaved text. Only stamp text read from disk. An open file can still be compared by its text.

All three repetitions against the release server with the helper file one minute old cleared the type error after closing the unsaved helper.

## Log

- 2027-01-02: Verified on perf/100x-wave-a (1d5c704c): `crates/k1-cli/tests/lsp.rs` passed 26/26 in release focused run (17.99s) and in the full standalone `scripts/test` suite (18.3s / 50.0s CPU / 0.9 GiB).
