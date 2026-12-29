---
title: The elaborator in Heather rejects Option::bind_guard_some
status: closed
labels: [tests,elaboration]
area: language
created: 2026-12-29
updated: 2026-12-29
---

On an unmodified checkout of `2962f3826ae54482bbd15a3236407f27ba95d09c`, one test fails with

```sh
scripts/test --isolate heather-k1-corpus k1_in_k1 core_in_order
```

In `crates/k1-corpus/tests/k1_in_k1.rs:657`, the parser in Heather returns a declaration and its elaborator returns `None` for `Option::bind_guard_some` in `lib/std/core/option.hthr`. This happens after the logic and bool modules. The production checker accepts the same library. The failure also occurs at `16c4f2d19`. The theorem arrived in `b25a12f40`.

See also [[parser-in-heather-reads-the-notation]]. The failing assertion here is the one after parsing.

## Done when

The second elaborator accepts the theorem in context and `core_in_order` replays the declarations across all five modules without skipping any.

## Log

- 2026-12-29: Upstream commit `b54799630` introduced `Option::bind_guard_of` and expressed the proof using forms the second elaborator accepts. The isolated test passed on clean master `318cda327d7ef09b6e28eb423b968cdfd4d9985e`. The same upstream commit replaced the cloned one-element slice at `crates/k1-modules/src/lazy.rs:1316`, which had failed `scripts/test --lints` with Clippy 1.100.1 at `2962f3826`.
