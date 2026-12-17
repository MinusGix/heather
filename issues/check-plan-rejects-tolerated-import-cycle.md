---
title: check --plan reports an import cycle that check accepts
status: open
labels: [cli,loader]
area: infrastructure
created: 2026-12-17
updated: 2026-12-17
---

Found while planning a long check during the 2026-12 trust audit.

## Problem

`lib/std/algebra/ordered_field.hthr` imports `linarith`, and
`lib/std/tactic/linarith.hthr` imports `ordered_field`. `heather check`
accepts the pair (and everything above them), but `heather check --plan` on
the same target stops with exit status 2:

```
$ heather check --plan lib/std/algebra/ordered_field.hthr
error: import cycle: ordered_field -> linarith -> ordered_field
$ heather check --cache lib/std/algebra/ordered_field.hthr
lib/std/algebra/ordered_field.hthr: ok (cache) — …
```

Any target whose closure reaches the two gets the same answer from `--plan`,
`lib/c0/k0_5_parse_helpers_sound.hthr` for one, so the plan is unavailable
exactly for the long checks it exists for.

Either the loader tolerates this shape on purpose (a tactic module and the
theory it is written against) and `--plan` walks imports without that rule,
or the cycle is an accident the loader happens to survive. Which one is not
established.

## Done when

- `check --plan` and `check` agree on whether a target's imports are
  acceptable, with a test on a pair of mutually importing modules.
- If the cycle is not meant to be allowed, `ordered_field` and `linarith` no
  longer form one.
