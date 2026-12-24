---
title: The first ownership sketch doesn't check since a program can be lent a thing
status: open
labels: [native,ownership,testing]
area: heather-in-heather
milestone: [nc-ownership]
created: 2026-12-24
updated: 2026-12-24
---

```
examples/compiler-sketch/owning.hthr:70:9: error: missing arm
        match t {
```

`Ty` in [value.hthr](../lib/native/value.hthr) has a fourth kind, `thing`, and `seen` in the [sketch](../examples/compiler-sketch/owning.hthr) has three. It is so on `master` at 888c01e0d. I haven't looked whether it is the only place.

No test found it. The list of sketches in [front_door.rs](../crates/k1-cli/tests/front_door.rs) doesn't have this file.

**Done when** the file checks and is on that list, or it is gone because the [references](../examples/compiler-sketch/references) or `lib/native/owning` have what it shows. Several issues link to it ([[ownership-checker]], [[ownership-soundness-oracle]], [[two-buffers]]).
