---
title: "heather verify: check a project again, trusting only the small kernel"
status: open
labels: [cli, lost-in-cutover]
area: infrastructure
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Before you publish a proof you want to know that it doesn't rest on a stale cache or a mistake in the elaborator.
Minus decided on 2026-12-18 that there is a command for it. The old one checked everything without a cache. The new
toolchain can do better, because its small kernel can check the finished terms by itself, but by hand:

```sh
heather wire src/main.hthr -o main.k1
heather replay main.k1
```

For the project that `heather new` makes this takes about six seconds with the library it uses, and says `replayed 3295 entries`.
`heather check` has no `--no-cache` either, so in a project you delete `target/cache` first.

## Wanted

- `heather verify` in a project: reads all files without the cache, writes the terms, checks them with the small kernel, and says which
  axioms are used ([[axioms-behind-a-theorem]]).
- The answer says what was trusted, in the words of [what you trust](../docs/trust-base.md).
- `heather check --no-cache` for the quick form.

Decision 4 in `docs/infrastructure/projects-and-packaging-design.md` describes it.
