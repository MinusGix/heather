# Cutover Audit Progress

- **Before (tag `legacy-final-2026-12`):** `c2f4c5bd9c2843968b07a53b431d6c911b559959` (tag object `e00bd8b01`)
- **After (`origin/master`):** `39bdada8724676dc062f6c8f508e2fd1701de959`
- **Cutover commit:** `749bda19a0fc87d941f8ab99521d950ebf3d0b01`
- **Branch:** `audit/lost-in-cutover`
- **Legacy archive on disk:** `/tmp/heather-legacy-2026-12`

## Class F branches verified on `origin` (after `git fetch origin`)

Present on `origin`:
- `origin/claude/build-notation` (`8f4629adf`)
- `origin/claude/machine-code` (`f56709cdd`)
- `origin/claude/optimizer` (`74bc518a6`)
- `origin/claude/ownership-design` (`c4540724e`)
- `origin/claude/editor` (`431efaa7c`)
- `origin/claude/check-speed` (`8d3d3284f`)
- Also active: `origin/claude/nice-einstein-bw01bs` (kernel soundness/fuzz/limits), `origin/claude/cli-projects` (`2061e3289`), `origin/claude/design-calls` (`d163c90e6`), `origin/claude/design-division` (`3ab0e1a79`), `origin/claude/design-goals` (`09eed1379`), `origin/claude/design-notation` (`02d7a54b9`), `origin/claude/sentinel-images`, `origin/claude/sentinel-status`, `origin/claude/style-d71c8c`

Not found on `origin`:
- `claude/object-files`, `claude/kernel-review`

## Area Status

| # | Area | Ledger Files | Legacy Lines | Report | Status | Opponent Pass |
|---:|---|---:|---:|---|---|---|
| 1 | Language | 112 | 147,306 | `01-language.md` | **done** (112/112) | **done** (0 removed, 6 reclass, 23 conf) |
| 2 | Tactics & automation | 30 | 47,492 | `02-tactics.md` | **done** (30/30) | **done** (0 removed, 13 reclass, 7 conf) |
| 3 | Messages | 12 | 11,105 | `03-messages.md` | **done** (12/12) | **done** (0 removed, 2 reclass, 9 conf) |
| 4 | Library | 1,053 | 813,718 | `04-library.md` | **done** (1,053/1,053) | **done** (1 removed, 17 reclass + 9 ledger, 30 conf) |
| 5 | Tests | 1,191 | 266,788 | `05-tests.md` | **done** (1,191/1,191) | **done** (2 sub-claims removed, 7 reclass, 11 conf) |
| 6 | Kernel & trust | 55 | 64,309 | `06-kernel-trust.md` | **done** (55/55) | **done** (0 removed, 2 reclass, 8 conf) |
| 7 | Commands | 52 | 58,652 | `07-commands.md` | **done** (52/52) | **done** (0 removed, 8 reclass, 11 conf) |
| 8 | Editors & web | 56 | 11,785 | `08-editors-web.md` | **done** (56/56) | **done** (0 removed, 7 reclass, 12 conf) |
| 9 | Performance | 132 | 342,093 | `09-performance.md` | **done** (132/132) | **done** (0 removed, 2 reclass, 10 conf) |
| 10 | Native programs | 228 | 41,100 | `10-native-programs.md` | **done** (228/228) | **done** (0 removed, 3 reclass, 7 conf) |
| 11 | Docs, examples, scripts & CI | 93 | 23,305 | `11-docs-examples-scripts-ci.md` | **done** (93/93) | **done** (0 removed, 1 sub-claim, 5 reclass, 8 conf) |
| 12 | Since the cutover | (git log) | — | `12-since-cutover.md` | **done** | **done** (1 removed, 3 reclass, 6 conf) |
| **Total** | | **3,014** | **1,827,653** | | | |
