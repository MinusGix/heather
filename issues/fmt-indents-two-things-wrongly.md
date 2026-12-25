---
title: "`heather fmt` indents a claim after `let`, and the end of `⟨ … ⟩` after a comma, wrongly"
status: closed
labels: [tooling,syntax,formatter]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-25
---

After a `let` in a theorem's statement, the claim goes one level too far left. With a comma after the last part of `⟨ … ⟩`, the closing sign is indented like
the parts. `heather fmt` writes:

    theorem t(n, m: ℕ, h: n = m):
        let d := n + n;
    d = m + m
    {
        …
    }

    ⟨
        p,
        q,
        ⟩

The rest of the indentation is [[formatter-indentation]], which is done.

## Done when

`d = m + m` is under `let`, and `⟩` is under `⟨`.

## Where it stood

Mended in the next layout (`Rules::mends` in `crates/syntax-v2/src/next.rs`), with a test. It is closed when `heather fmt` follows that ([[formatter-keeps-line-breaks]]).

## Log

- 2026-12-25: Closed. `heather fmt` follows [the layout](../docs/library/layout-design.md) now (`crates/syntax-v2/src/next.rs`), with a test for this.
