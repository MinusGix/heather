---
title: The fast kernel can't add or compare two numbers of 8,193 words
status: open
labels: [kernel]
area: heather-in-heather
milestone: [none]
created: 2026-12-23
updated: 2026-12-23
---

The fast kernel allows numbers of 16,384 words (`MAX_WORDS` in
`crates/k1-arena/src/value.rs`). `Checker::big` also refuses two numbers that
have more than 16,385 words together. A product needs that limit. A sum, a
difference and a comparison don't, since their results are no longer than the
longer number.

```
pow(2, 2^19 + 64) = <the same number written out>    -- Error: Overflow
```

Each side has 8,194 words. It is only a refusal, never a wrong answer. Apply the
limit to products alone. `Values::number` already refuses a sum that got too long,
and the cost is charged before computing. `numbers_past_the_limit` in
`crates/k1-arena/tests/limits.rs` pins what happens today.

Found by the [kernel review](../docs/kernel/k1-review-2026-12.md).
