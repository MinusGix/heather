---
title: The next layout can't be written for lib/c0/k0_5_arena.hthr
status: closed
labels: [formatter,bug]
created: 2026-12-25
updated: 2026-12-25
---

`scripts/test -p heather-syntax-v2 --test format_source the_next_layout_of_the_library` fails on `claude/style-d71c8c` at 7edaf7ea2, without other changes:

```text
"lib/c0/k0_5_arena.hthr": Error { span: 29303..29304, expected: "]", found: Comma }
```

The place is in or near `dagSelect`, whose list is `[72, 57, 200, …, ..t]`. The file was last changed by the spelling pass (de33faf50), which wrote its `Cons` as lists. The formatter with the rules of the next layout (`format_by`) returns the error, and the checker reads the file. I haven't looked for the cause. The pass over `lib/` with the new layout would meet it.
