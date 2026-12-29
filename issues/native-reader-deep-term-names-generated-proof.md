---
title: The nesting diagnostic names the generated proof inside a native function
status: open
labels: [k1,native,reader,diagnostics,regression]
area: heather-in-heather
created: 2026-12-29
updated: 2026-12-29
---

Reproduced on a clean checkout of master `4fba1abcadc1e057b18f0a6b6f69c85965563b97` with

```sh
scripts/test --isolate heather-k1-cli native_read long_functions_are_read
```

Both 500-term examples from [[native-reader-long-functions]] pass. With 600 mixed terms the error points to the right line, but says the term elaborated for `f::native#proof/right` nests more than 4,000 levels deep. The source declaration is `f::native`. The next note reports that checking on one thread finds no error in the file.

## Done when

The checker identifies the source declaration when a generated proof is too deep and both checks agree about whether the file fits. If all 600 terms fit, use a larger example to keep testing the message.
