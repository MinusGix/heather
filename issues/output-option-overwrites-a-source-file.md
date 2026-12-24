---
title: heather check --profile x.hthr overwrites x.hthr
status: open
labels: [bug,cli]
area: infrastructure
created: 2026-12-24
updated: 2026-12-24
---

`--profile` takes the name of a file to write. If the name is left out, the next word is taken for it:

```bash
heather check --profile merge_sort.hthr
```

That was meant as "check this file, with a profile". With another file on the line it replaces `merge_sort.hthr` with JSON and says nothing. A proof that wasn't
committed is gone, as happened while `lib/std/cost/merge_sort.hthr` was written. To see it, with two scratch files:

```bash
heather check --profile a.hthr b.hthr
```

The file is written even if the check fails. `--wire-out a.hthr b.hthr` replaces `a.hthr` too, and at least prints "wrote a.hthr".

`--profile` and `--wire-out` should refuse a name that ends in `.hthr`, and say what the option takes. A program that writes where it is told should also
never replace a file that it reads in the same run.

The code is `crates/k1-cli/src/check.rs:14` and `:25`. Other small gaps of the command line are in [[command-line-small-gaps]].
