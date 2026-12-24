---
title: `sort::time` can be a path of module `sort` and a name below function `sort`
status: open
labels: [names,modules]
area: language
created: 2026-12-24
updated: 2026-12-24
---

What belongs to a function stands below its name: `sort::native`, `sort::time`. If the file is also called `sort.hthr`, that is the path of `native` and `time` in this module.

```
// sort.hthr
fn sort(x: Nat) → Nat { x + 1 }
fn sort::time(x: Nat) → Nat { x + 2 }
fn time(x: Nat) → Nat { x + 3 }

// other.hthr
import self::sort;
theorem which: sort::time(0) = 2 { Refl() }        // checks
```

[crates/k1-modules/README.md](../crates/k1-modules/README.md) says "The full module path always selects one". Here it selects the other one, without a word, and `time` of the module `sort` can't be named from outside by a path.

It is rare: the module has to be called like its function, and has to have a function called like the part, too. But `heather build` writes full paths, so there it is a refusal that doesn't say what is wrong. With `fn odd`, `fn odd::native` and `fn native` in `odd.hthr`, `heather build odd.hthr --export native` says that `native` "takes or gives types".

**Done when** such a path is an error that names both, or the README says which one comes first and `heather build` finds the right one.
