---
title: A recursive call can't use the function's qualified name
status: closed
labels: [frontend,elaborator,ergonomics]
area: language
created: 2026-12-22
updated: 2026-12-24
---

A function declared with a qualified header can't call itself by that name:

```
import std::core;
fn T::half(n: Nat) → Nat { match n { Succ(Succ(k)) => Succ(T::half(k)), _ => 0 } }
```

says "`T::half` is the function that is being declared here. A recursive call is written `half`". `half(k)` works. Every other use of the
function, and every other function in `T`, takes the qualified name, so the
one place it fails is a surprise. The recursive call should resolve to the
declaration being checked under either spelling.

Found while moving the library's `Type_name` definitions into namespaces.
`crates/syntax-v2/examples/rename.rs` writes recursive calls bare because of
this.

## Log

- 2026-12-24: Done: `T::half(k)`, `half(k)` and, on a value of the type, `k.half()` all mean the function itself.
