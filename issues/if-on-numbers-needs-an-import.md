---
title: "`if a = b` on ℕ needs an import that the message doesn't name"
status: open
labels: [diagnostics, library]
area: language
created: 2026-12-24
updated: 2026-12-24
---

    import std::num;

    fn test(a, b: ℕ) → ℕ { if a = b { 1 } else { 0 } }

says "this proposition has no `Decide` instance, so it can't be tested: a == b".
It has one, `Nat::eq_decide` in `std::core::condition`, and `import std::num` doesn't
bring it. Whoever reads the message thinks that numbers can't be compared.

Either `std::num` exports it, or the message says which import has an instance
for this type. The second one helps with every instance. See also
[what `n + 1` means depends on the imports](nat-plus-depends-on-imports.md).
