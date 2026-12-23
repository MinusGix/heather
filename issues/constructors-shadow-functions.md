---
title: Constructors silently hide functions of the same name
status: open
labels: [elaborator,names]
area: language
created: 2026-12-22
updated: 2026-12-22
---

The constructors of a type in the same file enter scope by their short names and win over functions
of that name, without a word:

    import std::core;
    import std::num::nat;
    inductive Op { sub(a, b: Nat), other }
    theorem t(n: Nat): sub(n, 0) == n { Refl() }

This is refused with `expected: Op, found: Nat`, which says nothing about the name. If the types agreed,
nothing would be reported. A full path, such as `std::num::nat::same`, still reaches the function.

A language described as data has constructors named like the functions that it means (`sub`, `same`, `add`), so the
native compiler will meet this often. The rule for two functions of one name is that using it is an error, and
that seems right here too. Where the expected type settles which one is meant, that could decide.

[[constructor-hidden-by-function]] is the opposite case, with a written `Type::name`.
