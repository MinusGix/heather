---
title: Design the Rust-to-Heather translation: subset, semantics source, target
status: open
labels: [translation,semantics,design,research]
area: rust-in-heather
milestone: [rust-design]
created: 2026-10-20
updated: 2026-12-24
---

Translate Rust code into Heather, to prove things about it. The first step is a design note that settles:

1. **The subset**, and how it grows. A start: safe Rust without trait objects or interior mutability.
2. **Where the meaning comes from.** MIR, the compiler's intermediate form, as Aeneas uses it for Lean, or the surface language.
3. **What it becomes.** Either an ordinary function where a borrow is a value that comes back, or statements about memory. Heather's own `&mut` already means the first: a function with `&mut` returns the changed value (`docs/language/ownership-k1-design.md`). So safe Rust may map almost directly to ordinary Heather functions, and this should be tried first. Unsafe code needs the second.
4. **Input and output**, through classes such as `Read` and `Write` (`docs/language/outside-world-design.md`).

Another way to reach Rust programs is a proof about the object file that rustc makes. That is the milestone `hih-foreign-code`.

Nothing gets built until the note exists.

The text before the move to K1: `git show legacy-final-2026-12:issues/rust-translation-design.md`.
