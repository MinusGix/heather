---
title: A statement with a `match` whose arm uses a type computed by recursion doesn't read back
status: open
labels: [elaborator, printing]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`native_reads_back` in `crates/k1-modules/tests/read_back.rs` found this one. `Left(outs)` is a type by recursion on a list, with `Or<Vals(o), ih>` in its arm. This statement has it as a type argument that nobody wrote:

```
theorem t(us: List<Ty>, ps, outs: Ways(), x: Or<Vals(us), Left(outs)>, y: Left(Cons(us, ps))): match x {
    Inl(v) => Inl(v) == y,
    Inr(_) => Unit
} { … }
```

It is printed with that argument unfolded:

```
Inl::<Native::Vals(x), match y { Nil => Empty, Cons(head, _) with (ih) => Native::Vals(head) ∨ ih }>(p) == w
```

and reading that gives "`∨` joins propositions, and this is a `(y: …) -> … -> Type`". So `ih` in the printed text, or `x: … ∨ …` around it, means something else than in the term.

**What to do:** print `Native::Left(y)` where the type was that before it was unfolded, or find out which name `ih` gets when it is read. A named definition for the statement avoids it (`WayUnder` in `lib/native/optimize/alone.hthr`).
