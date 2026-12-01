---
title: Return tuples: component views to the checker, single-path collapse, loop join state
status: open
labels: [surface,ownership]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-01
updated: 2026-12-01
---

Follow-ups left by [[named-dependent-return-tuples]], which landed the
surface (`→ (lo: N, hi: N, f: &{line[lo..hi]} L)`, `(e1, e2)`, `let (a, b) =
e;`), its lowering onto a generated record (`crates/elab/src/return_tuples.rs`),
and the flat tuple for several `&mut` parameters.

1. **A component's returned view reaches no checker.** `TupleField::view` is
   parsed and kept in the surface type (and the module image), but the record
   the tuple lowers to carries pure types only, and the host's `ReturnView`
   request reads `Decl::return_view`, which a tuple leaves `None`. The
   ownership checker (`lib/lang/ownership/owned.hthr`, `checker.hthr`) should
   see one origin per component — `f`'s `&{line[lo .. hi]}` naming the
   components `lo`, `hi` — so a returned view paired with its delimiting words
   is checked as `→ &{…} T` is today.
2. **One `&mut` parameter and no answer still return `Mutated<T, True>`.** The
   issue's sketch collapsed `sort(xs: &mut List<u64>)` to pure meaning
   `List<u64> → List<u64>`. That changes every single-path function's type
   (and every `.after` in the library, the `Shape::Mutated` loop shapes in
   `crates/elab/src/loops.rs`, and the native lowerings that recognize
   `Mutated<span, S>`), so it was left out of the flat-tuple round.
3. **A statement form's join state still nests `Mutated`.** A carrier loop's
   or statement `if`'s state over several locals is `Mutated(v₁, Mutated(v₂,
   …))` (`crates/syntax/src/imperative.rs` `state_expr`, `loops.rs`), which
   proofs about `Io::surface_while` and the native loop lowerings state
   directly (`lib/native/runtime/*_loop.hthr`, `linux_world_while.hthr`). A
   flat record per loop would need a name the parser can write.
4. **Tree-sitter**: a lone named component `→ (x: A)` reads as an ascription
   (only two components or more are a `return_tuple` node), and the grammar
   has no slice `xs[a..b]` or `&mut` parameter form at all, so the issue's own
   example parses with an error node there.
