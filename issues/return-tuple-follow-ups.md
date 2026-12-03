---
title: Return tuples: component views to the checker, single-path collapse, loop join state
status: open
labels: [surface,ownership]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-01
updated: 2026-12-03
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
   (only two components or more are a `return_tuple` node).

## Log

- 2026-12-02: Item 1, the host half: the lowering (`return_tuples::lower_decl`) leaves the outermost tuple's components on the declaration as `ReturnView::Components(name, view)` (a variant the parser never writes; in the module image, both encodings bumped), checked by the declaration (`return_tuples::check_component_views`: a place reads parameters and earlier components only, a refusal of that declaration rather than of its module) and answered by the new `ReturnTuple(g)` request (`tactic::return_tuple`, `List<TupleComponent { name, view: ReturnViewInfo }>`). A place numbers what it reads in the call's frame, parameters (in `Modes`' order) then components, so `field(line, k) → (lo, hi, f: &{line[lo..hi]} …)`'s `f` is `#0[#2..#3]`; a component named like a parameter shadows it after itself. `ReturnView(g)` answers `RVNone` for a tuple. Probes in `lib/_tests/std/tactic/decl_info_{source,import}_tests.hthr` (image round trip under `--cache`) and `module_image`'s `a_return_tuples_component_views_survive_the_image`. Left: the checker half, `owned.hthr` building one `Origin` per component from `return_tuple` (`origin_of_rv` per component, with frame atoms past the parameters as the call's results), deferred while `owned.hthr`'s loop work is in flight. Items 2–4 unchanged (item 4 needs a regenerated tree-sitter parser for a reading the grammar's comment already chose).
- 2026-12-03: Item 1, the checker half: `owned.hthr` reads `tactic::return_tuple` for a function returning a tuple (no `&mut` parameter) and makes each component a result with its own origin (`TuplePlan`): a word `OFresh`, a view the component's place in the checker's frame (a parameter keeps its index, a component is the parameters' count past it plus its result). A window between bounds not both literals (`f: &{line[lo..hi]}`) is `SWindow(lo, n)`, and `n` is no frame atom, so a hidden result before the view carries `hi - lo` (a word the source does not see) and the leaf views the root at `[lo, lo + n)` where the component's term is that window (root the parameter, bounds spelled as the components' terms); any other term is refused naming the component, as is a view of a parameter not lent to read (`Result::ok`). A caller binds the results and reads components by field (`field(line, n, s).hi`) or by `let (lo, hi, _) = …`, one call shared by the reads (`reflect_call_shared`). A tuple beside one `&mut` parameter is refused by name. Tests: `lib/_tests/lang/ownership/owned_multifn_tuples_tests.hthr` §3 (`field`'s signature pinned, checked, placed, run, lowered; `field_width`/`field_first`/`field_span` callers; a scanner's `(kind, next)`; three refusals) and `field_width`/`field_first` compiled natively (crates/cli/tests/native_owned.rs). Left of item 1: a tuple beside `&mut` parameters, and `(kind, next)`'s lowering (issues/bytes-level-planner-limits.md).
