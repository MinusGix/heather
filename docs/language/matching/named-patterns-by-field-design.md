# Named pattern fields

Implementation record for `issues/named-patterns-by-field.md`, in the checker before K1.

**Today**, with K1, the three forms are the same, and two rules differ. A field that is left out is an
error without `..`, so that a new field shows every pattern that has to change. And patterns without a name
may come first, as in `C(x, c := z, ..)`. `Elab::in_order` in `crates/elab-v2-arena/src/nominal.rs` puts
the fields in order, and `crates/k1-cli/tests/fields_by_name.hthr` has an example of each form.

## 1. Surface rule

`field := pattern` selects a declared field and fills it with a pattern:

```heather
let { witness := x, proof := hx } = h;

match xs {
    Cons(tail := t, head := h) => ..., 
    Nil => ...,
}
```

The shorthand `let { witness, proof } = h;` remains
`witness := witness, proof := proof`. The `:=` token has the same structural
reading as a named call: fill this named slot. It does not claim that calls
and patterns move values in the same direction.

Named fields are order-free and may be omitted. Omission means `_`, not a
default value. A pattern list is wholly positional or wholly named; mixing
the two is refused because the position at which names begin would otherwise
affect which fields an omitted name denotes.

## 2. Record `let`

A record `let` remains projection sugar. The elaborator infers the receiver's
record, validates unknown and duplicate fields, restores declaration order,
then aliases each right-hand binder to the corresponding projection. Restoring
order matters for a dependent record: `proof := hx` may have a type mentioning
the earlier `witness := x`, even when `proof` is written first.

The right side is a binder or `_`. A constructor subpattern is refutable and a
plain `let` has no failure continuation, so it is rejected with advice to use
`match` or `if let`. This is a control-flow boundary, not a parser limitation.

## 3. Constructor patterns

The AST temporarily retains `field := pattern` wrappers. Before the existing
pattern-matrix pass runs, the elaborator resolves the constructor, validates
its declared field names, permutes the supplied patterns into declaration
order, and inserts `_` at omitted fields. Nested constructors run the same
normalizer recursively. The matrix and every inductive lowering therefore
continue to receive exactly their old positional `Vec<Pat>` shape.

Constructors whose fields were declared only by type have no field names to
select. Built-in `Nat`/`Fin` constructors likewise remain positional. Both
cases produce a targeted positional-only diagnostic. Unknown fields,
duplicates, and positional/named mixing are rejected before matrix lowering.

## 4. Composition and invariants

Explicit `match`, `split`, and positional `if let` share the same arm AST, so
the normalization composes with all three. A pattern without a named field
takes the old fast path unchanged. Record destructuring still emits only
projections and aliases; constructor matching still emits only the ordinary
pattern-matrix decision tree. No kernel form or trusted rule changes.

Tests in `crates/elab/tests/named_patterns.rs` cover an open dependent record,
reverse written order, shorthand equivalence, partial and ignored fields,
nested constructor patterns, `if let`, computation in both branches, and each
diagnostic boundary above.

## 5. `..` and the braced form (added 2026-12-01)

`issues/record-composition-and-partial-patterns.md` adds two spellings on top
of §1–§3, for matching one or two fields of a wide record or constructor:

```heather
match v { VEnt { obj, mode := Writing, .. } => obj, VEnt { .. } => 0 }
match s { Circle(..) => 0, Rect(w, ..) => w, Tri(a, .., c) => a + c }
let { obj, .. } = v;
```

- **`..` is one entry of a field list**, at most once (`Pat::Rest`). In a
  positional list it stands for as many `_` as the arity leaves, at the place
  it is written, so `Tri(.., c)` is `Tri(_, _, c)`; a list longer than the
  constructor is refused by count. In a named list, and in a record `let`, it
  is the explicit spelling of what omission already means and is dropped.
  A built-in `Nat`/`Fin` constructor has no field list for `..` to read, so
  it is refused there by name.
- **`C { … }` is the braced form of a named list.** Every entry is named: a
  bare `f` puns `f := f`, `f := p` is as in §3, and `..` may close the list
  (it must be last there, as in a record `let`). It is accepted wherever
  `C(…)` is — a `match` arm, a nested subpattern, `if let`, `on` — because
  the parser emits exactly the `Pat::Named` list the parenthesised form
  does. `_` is not an entry (it names no field); `..` is what ignores.
- **Omission is still `_`, with or without `..`.** A braced list that
  leaves fields out is accepted as a parenthesised named list is. `..`
  documents intent; it does not switch on a completeness check. Requiring
  it (Rust's rule) would have made the braced pattern disagree with the
  record `let`, which has allowed partial lists since §2 landed.

Normalization is the one pass of §3: `Pat::expand_rest` resolves `..`
against the constructor's arity, then the named or positional path runs as
before, so the matrix still sees only full positional lists. The one other
reader of raw arm binders, the mutual-recursion guard's field map
(`mutual_rec::binder_names`), expands `..` the same way first.

Adjacent fix: a deep pattern in an `if let` on a parameter was refused
whenever the declaration had a termination guard, even with no self-call,
because §6 of the nested-match design scanned arm bodies with the
positivity check's `expr_mentions`, which answers "yes" for every block, and
`if let` branches are blocks. The scan is now the self-call walk
(`measure::mentions` over `surface::walk_expr`), which enters blocks.

Tests: `lib/_tests/lang/record_pattern_tests.hthr` (computation in each
arm, braced = positional by `refl` at a neutral record, nesting, `if let`,
record `let`, and the elaboration refusals as `// expect-error:`), and the
parse-time boundaries in `crates/elab/tests/named_patterns.rs`.
