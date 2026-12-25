# Heather style guide

Run `heather fmt --write <file-or-directory>` before submitting Heather code.
Its output is authoritative. Use `heather fmt --check` with the same paths
to check without writing.

## File layout

Start with a short `//` module header explaining the file's purpose. Group
imports together, then leave one blank line before the first declaration.
Separate declarations by one blank line, including inside namespaces.
End the file with a single newline.

```heather
// A table entry pairs a natural key with its stored value.
import std::num;

struct Entry {
    key: Nat,
    value: Nat,
}

namespace Entry {
    fn empty(k: Nat) → Entry { Entry { key: k, value: 0 } }

    fn read(e: Entry) → Nat { e.value }
}
```

Indent four spaces per level. Give each field, variant or method of a
`struct`, `inductive`, `codata` or `class` its own line. Empty bodies can
use `{}`. Use `→` for return types and function types. Use a colon before
a theorem's goal. Skip manual alignment padding. There is no line-width
limit. When a line gets very long, look for what makes it long.

## One spelling each

Agreed with Minus on 2026-12-22. The formatter does not make these changes yet
([[one-spelling-pass]]), so write new code this way.
[How code is laid out](library/layout-design.md) has more rules to choose from.

- A lambda is `λ x => e`. If its argument is `Unit`, it is `λ => e`.
- "`d` divides `n`" is `d ∣ n`.
- A theorem ends in a block: `theorem t(…): P { proof }`.
- A statement says `a = b`. `a == b` is the test that gives a `Bool`.
- `let` and `have` use `:=`, and so does assignment in a loop.
- A signature broken over lines has its `{` on a line of its own. A signature on
  one line ends with it.
- A long signature is broken by what its parameters are, not where the line happens
  to be full: values together, plain facts about one of them together, and each
  condition of its own on its own line. The order stays.

  ```heather
  theorem Mod::pow_back(
      { p, q, k: ℕ },
      hp: Prime(p), hq: Prime(q),
      apart: ¬(p = q),
      once: k % ((p - 1) * (q - 1)) = 1,
      x: Mod(p * q),
  ): x ^ k = x
  {
  ```
- If a signature is broken, its body has lines of its own too, also a short one.
- An `if` is on one line, or all its branches are open. Never
  `if c { x } else {` with more lines after it.
- A statement made of several with `∧` is on one line, or has a line for each of
  them, with the `∧` in front. Only the outermost ones break: what is inside of
  brackets stays together. The same for `∨` and for a chain of `→`.

  ```heather
  out.text = shows ++ files.flat_map(shown)
  ∧ errors.text = says ++ files.flat_map(complaint)
  ∧ fine = files.all(well)
  ```

  Where a theorem has a chain of `→` that is too long for a line, the conditions
  are often better off as parameters, each with a name.
- Every step of a `calc` has a left side. `_` is the end of the step above, and
  something that computes to it can stand there too, to show it in another form:
  `_ = b := h`, not `= b := h`.
- No brackets that do nothing: `f(x).left`, not `(f(x)).left`.
- A function that is called has its `()`, also when there is nothing in it:
  `it.next()`, `xs.partition()`, `Vec::new()`. A field has none: `p.fst`. A
  theorem without arguments has none either: `h.symm`, `hf.neg`. A proof isn't
  computed, so there is no work that `()` would point at. A function that is
  declared without `()`, `fn origin → Point`, is a value, and so is a type:
  write `origin` and `Scope`. `heather check` refuses anything else.
- What a function is mostly about stands before the dot: `xs.map(f)`, `n.range()`,
  `x.dot(y)`. For two of the same kind both are fine, `gcd(a, b)` and `a.gcd(b)`.
  What makes a value of a type is named after the type: `Matrix::of(rows)`.
- An equation is turned around with `h.symm`, and two are joined with `h.trans(g)`.
- What a type holds comes before its sizes, all in `<…>`: `Matrix<K, m, n>`,
  `Buffer<A, n>`, `Lanes<u32, 4>`. The same in functions, `<K: Semiring, n: ℕ>`.
  Round brackets are for a type that only has a number, `BitVec(8)`, or that says
  something, `Distance(g, s, a, d)`.
- A `Vec<A>` grows, an `Array<A, n>` or `[A; n]` has exactly `n` items, and a
  `Vector<K, n>` is the one of linear algebra.
- Code in documents, comments and sketches follows these rules too: `a * b` and
  `1`, not `M.mul(a, b)` and `M.one`.

[The surface plan](library/surface-plan.md) lists the notation that is still
missing, and where each piece stands.

## Names and construction

- Use `UpperCamelCase` for types, inductives, structs, classes and
  namespaces, including construction clusters such as `Yoneda::eval`.
- Use `snake_case` for functions, methods, values and locals.
- Use lowercase `true` and `false` for `Bool`. Write `False` or `⊥` for
  propositional bottom. Avoid raw `Empty` as a proof target for falsehood.
- To use that a proposition is true or false, write `if h: x = 0 { … } else { … }`.
  `h` is the proof in both branches. Nobody has to know what decides it, so no
  `match Mod::eq_dec(x, 0)`.
- A condition that has a name in mathematics gets one: `mono: Monotone(f)`, not
  `mono: ∀ x, y: L, x <= y → f(x) <= f(y)`. The same for `Injective(f)`.
- Names in a file that share a prefix belong in a namespace: `t.len()` and
  `t.join(u)`, not `seg_len(t)` and `seg_join(t, u)`. `scripts/prefixes` finds them.
- Lemmas about a function that isn't a type live in a namespace with its name:
  `window::len`, `totient::pos`. The function itself belongs to the type that it is
  about: `xs.window(1, 3)`.
- A lemma stands in the file of what it is about, not where it was first needed.
- An operation that is a parameter is written `⋄`: `op as ⋄: A → A → A`
  ([[symbol-on-a-parameter]]).
- Write `↑n` for the step to a larger number type, not `OfNat(n)`, `ofInt(i)`, `K.of_nat(n)` or `Mod::of_nat(n)`.
- A comment is for a reader who doesn't know the file. Say what a theorem means in
  the world, and what it doesn't say, such as that RSA gives the message back, and
  not that nobody else can read it.
- Put constructors, methods and laws in the type's namespace, with
  `fn Type::name` or `namespace Type { ... }`. Prefer `XorFilter::empty`,
  `SwissTable::has`, `Bool::xor` and `Nat::pred` over `type_foo` free
  functions. Never write `Type_foo`. See
  [Names](library/program-and-proof-style.md#4-names) for what to do when a
  name is taken.
- Construct structs with `Type { field: expr }` or `Type::mk(…)`. There are no
  `MkFoo` names. Spell out the first field's colon even for one field.
- Write a pair `(a, b)`. Write `⟨p, q⟩` for a proof of `P ∧ Q` or `P ↔ Q`, and
  `⟨x, h⟩` for a proof of `∃ x, P(x)`. The same forms are patterns.
- Update a record with `r with { field = value }`, and write a closed list as
  `[a, b]`.

## Class bounds and instances

Use `<A: Default>` for a single class and `<A: Cmp + Default>` for several.
The caller can omit the type and the compiler supplies each dictionary.
Use the carrier to select a field or method, including inherited fields.
A value parameter such as `<n: Nat>` still ranges over values of its type.

```heather
fn or_default<A: Default>(o: Option<A>) → A {
    Option::unwrap_or(o, A.default)
}

fn below_default<A: Order + Default>(x: A) → Sort {
    x <= A.default
}
```

Use `requires Convert<A, B>` for a separate constraint. Write
`requires d: Convert<A, B>` when you need the dictionary itself or when
two bounds supply the same field. In that case, use `d.convert(x)`.
A bound such as `<A: Convert<B>>` inserts `A` as the first argument.

A type that occurs once needs no name: `out: &mut impl Write`, and not `<W: Write>(out: &mut W)`.

If a function tests a relation, say which: `<A: Order + Decidable(<)>`, and `<A: Compare>` if it needs all tests of an order. A
statement or definition that only speaks of `x < y` asks for `<A: Order>`, so that it is there for ℝ too. Declare a test as
`inst fn T::test({ x, y: T }) → Decide<R(x, y)>`. Don't declare a `Decidable`, which follows from it.

Prefer `instance` to `inst fn` for dictionary definitions. Put a separate
`requires` clause after the instance target.

```heather
instance Default<Nat> {
    default := 0
}

instance<A: Default> Default<Option<A>> {
    default := Some(A.default)
}
```

## Logic and composition

Write `¬P`, `¬(a = b)`, `∃ x: T, P(x)` and `P → Q`. The formatter
recognizes unqualified `Not(P)` and typed single-binder calls such as
`Exists<T>(|x: T| P(x))`. Use `≈` for
equality up to a class's own relation.

Write `P ∧ Q`, `P ∨ Q` and `P ↔ Q` for propositions, and keep `&&`, `||` and `!`
for `Bool`. Give a class its operators where it is declared:

```heather
class Field<K> { zero as 0: K, add as +: K → K → K, same as ≈: K → K → Sort }
```

Then write `x + y` and `0`, not `K.add(x, y)` and `K.zero`. A test looks for such calls in the library, the examples and
the documents that one reads first, and shows each line with the sign. `K.add` stays the way to pass the
operation itself, as in `cong_args(K.add, p, q)`, and `K.zero` is for a place where nothing else says that it is a `K`.

A function that has a symbol in mathematics says so itself, `fn pow as ^<K: Semiring>(x: K, n: Nat) → K`,
and is then written with it: `2 * x`, `x ^ n`, `∑ i < n, f(i)` and `|x| <= e`, not `x + x`,
`K.pow(x, n)`, `K.sum(n, λ i => f(i))` or `Bound(x, e)`. `K.sum(n, f)` stays the way to pass a
function that has a name. In a `match` on a number, write `m + 1` and not `Succ(m)`. Exclusive or is `⊕`.

Combine functions without a lambda where the operators say it: `f * g`, `c * f`, `-f`, `f ^ 2`
and `g ∘ f`, not `λ x => f(x) * g(x)`. Keep the lambda where the argument is used in another way.

Call a theorem on the proof that is being worked on, `hf.add(hg.neg)`, and by its full name when
there is nothing to start from, `Deriv::constant(c)`.

Write `f ≫ g` for forward composition and `g ∘ f` for function composition.
Both associate to the left and bind more tightly than multiplication.
Parenthesize mixed chains. The syntax operators are `Binary::Then` and
`Binary::Compose`. Link each symbol to a dictionary field in its library.

```heather
designation ≫ := Comp::then;
designation ∘ := Comp::compose;
```

## Proofs and comments

A theorem that only computes one value and that nobody uses is a `test`: `test gcd(1071, 462) = 21;`. Put it below the function that it is about.
The editor shows the tests of the same file with the function.

Try `by decide` for closed decidable goals and `by grind` for facts that
follow from the local context. Use `by omega`, `by ring`, `by abel` or
`by linarith` for the corresponding arithmetic or algebraic reasoning.
Keep routine steps inline with `by omega`, `by decide` or `by grind`.
If `ring` or `linarith` proves it, use that. Use `rw(h);` for what isn't arithmetic, such as
`SeqConverges(xs, u)`, and not a `J` with its motive or a call of `congr` with `refl`s.
When a call ends in one long proof, write `apply f(…);` and the proof after it. When it has a
long proof in the middle, or two, name them, `f(x, ?near, ?far);`, and prove them below. A proof
whose statement is worth reading is a `have` before the call.
Write `d / (1 - c)`, and not `K.inv(1 - c, h)` with a proof. Use `by positivity` for
`0 < a * b` and `0 <= x / 2`, where `linarith` doesn't look into the product.
Leave out a proof that is in scope when the statement says all there is to
say, as in `K.sub_pos`. Write it when it carries the argument, as in
`K.lt_trans(below, small)`.
Avoid a one-use helper such as `atanh_split` when a single tactic
closes the goal. Use the bounds directly on algebraic theorems.

```heather
theorem ring_sq<A: CommRing>(x, y: A): (x + y) * (x - y) = x * x - y * y { by ring }
```

Prefer these tactics to repetitive `match` or `J` proofs. Give intermediate facts
meaningful names and keep each proof block focused on one step.

Use brief `//` comments above key types and public APIs. State invariants,
preconditions and surprising choices. Use a trailing comment for a detail
specific to one field or step. Omit comments that repeat the code.
