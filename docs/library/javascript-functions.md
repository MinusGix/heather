# Which parameter lists are rejected?

```js
function f(a, a = 1) {}
function g(a, a = 1,) {}
function h(a, ...a) {}
```

Consider each definition in a separate non-strict script. Five tested
shells rejected all three. The second definition differs from the first
only by a trailing comma. Yet the [2026 grammar](https://tc39.es/ecma262/2026/#sec-parameter-lists)
attaches the non-simple duplicate check to just one alternative,
`FormalParameters : FormalParameterList`. It catches the first definition
and misses the other two. [TC39 issue #4068](https://github.com/tc39/ecma262/issues/4068)
describes this gap.

## Read the rule with its production

```sh
scripts/ecma-import/translate.py --show ParameterEarlyErrors
scripts/capped target/release/heather check examples/javascript/early_coverage.hthr
```

The [reader](../../scripts/ecma-import/early_schema.py) associates each
list of early errors with its grammar block. An inline grammar reference
in an earlier list item must not change that association. The
[index](../../examples/javascript/README.md#parameter-early-errors)
links each selected condition and counts the other conditions. The 18
selected items across eight clauses cover local directives and unique
parameter names in functions, generators, async functions, async generators,
methods, setters and arrows. These conditions are prose. They do not
increase the count of algorithm blocks.

The [compiler](../../scripts/ecma-import/early_model.py) reads Boolean
polarities and conjunctions and calls the operations for the right child.
The ES2025, ES2026 and draft comparisons check the predicates on arbitrary
inputs. A change from `and` to `or` must fail the comparison even if the
algorithm for `IsStrict` still agrees.

## A directive inside a function

```js
"use strict";
function good(a = 1) {}
function bad(a = 1) { "use strict"; }
```

Both functions are in strict code. Only the second places a directive in
a function with non-simple formal parameters. The error depends on the
body's **own** directive prologue. [`Early::reason`](../../examples/javascript/early_local.hthr)
reduces the eleven conditions to a test for an exact directive token in
the prologue and a rest, pattern or initializer in the parameter list.
An expression body cannot have a directive. `wrong_test` characterizes
every false positive that would result from substituting the enclosing
code's strictness together with the local test.

## The scope of the correction

[`Early::published`](../../examples/javascript/early_rules.hthr) is the
translation of the non-simple duplicate rule. It is retained even when
checking [a proposed extension](../../examples/javascript/parameter_repair.hthr)
to the three remaining nonempty alternatives. The correction is local
to this comparison. Nothing edits the pinned specification or assumes a
future TC39 decision.

| Parameter text | Published check in a sloppy function | Proposed check |
| --- | --- | --- |
| `a, a` or `a, a,` | Pass | Pass |
| `a, a = 1` | Reject | Reject |
| `a, a = 1,` | Pass | Reject |
| `a, ...a` | Pass | Reject |
| `...[a, a]` | Pass | Reject |

All entries mean only the [selected checks](../../examples/javascript/early_coverage.hthr).
`enforced` proves when a separate uniqueness rule applies. Methods and
parenthesized arrows already require unique names. Strict functions also
apply the unique-parameter rule. A bare arrow binds a single name.

`preserves` proves that every rejection survives the change. `repair`
characterizes **all** new rejections. The head must be a non-strict
function declaration or expression in one of the four function families.
Its list must be non-simple, contain repeated bound names, and consist
of rest alone, a list with a trailing comma or a list followed by rest.
These conditions include duplicates inside one destructuring pattern.
`criterion` combines the two kinds of error into a single test.

The [input](../../examples/javascript/early_inputs.hthr) supplies the parse
shape, the directive statements, the surrounding code and the list of
bound names. The laws hold for any list of names. Relating that list to a
source program requires the actual `BoundNames` operation. Other errors
can still reject a program, including an invalid cover grammar or a name
shared by a parameter and a lexical declaration in the body.
