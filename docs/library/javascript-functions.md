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

The [parsed head](../../examples/javascript/bound_parameters.hthr) supplies
the parameter tree and body. The model derives the [name list](../../examples/javascript/bound_names.hthr),
simplicity and arity from the same tree. [`Parsed::comma`](../../examples/javascript/bound_comma.hthr)
states when adding a trailing comma changes the published decision.
For the proposed check, `invariant` proves that a trailing comma cannot
change it.

## What does a pattern bind?

```js
function f({ key: [x, , y = 1], ...z }, ...[w]) {}
```

The result is `["x", "y", "z", "w"]`. The property key gives no name.
Neither the hole nor the default expression contributes one. The
inner default also leaves `f.length` at 1. The function's only counted
argument is the outer object pattern. The rest parameter adds a name
and contributes zero to the length.

```sh
scripts/ecma-import/translate.py --show 'ArrayBindingPattern[2,3].BoundNames'
scripts/ecma-import/translate.py --show 'BindingRestElement[1,0].BoundNames'
scripts/ecma-import/translate.py --uses BoundNames
scripts/capped target/release/heather check examples/javascript/binding_order.hthr
```

The [grammar reader](../../scripts/ecma-import/bound_grammar.py) checks
48 nonterminals. Optional symbols expand the 51 explicit algorithms into
64 concrete targets. A further 49 cases delegate to the operation on
their sole child. For instance, `[a, , ...rest]` and `[a, ...rest]`
share a body, while a comma after an object property list may leave
no rest property at all. The [index](../../examples/javascript/README.md#binding-grammar)
links each case to its grammar line and the generated dispatch.

[The compiler](../../scripts/ecma-import/bound_model.py) emits a typed
constructor per alternative. It derives the fields from the grammar
before reading the steps. An algorithm can therefore ignore a genuine
child, such as the parameters of a named function declaration. It
cannot read a missing child. The nine mutually recursive types let
patterns nest without a depth bound.

[`BindingOrder::ordered`](../../examples/javascript/binding_order.hthr)
compares the result on every formal parameter tree with a second
traversal. That traversal starts at the right, prepending each binding
identifier just once. It never concatenates two growing lists. Equality
of the resulting lists checks both order and multiplicity. Reversing
two operands in an imported concatenation type-checks but invalidates
the proof. The [regression test](../../scripts/ecma-import/test.py)
repairs the changed step at its production and path. The same correction
is stale against the original release.

## Which parameters contain an expression?

All four functions bind `x` once. Read across the table before trying
to infer the parameter syntax from a function's length.

| Parameter text | Simple | Contains an expression | Has an outer initializer | `length` |
| --- | --- | --- | --- | ---: |
| `x` | yes | no | no | 1 |
| `{k: x}` | no | no | no | 1 |
| `{[k]: x}` | no | yes | no | 1 |
| `x = 0` | no | yes | yes | 0 |

[`Parsed::possibilities`](../../examples/javascript/expression_arity.hthr)
proves that these are **all four possible combinations of the three
flags**. It constructs a one-parameter witness for every compatible
triple and every given name in the model. The restrictions hold for
arbitrary parameter lists. A simple list contains no expression, and
an expression-free list has no outer initializer. [`list_tests`](../../examples/javascript/expression_arity.hthr)
applies this statement directly to the generated `HasInitializer` and
`IsSimpleParameterList` on a nonempty list. The head theorem also covers
setters, unique parameters, plain and async arrows, including a successfully
refined cover. It assumes the syntax tree, before checking early errors.

`counts_non_rest` shows that without an expression the length counts all
non-rest parameters. The reverse implication fails. `{[k]: x}` and
`{k: x = 0}` both contribute one to length. The rest parameter
`...{[k]: x}` contributes zero, even though it contains an expression.
An outer initializer can stop the count before a later expression.

The [two imported operations](../../examples/javascript/README.md#parameter-expressions)
share the grammar with `BoundNames`. The 23 source blocks cover 29
explicit targets. Another 20 targets delegate to their only child.
`BindingElement` with a pattern delegates when the initializer is
absent. With an initializer it returns true immediately. The key
expression in `{[0]: x}` counts even though the expression is a literal.

[`BindingOrder::sites`](../../examples/javascript/binding_order.hthr)
gives an independent characterization. Its traversal visits arbitrary
nested patterns, including elisions and rest, and records each computed
key, default site and binding identifier. Dropping the expression sites
gives exactly `BoundNames`. `ContainsExpression` is true precisely when
the list has a key or a default site. A default site marks a potential
evaluation. A supplied value can skip it.

```sh
scripts/ecma-import/translate.py --show 'BindingProperty[1,0].ContainsExpression'
scripts/ecma-import/translate.py --show 'BindingElement[1,0].ContainsExpression'
scripts/ecma-import/translate.py --uses IsComputedPropertyKey
scripts/capped target/release/heather check examples/javascript/expression_arity.hthr
```

## An arbitrary gap between arity and bindings

[`Parsed::simple`](../../examples/javascript/bound_arity.hthr) proves
that a simple head binds exactly as many names as its expected argument
count. Count occurrences, even when two are equal. For non-simple
heads [`Parsed::independent`](../../examples/javascript/bound_independent.hthr)
constructs **any expected argument count and any list of names**.
For example, the following has count 2 and the names `["x", "y", "z"]`.

```js
function g({}, {}, ...[x, ...[y, ...[z, ...[]]]]) {}
```

Each empty object pattern adds one to the count and introduces no
binding. The final rest pattern carries the entire list. `every_arity`
proves that the published and proposed checks differ for this family
exactly when the chosen list contains a duplicate. The bound concerns
the mathematical count in the specification. Actual parsers can have
implementation limits.

## Why a default export does not bind its name twice

An anonymous default declaration already contributes `"*default*"`.
A named declaration contributes its identifier. The export rule
appends the marker only when absent. [`Names::exported_function`
and `exported_class`](../../examples/javascript/bound_default.hthr)
prove the result has no duplicates and contains the marker exactly
once. For a named declaration with a distinct name the result is
`[name, "*default*"]`. The theorem includes generators and async forms,
and does not need to assume that a decoded identifier differs from
the marker. An expression contributes just the marker.

For names passing [the character checks](#which-characters-can-occur-in-a-name),
[`fresh`](../../examples/javascript/identifier_exports.hthr) discharges
the remaining assumption. A decoded identifier cannot begin with `*`,
so the named forms always produce the two distinct entries in that
order. The same argument separates ordinary names from private ones,
whose string values always begin with `#`.

The input to these theorems is a projection of an already parsed tree.
Identifier leaves carry their decoded `StringValue`. The caller still
supplies the grammar context, successful cover refinements, the body
statements and enclosing code. A string chosen as an identifier value
need not be lexically possible. Other early errors can reject the
program. [The combined check](#can-a-body-hide-a-parameter-error) adds
conflicts with lexical declarations in the body.

## What information survives extracting the declaration?

```js
async function* entries(a, b) {}
```

The enclosing `Declaration` contains a `HoistableDeclaration`.
Its child is an `AsyncGeneratorDeclaration`. The first step in
`DeclarationPart` follows a chain production. Only the second step
has an explicit rule. The [production table](../../examples/javascript/README.md#declaration-parts)
shows both edges, including the one without a numbered step.

```sh
scripts/ecma-import/translate.py --show 'Declaration[0,0].DeclarationPart'
scripts/ecma-import/translate.py --show 'HoistableDeclaration[3,0].DeclarationPart'
scripts/ecma-import/translate.py --uses DeclarationPart
scripts/capped target/release/heather check examples/javascript/part_laws.hthr
```

The [result type](../../examples/javascript/part_inputs.hthr) keeps
the four function kinds, classes and lexical declarations separate.
The [generated operation](../../examples/javascript/declaration_parts.hthr)
returns the child with its full binding tree. It keeps the parameter
structure even though those parameters contribute nothing to the
names bound in the surrounding scope.

[`Part::extract` and `Part::restore`](../../examples/javascript/part_laws.hthr)
are inverse laws on these trees. `wrap` reconstructs exactly the
outer productions. `Part::same` therefore distinguishes any two
different declarations in the projection. `Part::preserves` proves
that computing `BoundNames` and `IsConstantDeclaration` directly on
the extracted child agrees with computing both on the original tree.
Dropping a function name or always rebuilding a `let` breaks the
inverse law. Erased details such as the function body are outside
this claim.

## What does a scope bind?

Consider one list of statements in two positions.

```js
var x;
function x() {}
```

| Where the list appears | Lexically declared names | Variable names |
|---|---|---|
| Inside a block | `[x]` | `[x]` |
| At the top of a script or function body | `[]` | `[x, x]` |

A variable declaration contributes to both rows. A function declaration
changes category. Order and repetitions matter for the later checks on
these lists. [The example proof](../../examples/javascript/scope_examples.hthr)
works for every decoded name and every projected parameter list.
It computes the static queries before asking which programs are valid.

### Follow one computation

The [scope table](../../examples/javascript/README.md#scope-queries)
covers 41 nonterminals. A grammar alternative can have several methods.
The eight methods share 114 concrete alternatives, 222 explicit targets
and 107 implicit delegations. They come from 147 numbered algorithms.
For instance, a `switch` can have cases before or after its default clause.

```js
switch (mode) {
  default: let d;
  case 1:  let a;
}
```

The answer is `[d, a]`. The only `CaseClauses` is still the **second**
one. The first is absent. The grammar reader numbers occurrences before
expanding optional children. Compare the `[1,1]` and `[1,2]` rows in
the [generated dispatch](../../examples/javascript/scopes.hthr).
They call the same rule with different optional arguments.

```sh
scripts/ecma-import/translate.py --show 'CaseBlock[1,1].LexicallyDeclaredNames'
scripts/ecma-import/translate.py --show 'Block[0,1].LexicallyScopedDeclarations'
scripts/ecma-import/translate.py --uses TopLevelVarDeclaredNames
scripts/capped target/release/heather check examples/javascript/scope_examples.hthr
```

The [step reader](../../scripts/ecma-import/scope_steps.py) follows
local bindings through tests, singleton lists and concatenations.
The [compiler](../../scripts/ecma-import/scope_model.py) checks the
receiver, position, result type and availability of each child. For
example, a top-level variable query on a `Statement` needs the guard
that identifies a `LabelledStatement`. The [input types](../../examples/javascript/scope_inputs.hthr)
keep this distinction. An ordinary statement supplies just its variable
answer. A labelled one also supplies the results needed under the guard.

`Scope::Tree(k)` is indexed by the nonterminal `k`. A `Catch` cannot
occupy the `Finally` slot. `Scope::fold` computes all the selected
answers together. In particular it retains both views of a statement
list until the surrounding production selects one. It reuses the binding
trees for patterns, variable declarations, functions, classes and
imports. It discards expression contents and keeps the presence bits
of optional expressions. The projection accepts more trees than a real
parser, for example a return outside a function. The proofs apply to
this larger domain. They omit the additional Annex B productions.

The empty block has a rule returning no lexical names. The selected
specification gives it no `LexicallyScopedDeclarations` rule. Conversely
the empty module has both declaration rules but neither name rule.
`Scope::fold` returns `None` for these gaps. This is distinguishable
from a defined empty list. Use `--show 'Module[0,0].VarDeclaredNames'`
to see one of the gaps. There is no such gap on `ModuleBody`.

### Can the declarations recover the names?

For a script, flattening the bound names of the lexical declarations
recovers the lexical names **in order**. The corresponding law holds
for variable declarations. It also holds on both views of a statement
list, for function bodies and across switch cases.
[`Scope::accounts`](../../examples/javascript/scope_accounts.hthr)
proves the laws by induction on the tree. It distinguishes an inner
declaration from a whole `Declaration` in the top-level lexical list.
The [order laws](../../examples/javascript/scope_laws.hthr) check the
order independently. `Scope::order` proves that appending any two
nonempty statement lists concatenates all eight answers in the same
order. A simultaneous reversal of names and declarations breaks the
independent order test.

Modules give a precise exception. Compare these two modules.

```js
import i from "m";
export default function f() {}
```

```js
import "m";
export default class {}
```

| Module | Lexical names | Names from scoped declarations | Extra names |
|---|---|---|---|
| Default import and named function | `[i, f, *default*]` | `[f]` | `[i, *default*]` |
| Side-effect import and unnamed class | `[*default*]` | `[*default*]` | `[]` |

An import can bind names without supplying local declarations. A
named default export adds the synthetic name after the declared name.
An anonymous class already binds the synthetic name. The
[origin list](../../examples/javascript/scope_origins.hthr) explains
both results in a single pass over the module items. Each origin emits
its own names and declarations at its own position. The extra names
need not form a suffix of the module's answer.

[`Scope::excess` and `Scope::recover`](../../examples/javascript/scope_extras.hthr)
show that the length difference is exactly the number of extra entries,
and that flattening the declarations recovers the lexical names if
and only if the extra list is empty. The variable list always agrees.
Neither result assumes distinct names or successful linking.

## How does a tree keep its spelling?

```js
{ let x ; var \u0078 ; }
```

The spelling of the two names differs. Their decoded values agree.
Both facts matter if an engine reads one string while the formal
calculation uses a different projection.

```sh
scripts/ecma-import/translate.py --show 'FunctionDeclaration[0,0].Source'
scripts/ecma-import/translate.py --show 'CaseBlock[1,1].Source'
scripts/capped target/release/heather check examples/javascript/phrase_laws.hthr
```

[`Syntax::Phrase<A>`](../../examples/javascript/phrase.hthr) pairs
source tokens with a value of type `A`. A generated constructor
assembles both fields from the same inputs. The [binding](../../examples/javascript/README.md#binding-grammar)
and [scope](../../examples/javascript/README.md#scope-queries) tables
link to these functions in the **Spelling** column. Look up the
keyword constructors under [constant declarations](../../examples/javascript/README.md#constant-declarations)
and property names under [parameter expressions](../../examples/javascript/README.md#parameter-expressions).

| Example input | What contributes tokens | What survives the projection |
|---|---|---|
| Named function | Keyword, name, parameters, body and punctuation | Name and parameters |
| `if` with `else` | Test and both branches in order, with keyword and punctuation | Both branches in order |
| Empty formal parameters | No tokens | `NoFormals` |
| Covered async arrow head | The successfully refined `AsyncArrowHead` | That same refined child |
| Identifier | The original spelling accepted by the identifier parser | Its decoded value |

The [generator](../../scripts/ecma-import/syntax_forms.py) uses the
same expanded alternatives as the folds. Of the 114 scope alternatives,
11 already have binding constructors. This gives 113 binding forms,
103 further scope forms, two keywords and six property-name forms.
The printer puts one space
between tokens. An empty expansion adds no space. It preserves raw
identifier escapes and the contents of supplied tokens. It does not
reconstruct discarded whitespace or comments.

The [proofs](../../examples/javascript/phrase_laws.hthr) connect the
tokens with the early errors. For any two certified identifier spellings
`s` and `t`, `Syntax::source` gives the exact text of the block above
with those spellings. `Syntax::conflict` proves that its variable
overlap diagnostic is true exactly when unescaping `s` and `t` gives
equal sequences of code points. Neither strict mode nor web support
affects this diagnostic. Binding admissibility is a separate check.

The printer leaves 24 categories open, including `Expression` and
`ClassTail`. A caller supplies the tokens in a `Fragment` indexed by
the expected category. A class tail cannot fill an initializer slot.
The type does not prove that the supplied tokens parse in that category.
The same limitation applies to a hand-built `Phrase`. The source laws
refer to the generated constructors. They assume a successful cover
refinement and make no general parser round-trip claim.

## Which declarations conflict?

```js
{ var x; function x() {} }
```

The [scope queries](#what-does-a-scope-bind) put `x` in two different
lists inside the block. This is a syntax error even on a web host.
Remove the braces and the same statements pass the script checks.
Both declarations now contribute to the variable list. Repeated variable
names are allowed by these rules.

[The index](../../examples/javascript/README.md#declaration-conflicts)
links 31 list items at 21 production groups in 15 clauses. It gives the
number of other conditions in each list. A single production group can
include several alternatives. Each [generated function](../../examples/javascript/scope_errors.hthr)
takes a tree of the required kind. For a group with several conditions,
the result keeps a separate Boolean for each one.

| Site | Conditions in this selection |
|---|---|
| Script, module, function body, class static block | Duplicate lexical names and overlap with variable names |
| Nonempty block and `switch` | The same tests with a host exception for certain duplicate names |
| `catch` with a parameter | Duplicate parameter names and overlap with lexical names or variable names |
| Classic `for` with a lexical declaration | Overlap with variable names in the body |
| `for-in`, `for-of` and `for-await-of` with a lexical declaration | Binding `let`, overlap with variable names in the body and duplicate bindings |
| Function declaration or expression, method, setter, arrow | Overlap of parameter names with lexical names in the body |

```sh
scripts/ecma-import/translate.py --show ScopeEarlyErrors
scripts/ecma-import/translate.py --uses LexicallyDeclaredNames
scripts/ecma-import/translate.py --uses IsStrict
scripts/capped target/release/heather check examples/javascript/conflict_examples.hthr
```

The [reader](../../scripts/ecma-import/conflict_schema.py) identifies
a production before reading its list. It treats the two conditions
nested in the optional block rule as part of the same test. In ES2025
it checks the main rules **and** the three linked alternatives in
Annex B. The ES2026 text places the exceptions inline. The edition
proofs compare the generated functions on arbitrary projected arguments,
including both choices of the host flags. The clauses also discuss
other tests, such as `super` use, which remain outside this selection.

### When can two valid lists share a scope?

For a script, three of the four pairs of name lists must be disjoint.

| First list | Second list | Shared names allowed |
|---|---|---|
| Lexical | Lexical | No |
| Lexical | Variable | No |
| Variable | Lexical | No |
| Variable | Variable | Yes |

[`joined`](../../examples/javascript/conflict_merge.hthr) proves that
these three disjointness conditions and success on the two parts are
necessary and sufficient. The two results for function bodies and
class static blocks are identical to the script's on the same list.
The block version uses the ordinary scope projection. Its first
condition can change under the web extension.

```js
{ function x() {} function x() {} let y; }
{ function x() {} function* x() {} }
```

The first block passes these checks on a web host in non-strict code.
A declaration of `y` has no bearing on which declarations bind `x`.
Changing `y` to `x` introduces a conflict. The second block fails
because a generator is a different kind of declaration.
[`functions`](../../examples/javascript/conflict_names.hthr) characterizes
the exception by quantifying over every declaration that binds each
repeated name. [`web_join`](../../examples/javascript/conflict_functions.hthr)
uses the proof that declarations account for all names to establish
the exact condition across a join. Each shared lexical name must be
bound exclusively by ordinary function declarations on both sides.
The restrictions on overlaps involving variable names stay the same.

[`block_swap`](../../examples/javascript/conflict_functions.hthr) allows
swapping the two parts under **any** host flag with the surrounding
strictness fixed. It preserves the answer to these checks. Reordering
can still change which directive applies or which function executes.

The [catch exception](../../examples/javascript/conflict_bindings.hthr)
is independent of strictness. Compare these in separate scripts.

```js
try {} catch (x)   { var x; }
try {} catch ([x]) { var x; }
```

Both parameters have the same bound names. The web extension permits
only the first redeclaration. A lexical declaration of `x` conflicts in
both cases. [The examples](../../examples/javascript/conflict_examples.hthr)
hold for any decoded name, without assuming that every string is an
admissible identifier.

### Can a body hide a parameter error?

```js
function f([x], x,) { var x; }
function g([x], x,) { let x; }
```

In non-strict code the trailing comma hides a duplicate under the
[published parameter tests](#the-scope-of-the-correction). The body of
`g` independently rejects the same parameter list. Only `f` changes
its result under the proposed correction.

[`Parsed::Source::Function`](../../examples/javascript/conflict_head.hthr)
uses one tree for the parameters and statements. A standalone string
literal supplies its raw token to the directive check and an expression
statement to the scope check. Both operations see the same order. An
expression-bodied arrow has no statement-list checks.
[`collision`](../../examples/javascript/conflict_parameters.hthr) covers
all twelve head checks, including the different forms of async arrows.
`difference` proves exactly when the proposed parameter correction
adds an error after checking the body. In addition to the original
parameter conditions, the body must pass its own two checks and its
lexical names must be disjoint from the parameter names. `comma_change`
specializes this to the effect of adding one trailing comma.

These theorems start with projections of parsed nodes. They do not
parse source, traverse every nested function, check all early errors
or implement the runtime web declarations. In particular, a passing
module can still have missing or duplicate exports.

## Can declaration order change the verdict?

Compare these two *modules*. In a script both can declare the same
variable. In a module the function binds a lexical name, so each
module has a lexical name that is also declared by `var`.

```js
function x() {} var \u0078;
```

```js
var \u0078; function x() {}
```

[`ScopeCheck::module_join`](../../examples/javascript/module_laws.hthr)
characterizes passing the two declaration checks for any concatenation
of module item lists. Both pieces must pass separately and satisfy
the cross checks in [`merge`](#when-can-two-valid-lists-share-a-scope).
`module_swap` follows even when imports contribute names without
declarations. The order of the actual name lists can change.
`Syntax::module_conflict` and `module_conflict_reversed` specialize
the result to a function and a variable. For all four function kinds
and two certified name spellings, the conflict holds exactly when
the decoded code point lists coincide. This says nothing about
other module errors, linking or the effects of reordering evaluation.

A second pair illustrates a conflict shared by different productions.

```js
try {} catch ([x]) { let \u0078; }
function f([x]) { let \u0078; }
```

[`ScopeProbe::shared`](../../examples/javascript/pattern_agreement.hthr)
allows **any** binding pattern and lexical declaration. The lexical
conflict of a catch clause is exactly the parameter-to-body conflict
in eleven function forms, covering regular functions, methods,
setters and arrows. A bare async arrow cannot take a pattern.
`inputs` spells out the two examples for arbitrary names. `catch_alias`
and `function_alias` again reduce the comparison to decoding. When the
names agree, `reject` rules out accepting either program under any
of the three policy switches, regardless of inherited strictness.

### What does the engine comparison check?

```sh
scripts/ecma-import/compare-conflicts.py --engine node --replay
scripts/ecma-import/compare-conflicts.py --engine node --modules --replay
scripts/ecma-import/compare-conflicts.py --engine qjs --policy web --diff
scripts/ecma-import/shell_tests.py target/ecma/test262 --engine node --group scope
```

The [case generator](../../scripts/ecma-import/conflict_cases.py)
chooses typed derivations. The [serializer](../../scripts/ecma-import/source_terms.py)
shares common subtrees and presents proposed identifier parses for
Heather to check. A [sample](../../examples/javascript/scope_probe.hthr)
packages tokens, a parsing goal and a policy-dependent check.
For a [function](../../examples/javascript/scope_function_probe.hthr),
`projections` relates the statement list to the directive prologue
and its tokens. For **every** input the [driver](../../scripts/ecma-import/conflict_probes.py)
requires a theorem equating the sample's goal and printed source with
the pair sent to the engine. It then checks three compilation predictions.

* `core` applies the published checks without either web exception.
* `web` enables the block and switch exception and the catch exception.
* `amended` additionally applies the local non-simple parameter repair.

All three are scored. The exit status reflects the policy selected by
`--policy`, defaulting to `amended`. Each distinct disagreement between
a policy and an observed result gets an inequality. A shared result
from several engines only needs one such proof. The sources use fixed
expression fragments, explicit delimiters, spaces and no line breaks.
The equations check printing. They do not show that a general parser
recovers the chosen tree or that every other early error has been
excluded. The engine reports themselves are empirical.

| Engines, each | Core bodies | Web bodies | Amended bodies | Modules, all policies |
|---|---:|---:|---:|---:|
| Node 24.22.3 and 26.15.1, SpiderMonkey 128.14.0, Chromium 156, Firefox 153 | 1,108 | 1,116 | 1,140 | 258 |
| QuickJS 2025-04-26 and 2026-06-04 | 1,082 | 1,090 | 1,114 | 218 |
| **Inputs per engine** | **1,140** | **1,140** | **1,140** | **258** |

The bodies compile via `Function` or `AsyncFunction` without invocation.
They include blocks, switches, class static blocks, loop heads, catch
parameters and nested functions. Eight inputs separate core and web,
four of them catches. Twenty-four further inputs isolate the parameter
repair. The 26 remaining QuickJS differences are accepted collisions
with an array pattern, four in catches and 22 in functions.
The module tests use self-contained files or browser blobs without
imports. Both QuickJS releases accepted 40 collisions when a function
preceded a matching `var`. Each rejected the same 40 pairs in reverse
order. Both Rust kernels accepted the source and prediction equations
and 134 body and 120 module inequalities across the three policies.

[The Test262 selection](../../scripts/ecma-import/shell_tests.py)
at `3bdf15a6` pins 231 files and their harnesses, including the entire
`switch/syntax/redeclaration` directory. Each of the five shells passed
323 of 324 runs. Six Annex B cases require `$262.evalScript`. The driver
checks that a later Script can see an earlier lexical binding and that
the new global variable cannot be deleted. All five passed these cases.

The two QuickJS versions failed `block-decl-func-skip-arguments.js`.
After a block function named `arguments`, they retained the arguments
object. Both Nodes and SpiderMonkey instead failed
`block-decl-nested-blocks-with-fun-decl.js`. They returned the inner
function's value, 2, where the test expects the outer one's 1. These
two runtime outcomes are outside the static comparison.

## When can a successful assignment leave the old value?

```js
(function f() {
    const written = (f = 42);
    return [written, typeof f];
})()
```

In a non-strict Script this returns `[42, "function"]`. The name of a
named function expression has an immutable, non-strict binding. A sloppy
write to it succeeds without changing its value. A `const` binding is
immutable and strict even in a sloppy Script. Writing to it throws.
The binding's own strictness and the strictness of the reference are
separate inputs.

```sh
scripts/ecma-import/translate.py --show DeclarativeEnvironmentRecord.SetMutableBinding
scripts/ecma-import/translate.py --uses InitializeBinding
scripts/capped target/release/heather check examples/javascript/declarative_scope.hthr
```

The [reader](../../scripts/ecma-import/declarative.py) consumes 39 steps
in `NewDeclarativeEnvironment` and ten concrete methods. It binds the
receiver separately from the parameters. The prefix above distinguishes
the declarative method from the older object method named `SetMutableBinding`
in the index. The [generated code](../../examples/javascript/declarative.hthr)
uses three distinct states for a name.

| Entry | Resolves here | Local read |
|---|---|---|
| `None` | No | Outside the method's domain |
| `Some(LocalBinding::mk(mode, None))` | Yes | Throws `ReferenceError` |
| `Some(LocalBinding::mk(mode, Some(v)))` | Yes | Returns `v`, including `Undefined` |

The [input types](../../examples/javascript/declarative_inputs.hthr)
pair deletion permission with mutable bindings and the strict flag with
immutable bindings. The snapshot holds a map from exact UTF-16 names and
an outer handle. The caller owns the fresh identity and links a finite
chain of records. The constructor creates the empty snapshot.

Each `Assert` about the previous entry becomes a proof argument. For
example, the missing-name branch of a sloppy write first proves
vacancy. Calling `InitializeBinding` then requires the precise binding
just reserved. Reversing the deletion flag in the generated creation
method breaks the proof at this call. The [binding laws](../../examples/javascript/declarative_laws.hthr)
show that the recreated binding reads back as the new value and can
be deleted again. The `frame` lemma preserves all other names.

The [scope proofs](../../examples/javascript/declarative_scope.hthr)
compose those methods with `GetIdentifierReference`, `GetValue` and
simple assignment. `LocalRecord` loads and saves the same location
throughout evaluation. `EnvironmentMethods` requires a total action even
for a direct read or delete of a missing name. `OutsideBindingDomain`
leaves those actions universally quantified. The proofs for resolved
names hold for **every** choice. No JavaScript exception is assigned to
a failed specification premise.

- `temporal_dead_zone` shows why looking up a local before initialization
  throws even when an outer record could answer.
- `write_read` and `silent_assignment` give the two possible successful
  behaviors of a write to an initialized local.
- `deleted_binding` considers a right operand that removed the selected
  binding. The reference retains its original location. A strict write
  throws and a sloppy write recreates the binding there.
- `const_assignment` throws in the state reached after the right operand.
  If that operand itself throws, `abrupt_rhs` preserves the exception
  and its state, even when the target is immutable.

The example assumes the binding mode supplied by named function
instantiation. These proofs start at an environment and a right operand.
They do not yet derive either from an executable function body.

## When does a prototype point back to its constructor?

```js
function F() {}
F.prototype.constructor === F  // true
F.prototype = {}
F.prototype.constructor === F  // false
```

The initial link comes from a property definition. Merely assigning
a new object to `F.prototype` does not create a backlink on that object.
[`MakeConstructor`](https://tc39.es/ecma262/2026/#sec-makeconstructor)
also has a path that takes a supplied prototype at creation time.

| Property written | When | Writable | Enumerable | Configurable |
| --- | --- | --- | --- | --- |
| `F.prototype` | Both paths | Argument, default true | No | No |
| `prototype.constructor` | Only when creating the prototype | Same flag | No | Yes |

```sh
scripts/ecma-import/translate.py --show MakeConstructor
scripts/ecma-import/translate.py --uses DefinePropertyOrThrow
scripts/capped target/release/heather check examples/javascript/promotion_laws.hthr
```

The [translation](../../examples/javascript/promotion.hthr) chooses
the appropriate `[[Construct]]` method for an ECMAScript or built-in
function and sets `[[ConstructorKind]]` to `~base~`. `IsConstructor`
tests for the internal method. It makes no property lookup.
The result records the method, kind, optional allocation and property
definitions. [`allocated`](../../examples/javascript/promotion_laws.hthr)
checks the allocation against `OrdinaryObjectCreate` with the current
realm's `%Object.prototype%`. [`perform`](../../examples/javascript/promotion_store.hthr)
runs the definitions through `DefinePropertyOrThrow` on ordinary storage.

For an ECMAScript function, `linked` proves both descriptors above
after the writes, with any choice of writability. `supplied` proves
that every property of any distinct object is preserved when the caller
supplies the prototype. No assumption on its extensibility is needed.

The first two assertions apply only to an ECMAScript function.
For a built-in using ordinary property storage, `possible` proves an
exact condition for normal completion. Given room for any new prototype,
the final descriptor must be compatible with the function's current
property and extensibility. `closed_builtin` exhibits why this matters
in the abstract model. A non-extensible built-in with no own `prototype`
fails that definition. The example makes no claim that a particular
specification caller passes such a built-in.

## What does a new function capture?

Three parts of a function's environment can come from different
places. The current realm supplies `[[Realm]]`. The first context with
a non-null ScriptOrModule, scanning from the top down, supplies
`[[ScriptOrModule]]`. The parse node for the body determines strictness.
The [generated code](../../examples/javascript/function_creation.hthr)
keeps these inputs separate.

```sh
scripts/ecma-import/translate.py --show GetActiveScriptOrModule
scripts/ecma-import/translate.py --show OrdinaryFunctionCreate
scripts/capped target/release/heather check examples/javascript/closure_laws.hthr
```

[`Closure::origin`](../../examples/javascript/closure_laws.hthr)
allows any number of intervening frames with no owner. `absent`
covers empty stacks as well as stacks with a null component everywhere.
`reaches` asks what changes when we put the same code in two
different surroundings.

| Change | Strict flag | This mode |
| --- | --- | --- |
| A different outer strictness reaches a nonlexical function | Changes | Switches between global and strict |
| The same change reaches a lexical function | Changes | Stays lexical |
| A class, local strict directive or other boundary determines strictness first | Unchanged | Unchanged |

The [input types](../../examples/javascript/closure_inputs.hthr)
retain the identities of the parse nodes, their arity and directive
projections, the original source text and the environment handles.
`[[Call]]` identifies the installed algorithm. No invocation takes
place during creation.

The [reader](../../scripts/ecma-import/closure_model.py) follows the
new object through slot writes and the final return. It checks which
node goes to `IsStrict` and which goes to `ExpectedArgumentCount`.
[`allocated` and `published`](../../examples/javascript/closure_publish.hthr)
relate the two observable heap changes to the generated implementations
of `OrdinaryObjectCreate` and `SetFunctionLength`. On a fresh extensible
object the only new public property at this point is `length`. It is
configurable, non-enumerable and non-writable. `stop` computes the
value at the first top-level default and retains the conversion to
a JavaScript Number.

### Which types describe the initial slots?

[ECMA-262 2026](https://tc39.es/ecma262/2026/#table-internal-slots-of-ecmascript-function-objects)
lists `[[HomeObject]]` as an Object. Step 17 of
[`OrdinaryFunctionCreate`](https://tc39.es/ecma262/2026/#sec-ordinaryfunctioncreate)
sets it to `undefined`. `Closure::home` proves that the initial value
falls outside that listed type. The [draft table](https://github.com/tc39/ecma262/blob/db75a09a00ea648ad4e66657162e7b43f21922f8/spec.html#L13378)
includes `undefined`. The edition comparison checks the table and
the assignment separately.

There are other reasons to keep the initial state explicit.
`[[ConstructorKind]]` has no value beyond the initial `undefined`
until construction behavior is added. `GetActiveScriptOrModule` may
return `null` on an abstract stack. Whether a particular call site
always has an owning script or module is a further obligation.

## What do the hidden argument accessors capture?

In a sloppy function with simple parameters you can sometimes reach the
same binding through a parameter name and an index.

```js
function example(a) {
    a = 3
    const seen = arguments[0]
    arguments[0] = 4
    return [seen, a]
}
example(1)  // [3, 4]
example()   // [undefined, 3]
```

The [getter and setter](../../examples/javascript/builtin_creation.hthr)
on a parameter map capture an environment **identity** and a name.
A copy of the initial value would miss both changes. The map is internal.
JavaScript sees ordinary data descriptors when inspecting the indices.
The example motivates two separate obligations. Which indices get a
mapping? What happens to a mapped binding on access?

[`Arg::accessors`](../../examples/javascript/argument_access.hthr) checks
the two private function objects made for any name and environment.
Their lengths are zero and one. Both have the empty name, no construct
method and the current realm's function prototype. The behaviour payloads
are a `Getter` and a `Setter` carrying the same name and environment ID.
`Arg::linked` says that for **every** initialized mutable parameter and
every new value, running the setter yields a normal completion and a store
in which the getter returns that value. `Arg::independent` preserves every
entry at a different pair of environment ID and name.

The proof invokes the imported `GetBindingValue` and `SetMutableBinding`
on the current declarative record. `None` exposes an unmet assertion.
`Arg::waiting` shows why this matters during initialization. For a binding
whose value is still absent, both methods would throw. A binding initialized
to the JavaScript value `undefined` already satisfies the positive theorem.
The result for an individual closure assumes its parameter exists at call
time. Creation chooses which indices can reach such a closure.

### Which arguments share a parameter?

```js
// Sloppy function, evaluated as a Script
function f(a, a) {
    a = 41
    const prior = [arguments[0], arguments[1]]
    arguments[0] = 42
    const middle = a
    arguments[1] = 43
    return [prior, middle, a]
}
f(7)     // [[7, undefined], 41, 41]
f(7, 8)  // [[7, 41], 41, 43]
```

The second `a` hides the first even when it receives no argument. Try
scanning only the supplied parameters and the first result will be wrong.
[The translation](../../examples/javascript/arguments_creation.hthr)
uses `BoundNames` on the full simple parameter list. A recursive call
processes the suffix before its head. The head's name enters the visited
list even if its position is past the end of the argument list.

For any split of the names as `front ++ [x, ..tail]`,
[`Arguments::eligible`](../../examples/javascript/arguments_alias.hthr)
proves exactly when the position `front.len()` gets a pair of accessors.
There must be an argument at that position and `x` must be absent from
`tail`. Extra arguments have no pair. Neither does any index of an
unmapped object. The [duplicate example](../../examples/javascript/arguments_twice.hthr)
proves both index choices for arbitrary names and values. `through` then
uses the actual getter and setter on the current parameter binding.

What if a different position gets the same property key? A number
conversion separates this question from the theorem on positions.
[`last_supplied`](../../examples/javascript/arguments_lookup.hthr)
runs the private definitions on a fresh extensible map. It proves the
same equivalence at the resulting **string key** when the tested position
is below 2⁵³ and there are at most 2⁵³ arguments. The proof uses
injectivity of the decimal spelling of these exactly represented numbers.

[`plain_shape` and `mapped_shape`](../../examples/javascript/arguments_objects.hthr)
compare public properties in creation order. The unmapped object gets
`length` first, an undefined parameter map slot and a non-configurable
`callee` accessor that uses `%ThrowTypeError%` in both directions. The
mapped object gets `length` after its indices, a separate null-prototype
map and the function itself as a writable `callee`. The map accessors are
configurable and non-enumerable. Each allocation cursor reserves two
object identities per link.

The [ordinary storage proof](../../examples/javascript/arguments_store.hthr)
allows a repeated key while the previous property remains configurable.
[`Arguments::constructed`](../../examples/javascript/arguments_finish.hthr)
executes the index and header writes through the arguments exotic
methods, installs the private pairs, then defines the iterator and callee.
The table is empty during the first loop. Neither final key can be an
installed decimal name. The action succeeds with the bindings untouched,
even before parameter initialization.

```sh
scripts/ecma-import/translate.py --show CreateMappedArgumentsObject
scripts/ecma-import/translate.py --uses MakeArgSetter
```

### When does an index stop following the parameter?

```js
function cut(x, edit) {
    x = 11
    Object.defineProperty(arguments, "0", edit)
    const during = x
    x = 12
    return [during, x, arguments[0]]
}
cut(7, {writable: false})             // [11, 12, 11]
cut(7, {value: 23, writable: false})  // [23, 12, 23]
```

The stored public cell can still contain `7`. The live binding already
contains `11`. Reading the public descriptor uses the live value. With
only `writable: false`, the [definition method](../../examples/javascript/arguments_methods.hthr)
copies the request and supplies `11` **in the copy**. It sends that
copy to `OrdinaryDefineOwnProperty`. After success it inspects the
original request, which has no value to pass to the setter. With
`value: 23`, the setter updates the parameter before the private link
is removed. No further assignment to `x` changes this property.

[`Arguments::read_at` and `lock_at`](../../examples/javascript/arguments_behavior.hthr)
start from the simple parameter syntax, the supplied values and a
fresh extensible private map. The public object must be extensible
with only configurable existing properties. The proofs use the same
2⁵³ bound as the decimal lookup lemma. Supply an environment with
the parameter initialized and mutable at the time of use.

- `read_at` selects between the original argument and the current
  binding according to later occurrences of that name. It covers any
  receiver. `first_of_two` needs no assumption on the binding.
- `lock_at` follows a supplied last occurrence through definition
  and proves that later reads keep returning the snapshot under
  **any** change to the binding store, with the property heap held fixed.
  [`override_value`](../../examples/javascript/arguments_detach.hthr)
  covers an explicit value and proves both the final property and the
  changed parameter binding.
- [`assigned`](../../examples/javascript/arguments_set.hthr) follows a
  direct assignment through `OrdinarySet`, which calls the receiver's
  own definition method. Both writes of the parameter agree. With a
  different receiver `different_receiver` delegates to `OrdinarySet`
  immediately. That receiver can itself run code.
- [`deleted` and `kept`](../../examples/javascript/arguments_delete.hthr)
  show why the public deletion must succeed first. An unsuccessful
  deletion leaves both cells intact. After success a new definition
  at the same key uses ordinary storage. [`replace_pair`](../../examples/javascript/arguments_convert.hthr)
  removes the link on conversion to a public accessor. The new getter
  first runs on a later read.

The [dispatch proof](../../examples/javascript/arguments_route.hthr)
identifies the private functions by their allocated IDs. The [interpreter](../../examples/javascript/arguments_invoke.hthr)
runs them on the binding store. `Arguments::run` distinguishes an
unmet assertion (`None`) from a JavaScript exception, including
`throw undefined`. Theorems about successful methods discharge these
assertions. Allocation takes a fresh range of IDs. Prototype actions,
public callbacks and foreign receiver methods are parameters. These
results do not yet execute the entire source function. Selecting the
arguments object, initializing the bindings and running the body belong
to function instantiation and evaluation.

```sh
scripts/ecma-import/translate.py --show 'ArgumentsExoticObject.[[DefineOwnProperty]]'
scripts/ecma-import/translate.py --uses HasOwnProperty
```

### Can two descriptor changes be combined?

Try this in a script without a strict directive. Changing the
configurability of an index still leaves it writable. Can a second edit
change the value and turn off writability in one call?

```js
function pin(x) {
    Reflect.defineProperty(arguments, "0", { configurable: false })
    Reflect.defineProperty(arguments, "0", { value: 23, writable: false })
    return [x, arguments[0]]
}
pin(11)
```

ECMA-262 predicts `[23, 23]`. Step 7.b.i of
[`[[DefineOwnProperty]]`](https://tc39.es/ecma262/2026/#sec-arguments-exotic-objects-defineownproperty-p-desc)
uses the original descriptor's value to set the parameter. Step 7.b.ii
then deletes the private entry. The first edit preserves the map, even
though it prevents future changes to configurability.

[`Arguments::pin_then_close`](../../examples/javascript/arguments_pinned.hthr)
proves this for any replacement value, including explicit `undefined`.
Start with a writable own data property and a live pair. The parameter
and the stored value can differ. Both the combined edit and a separate
value edit followed by `{ writable: false }` succeed, write the parameter
and leave a non-writable, non-configurable index with the same value,
the original enumerability and no private entry. This compares those
observations. The two traces have different numbers of public calls.

| Edits, starting from `pin(11)`'s initial state | Chrome 156, Node 24 and 26 | Firefox 153, SpiderMonkey 128, both QuickJS builds |
| --- | --- | --- |
| As above | `[11, 23]` | `[23, 23]` |
| Split the second edit into two | `[23, 23]` | `[23, 23]` |
| Put all three fields in the first edit | `[23, 23]` | `[23, 23]` |

The larger [experiment](../../scripts/ecma-import/arguments-cases.js)
crosses twenty calls and indices with 42 edit sequences and two receivers.
It first writes `11n` to `x`. It reads the index, records the Boolean from
each edit and inspects both the binding and its public descriptor. It
then writes `12n` to `x`, reads through the chosen receiver, attempts
to store `13n` through that receiver and observes the final binding and
both descriptors. A getter distinguishes the receivers and a setter
writes `19n`. Cases include missing and extra arguments, repeats and
strict, default and rest parameters.

- [Setup](../../examples/javascript/argument_slot.hthr) uses the
  generated creation rules and proves which printed key names the
  public value and private pair. The [frame proof](../../examples/javascript/arguments_frame.hthr)
  tracks which other objects and bindings survive construction.
- [Each step](../../examples/javascript/argument_trace.hthr) carries
  the actual heap forward. Even a miss at `Object.prototype` can
  [dispatch back to the receiver](../../examples/javascript/argument_absent.hthr).
  The [certificate](../../examples/javascript/argument_certificate.hthr)
  checks the proposed intermediate states and observations. A wrong
  prediction or a spurious difference has to pass the kernel too.
- The header and call inputs are supplied. The [fragment](../../examples/javascript/argument_trials.hthr)
  assumes the binding after the first assignment, an empty indexed
  prototype and fresh object identities. It selects the ordinary or
  mapped constructor by strictness and parameter simplicity for these
  functions. It does not evaluate arbitrary bodies or initializers.

Firefox, SpiderMonkey and both QuickJS builds agreed on all 1,680
reports. All three V8 runs agreed on 1,600 and differed on the same 80.
Only the binding immediately after the edits differed. Eight linked
positions, both receivers and five edit sequences account for the 80.
These include a prior assignment to `17n`, a refused edit, and writing
`undefined`. The separate Test262 group passed all 460 runs from
263 files in each of the five shells. Those passes alone miss the
difference above.

```sh
scripts/ecma-import/compare-arguments.py --engine node --replay
scripts/ecma-import/shell_tests.py target/ecma/test262 --engine node --group arguments
```

The comparison exits unsuccessfully on a mismatch, including a known
one. Its proof file in `target/ecma/arguments_checked.hthr` contains the
matching equations and inequalities for distinct disagreements.

### What does the built-in factory promise?

```sh
scripts/ecma-import/translate.py --show CreateBuiltinFunction
scripts/ecma-import/translate.py --uses GetBindingValue
```

The [source reader](../../scripts/ecma-import/builtin_model.py) follows
the realm, prototype and async defaults and the new object through both
branches of `SetFunctionName`. The [slot requirements](../../scripts/ecma-import/builtin_schema.py)
include the ordinary object rules and the initially empty private list.
The behaviour parameter is polymorphic. Its description says whether it
is a constructor. Additional slot names remain in order for the client to
initialize. The model constructs a fresh object description. Allocation of
its public identity and the execution of arbitrary built-in code are separate.

[`Builtin::chosen`](../../examples/javascript/builtin_laws.hthr) shows
that a supplied realm determines the default prototype even when a
different realm is current. An explicit null prototype survives. The
public `name` always includes a supplied prefix. The internal initial name
can keep the original spelling, according to the release's per-call
choice. `Builtin::capacity` gives the exact limit. The model runs out of
room precisely when the final spelling needs at least 2⁵³ UTF-16 code
units, including brackets around a described symbol and any prefix and
space. This exposes the domain limit without inventing a JavaScript error.

[`Builtin::published`](../../examples/javascript/builtin_publish.hthr)
runs the two real property definitions on an extensible object with both
keys free. The resulting store, including creation order and the initial
name cell, agrees with the construction result. The two argument
accessors always fit. The [independent reader](../../scripts/ecma-import/builtin_tree.py)
also checks the order and arities of these calls, the exact captures and
the three fields of `NormalCompletion`. The normal branch of `Result`
represents a normal record with an empty target in this fragment.

## Which functions can you call with new?

```js
function* g(a, { b }, c = 0, ...rest) {}
g.length                            // 2
Object.hasOwn(g, "prototype")       // true
Object.hasOwn(g.prototype, "constructor")  // false
new g()                             // throws TypeError
```

A generator needs a prototype for its **results**. Whether the function
itself supports `new` depends on its internal `[[Construct]]` method.
[`Instantiate::generators`](../../examples/javascript/instantiation_laws.hthr)
proves the exact distinction for function declarations. A fresh function
has its own `prototype` yet lacks `[[Construct]]` exactly when the
declaration is a generator or an async generator.

| Declaration | Function inherits from | Own `prototype` inherits from | Own backlink on that object | Supports `new` |
|---|---|---|---|---|
| `function` | `%Function.prototype%` | `%Object.prototype%` | Yes | Yes |
| `function*` | `%GeneratorFunction.prototype%` | `%GeneratorPrototype%` | No | No |
| `async function` | `%AsyncFunction.prototype%` | No own property | — | No |
| `async function*` | `%AsyncGeneratorFunction.prototype%` | `%AsyncGeneratorPrototype%` | No | No |

The [grammar](../../scripts/ecma-import/instantiation_grammar.py) reuses
the eight named and anonymous alternatives from `BoundNames`. The
[reader](../../scripts/ecma-import/instantiation_model.py) follows the
matched source, parameter node, distinct body node and both environment
handles through `OrdinaryFunctionCreate`. The [generated cases](../../examples/javascript/instantiation_rules.hthr)
then apply `SetFunctionName` and the appropriate last steps in order.
An anonymous declaration can only be a default export. Its function
gets `"default"` as its public name and inherits module strictness.
[`anonymous`](../../examples/javascript/instantiation_laws.hthr) proves
both facts and distinguishes the internal `"*default*"` binding.

```sh
scripts/ecma-import/translate.py --show InstantiateFunctionObject
scripts/ecma-import/translate.py --show 'GeneratorDeclaration[1,0].InstantiateGeneratorFunctionObject'
scripts/capped target/release/heather check examples/javascript/instantiation_public.hthr
```

[`exact`](../../examples/javascript/instantiation_laws.hthr) describes the
complete instance for arbitrary declarations and runtime inputs. Arity
comes from the formal parameter tree, including the rule to stop at the
first top-level default. The [store proof](../../examples/javascript/instantiation_store.hthr)
uses the translated setters and ordinary property definitions. A fresh
function needs space for its own keys. The ordinary case also needs room
for the backlink on the new object. The public `prototype` is writable,
non-enumerable and non-configurable. Both `length` and `name` are
non-writable, non-enumerable and configurable.

[`observed`](../../examples/javascript/instantiation_public.hthr) reads
these descriptors from the resulting store. It holds for every store
meeting the freshness conditions. `from_empty` discharges them directly.
The [input](../../examples/javascript/instantiation_inputs.hthr) supplies
the realm intrinsics, matched source, parse identities and directive
projection for this occurrence. The function receives the current
allocation number and any new prototype receives the next one. The
result describes creation. Calling a function, running its body and
advancing a generator require separate semantics.

## Which function is visible before the first statement?

The two declarations below are in different case clauses. In a non-strict
script with the web compatibility rules enabled, the first case can
observe the function declared in the last case.

```js
switch (0) {
  case 0:
    console.log(f.length)  // 2
    break
    function f() {}
  default:
    break
  case 1:
    function f(a, b) {}
}
```

The switch has **one** lexical environment. Before control reaches
a clause, [`BlockDeclarationInstantiation`](https://tc39.es/ecma262/2026/#sec-blockdeclarationinstantiation)
visits all the declarations in source order. For a non-function the
name is present, yet a read or write still throws `ReferenceError`.
For a function the binding already contains an object. In the example
the second declaration replaces the value held in the cell for `f`.
In strict code, or without the compatibility rules, the duplicate is
an early error.

```sh
scripts/ecma-import/translate.py --show BlockDeclarationInstantiation
scripts/ecma-import/translate.py --uses InstantiateFunctionObject
scripts/capped target/release/heather check examples/javascript/block_examples.hthr
scripts/capped target/release/heather check examples/javascript/block_twins.hthr
```

The [reader](../../scripts/ecma-import/block_model.py) checks the
loop sources, arguments, completion markers and both conditional host
branches. It reads the flags separately. The [generated code](../../examples/javascript/block_instantiation.hthr)
reserves each name, then handles functions, generators, async functions
and async generators. It passes the same lexical handle and the running
context's private environment to every creation call. A captured handle
continues to designate the same environment as other cells change.

The static checks justify the `!` calls. [`BlockInit::total`](../../examples/javascript/block_total.hthr)
takes a statement list or case block, a successful declaration check
and evidence that its lexical names are vacant. It rules out every
failure of the two loops. The [induction](../../examples/javascript/block_admissible.hthr)
tracks which names can be encountered again. Every repeated name comes
from ordinary functions, and each later encounter finds a writable,
initialized cell. The optional result records an unmet premise outside
this domain. It assigns no JavaScript behavior to an invalid program.

Three results explain what the caller gets.

- [`opened`](../../examples/javascript/block_results.hthr) gives the exact
  names present in a fresh record and preserves its outer link. `endpoints`
  also protects unrelated entries when the record was partly populated.
- [`reads`](../../examples/javascript/block_results.hthr) finds the last
  declaration that binds a name. Only the object creation calls before
  that declaration can affect the number it receives. Other kinds of
  declaration still have no value.
- [`winner`](../../examples/javascript/block_captures.hthr) specializes
  this result to a [recording allocator](../../examples/javascript/block_inputs.hthr).
  The number is the initial supply plus the count of **all** earlier
  hoistable declarations. Looking up that object recovers the exact
  declaration and both environment handles. Later allocations preserve
  earlier captures, even when their names are reused.

The [examples](../../examples/javascript/block_examples.hthr) cover
two arbitrary parameter lists in a block or on opposite sides of
`default`, and early reads and writes of `let`, `const` and class names.
The general proof takes function creation as an action on a separate
object state. [`Functions::create`](../../examples/javascript/block_functions.hthr)
instantiates that action with the five declaration operations above,
including their actual property definitions.

### Deriving the observed length

[`switch_length`](../../examples/javascript/block_twins.hthr) proves
that the expression `f.length` in the example produces the Number 2
after block instantiation. It works for every starting object number,
every non-strict outer code and every choice of the lookup hooks.
`entry` generalizes the example to two arbitrary parameter lists. Only
the second list affects the observed arity, and only up to the first
top-level default. Rest parameters never add to it.

The [allocator](../../examples/javascript/block_functions.hthr) uses
separate counters for function occurrences and object identities. For
example, with a first object number of 10, the switch creates the
following objects before looking up `f`.

| Occurrence | Function | Prototype | Public length | Binding after definition |
|---|---:|---:|---:|---|
| `function f() {}` | 10 | 11 | 0 | `f` points to 10 |
| `function f(a, b) {}` | 12 | 13 | 2 | `f` points to 12 |

- [`traverse`](../../examples/javascript/block_frame.hthr) counts
  every function once for source selection. It counts the second
  allocation only for declarations with a public prototype.
- [`included`](../../examples/javascript/block_present.hthr) proves
  that the earlier function, its captured environments, its properties
  and their creation order survive the rest of the block.
  `executed` verifies each public update using the setter semantics.
- [`selected`](../../examples/javascript/block_winner.hthr) connects
  the last declaration of any name to its object, even with other
  declarations before and after it. The proof assumes a successful
  scope check and a free supply of object numbers. The empty store
  provides that supply.
- The [expression](../../examples/javascript/block_lookup.hthr)
  resolves the identifier, evaluates the named member and calls
  `GetValue`. Its [laws](../../examples/javascript/block_access.hthr)
  give the reads of `length`, `name` and any own `prototype`, and the
  list returned by `[[OwnPropertyKeys]]`. These reads cannot trigger a
  getter or consult an outer binding.

The input supplies the occurrence metadata in declaration order.
[`twins`](../../examples/javascript/block_twins.hthr) starts from the
block or case tree. `switch_length` evaluates the expression in that
entry state. It leaves execution of the switch selector, `console.log`
and the subsequent Annex B copy into an outer environment to other
semantics.

## Following the constructor back to its function

Consider the two comparisons at block entry here.

```js
{
  f.prototype.constructor === f  // true
  f.prototype.constructor === g  // false
  function f() {}
  async function skipped() {}
  function* g() {}
}
```

[`separate`](../../examples/javascript/block_distinct.hthr) proves both
results for an ordinary `f` and any later function `g`, in a block trace
where both declarations provide the final binding of their names.
Arbitrary declarations may intervene. `disjoint` proves that even
the last object allocated for `f` precedes `g`. The
[expression](../../examples/javascript/block_comparison.hthr) resolves
both identifiers independently and uses the translated `===`. The
[proof](../../examples/javascript/block_identity.hthr) follows both
property references. The lookups preserve the state for any hooks.

The [prototype](../../examples/javascript/block_prototype.hthr)
has a separate property store at the next address. `Row` specifies
**every** own descriptor there and the key order. It also says the
object remains extensible. [`Companion`](../../examples/javascript/block_companion.hthr)
preserves the allocation record and the row across later declarations,
including another `f`. In the switch example both prototypes retain
their own links. Looking up `f` selects the second pair.

| Declaration | `IsConstructor` | Own `prototype` | Own keys of that prototype on entry |
| --- | --- | --- | --- |
| `function` | true | yes | `["constructor"]` |
| `function*` | false | yes | `[]` |
| `async function` | false | no | No such object allocated |
| `async function*` | false | yes | `[]` |

[`constructible` and `prototype_own_keys`](../../examples/javascript/block_reflection.hthr)
use the live heap. The ordinary back reference is writable, non-enumerable
and configurable. The generator rows say nothing about the value of an
**inherited** `constructor`. Each allocation records its intrinsic
parent. These proofs only run property reads that hit own data. Linking
the intrinsic prototype chains for inherited reads is still open.

### Can an own property distinguish the generators?

```js
function* iter() {}
Object.hasOwn(iter, "prototype")                 // true
Object.hasOwn(iter.prototype, "constructor")     // false
"constructor" in iter.prototype                  // true
```

[`owns_prototype`](../../examples/javascript/own_block.hthr) resolves the
identifier in the block and runs `Object.hasOwn`. It recovers the third
column above. For every selected declaration with an own prototype,
[`constructor_signal`](../../examples/javascript/own_block.hthr) reads
that prototype through the member expression and runs the second test.
It gives exactly `IsConstructor` on the function. Neither computation
changes the state. Both properties, whenever present, are non-enumerable,
so `propertyIsEnumerable` alone cannot make this distinction.

The result is for these declarations at block entry. A later deletion
could break it. The last line illustrates why the own check matters.
Following an inherited property in that line still needs a model of
the intrinsics.

### Does reading a function change its key order?

```js
const pair = Function('"use strict" ; switch ( 0 ) { case 0 : return [ f , g ] ; default : case 1 : function f ( a , b ) { } function g ( ) { } }')
const [f] = pair()
void f.name
void f.length
Reflect.ownKeys(f)  // model predicts ["length", "name", "prototype"]
```

Try again with a **fresh** pair. Read `length` first, or collect the keys
before reading either property. [`invariant`](../../examples/javascript/block_commute.hthr)
proves that the three orders return the same triple and preserve the
entire state. [`collect`](../../examples/javascript/block_read_order.hthr)
threads each operation's state into the next. This result depends on
hitting own data properties.

```sh
scripts/ecma-import/compare-blocks.py --engine node --replay
scripts/ecma-import/compare-blocks.py --engine js128 --details
scripts/ecma-import/shell_tests.py target/ecma/test262 --engine node --group block
```

The [programs](../../scripts/ecma-import/block_cases.py) vary the four
declaration kinds, parameter lists, identifier escapes, strictness,
blocks and switches. In 64 of 192 programs two declarations have the
same decoded name. Only the two sloppy ordinary pairs pass the web
compatibility check. In each accepted program the return precedes the
declarations. The [fixture](../../scripts/ecma-import/block-cases.js)
uses `Reflect.construct(Object, [], f)` to test constructibility without
calling `f`. It also reads descriptor flags, compares `f` and `g`, and
checks both constructor identities when the prototype has an own link.

The [printer](../../examples/javascript/block_program.hthr) builds the
syntax projection and source from the same grammar witnesses. For each
case the comparison proves an equation for the exact text given to
`Function`. The [entry theorem](../../examples/javascript/block_reports.hthr)
covers the declaration check and the observations in its entry state.
The fixed return fragment, evaluation of the switch and array literal,
and the engine harness remain outside that theorem. A static rejection
and a failed instantiation are distinct outcomes.

The [Forbidden Extensions clause](https://github.com/tc39/ecma262/blob/0248456c758431e4bb8e5d26333ff1865123c9cd/spec.html#L29685-L29696)
permits optional own `arguments` and `caller` keys on sloppy ordinary
functions. The fixture collects all keys. The comparison reports those
extensions separately **only** for eligible declarations. `permission`
proves that eligibility agrees with the strict bit and construct method
on the created function for these empty bodies. Node 24 exposed both
keys on all 18 eligible successful inputs in each order.

Here are the agreement counts out of 192 programs per column in a
single run, including the 62 syntax errors.

| Engine | Read name first | Read length first | Enumerate first |
| --- | ---: | ---: | ---: |
| Node 24.22.3 and 26.15.1 | 192 | 192 | 192 |
| Chromium 156.0.8078.79 | 192 | 192 | 192 |
| QuickJS 2026-06-04 | 192 | 192 | 192 |
| QuickJS 2025-04-26 | 160 | 160 | 160 |
| SpiderMonkey 128.14.0 | 94 | 105 | 94 |
| Firefox 153.5.1 | 62 | 192 | 94 |

The older QuickJS counts the rest pattern in `(...[b])` and
`(a, ...[b])`. Firefox returned `name` first when read first. Both
Mozilla builds put `prototype` first in all 98 cases with that key
when enumerating first. In the shell, warm-up can affect these
counts. Browsers use a fresh frame per case. The proof compares the returned
data to the model. It makes no claim about the engine's internals.

The command checks one prediction for every program, universally in
the read order, host hooks and realm. It proves each distinct unequal
observation as well. [`by_count` and `by_order`](../../examples/javascript/block_difference.hthr)
can distinguish two results through one projection. The two runs
produced the same 347 unequal pairs, 32 by arity and 315 by key order.
`--details` lists each case. The default groups like differences. The
comparison exits nonzero on disagreement and writes
`target/ecma/block_entries.hthr`. With `--replay` both Rust kernels
check its wire file.

The separate Test262 group gave 72 successful runs over 37 files in
each of the five script shells. Its `Function/property-order.js` checks
the built-in constructor. The order experiment above uses declarations.
The pinned `scope-lex-let.js` has an unfilled template comment where a
declaration should be, so it is excluded.

## Where does the write go if the variable disappears?

The [example in SetMutableBinding](https://github.com/tc39/ecma262/blob/0248456c758431e4bb8e5d26333ff1865123c9cd/spec.html#L10423-L10442)
deletes a variable during assignment. Add an outer binding with the same
name. Now we can tell which binding received the value. Run this as a
non-strict Script so direct eval can introduce a deletable variable.
Strict code cannot say `delete x`, so `write` calls a sloppy helper.

```js
function test(strict) {
  let x = 0;
  function inner() {
    eval("var x = 1");
    function drop() { delete x; }
    function write() { "use strict"; return x = (drop(), 2); }
    let result;
    try {
      result = strict ? write() : x = (delete x, 2);
    } catch (e) {
      result = e.name;
    }
    return [result, x, delete x];
  }
  return [...inner(), x];
}
```

The four observations are the expression result, a fresh read, the
outcome of another deletion, and the outer value. The table shows the
reduced program on five shells. Each cell in the last two columns is
one call with a fresh outer binding.

| Implementation | `test(false)` | `test(true)` |
|---|---|---|
| Predicted by the binding rules | `[2, 2, true, 0]` | `["ReferenceError", 0, false, 0]` |
| Node 24, Node 26, QuickJS 2026-06-04 | `[2, 2, false, 2]` | `[2, 2, false, 2]` |
| SpiderMonkey 128 | `[2, 2, true, 0]` | `[2, 2, true, 0]` |
| QuickJS 2025-04-26 | `[2, 2, true, 0]` | `["ReferenceError", 0, false, 0]` |

The initial lookup fixes a record before evaluating the right operand.
`LocalRecord::recreation` proves that the sloppy write makes a new,
deletable binding there. Every part of the state untouched by saves to
that record retains exactly the effects of the right operand. The strict
write throws at the missing binding. `LocalRecord::logical` extends the
argument to initialized local bindings under `&&=`, `||=` and `??=`. When
they take the right operand the whole run equals simple assignment.

[`LocalProbe::two_writes`](../../examples/javascript/local_observations.hthr)
adds a second assignment inside the right operand. A fresh lookup after
deletion reaches the outer name and changes it. The pending assignment
leaves that change intact in both modes, for every initial inner value.
The model starts with the two records. It does not parse the example or
implement the creation of the eval scope.

```sh
scripts/ecma-import/compare-locals.py --engine node --replay
scripts/ecma-import/shell_tests.py target/ecma/test262 --engine node --group locals
```

The [fixture](../../scripts/ecma-import/local-cases.js) uses distinct
symbols for writes. It counts right operand calls and checks the two
reads even after an exception. The [predictor](../../scripts/ecma-import/local_probes.py)
supplies intermediate maps. Heather checks the run, both reads and
cleanup with arbitrary unrelated hooks. A false intermediate deletion
breaks the proof even with the correct final answer. The first command
exits nonzero on differences. Repeat `--engine` or add `--chromium` and
`--firefox` with executable paths to compare several engines together.

| Engine build | Agreed out of 443 | Differences |
|---|---:|---|
| Node 24 and 26, Chromium 156, each | 403 | 40 outer writes after deletion |
| SpiderMonkey 128 and Firefox 153, each | 423 | 20 strict writes recreate the inner binding |
| QuickJS 2025-04-26 | 361 | 64 writes to `const`, 16 before initialization, 2 to the function name |
| QuickJS 2026-06-04 | 399 | 40 outer writes, 2 before initialization, 2 to the function name |

In the older QuickJS build, the `const` cases report `TypeError` without
calling the right operand. That can hide even a `RangeError` thrown by
the operand. In the newer build two simple writes before initialization
still give `TypeError` where the rule throws `ReferenceError`. Both
builds let a strict nested function assign to the enclosing function
expression's name without throwing.

The combined run proves 443 predictions and 144 distinct inequalities.
The two Rust kernels accepted all 5,234 entries without axioms. Each of
the five shells passed the separate 52 Test262 runs in 40 files. The
global collision test requires a runtime `SyntaxError` from direct eval.
A marker proves that the surrounding Script started before that error.

## Can the bound names tell us which declarations are constant?

Consider these two declarations in separate modules.

```js
export let   { value: x } = object;
export const { value: x } = object;
```

Both bind the list `["x"]`. The first creates a mutable binding and the
second an immutable one. `IsConstantDeclaration` looks at the keyword.
The distinction says nothing about mutation of an object stored in `x`.

```sh
scripts/ecma-import/translate.py --show 'Declaration[2,0].IsConstantDeclaration'
scripts/ecma-import/translate.py --show 'ExportDeclaration[0,1].IsConstantDeclaration'
scripts/ecma-import/translate.py --uses IsConstantDeclaration
scripts/capped target/release/heather check examples/javascript/constant_independent.hthr
```

[Six blocks](../../examples/javascript/constant_rules.hthr) give 16
[explicit answers](../../examples/javascript/README.md#constant-declarations).
Ten alternatives delegate to the only child. The
[dispatcher](../../examples/javascript/constant_declarations.hthr)
takes the same trees as `BoundNames`. Each lexical declaration now
retains its keyword. A change to that keyword leaves its name list alone.

[`Constant::exact`](../../examples/javascript/constant_laws.hthr) proves that
a declaration is constant exactly when it is a lexical declaration
headed by `const`. `export_exact` gives the corresponding result for
an export and recovers the entire ordered binding list. In particular,
`export default` with an expression has an explicit `false` answer.
`absent` identifies the two forms with no answer in the selected rules.
One exports a variable statement. The other re-exports from a module
with a `WithClause`. The explicit re-export rule matches only the
alternative without that clause. Returning `None` here says nothing
about whether the syntax is legal.

[`Constant::independent`](../../examples/javascript/constant_independent.hthr)
constructs an export with **any** prescribed list of names and any of
the three answers. The construction uses a nested array pattern, even
for the empty list. For every proposed Boolean classifier that can
inspect only the names, `impossible` gives a counterexample on every
input list, with a defined result. These theorems quantify over
binding trees. They permit arbitrary strings and duplicate entries
before identifier restrictions and early errors.

## When can `let` become `const`?

```js
let a, {k: b} = obj;
const a, {k: b} = obj;
```

Read the lines separately. Only the first passes all three
[lexical declaration early errors](../../examples/javascript/README.md#lexical-declaration-early-errors).
The second is missing an initializer for `a`. The assignment to the
object pattern cannot supply it. There is no corresponding pattern
case to check for a missing initializer. The grammar already requires one.

```sh
scripts/ecma-import/translate.py --show LexicalEarlyErrors
scripts/ecma-import/translate.py --uses IsConstantDeclaration
scripts/capped target/release/heather check examples/javascript/lexical_examples.hthr
```

The [reader](../../scripts/ecma-import/lexical_schema.py) consumes the
two entire lists of conditions. It keeps the name literal, the polarity
of each predicate, the conjunction and the reference to the *containing*
declaration. [`Lexical::check`](../../examples/javascript/lexical_rules.hthr)
calculates three separate flags. It obtains the names of the whole list
from `BoundNames` and applies `IsConstantDeclaration` to the enclosing
declaration, including for the first name in a long list.

[`Lexical::change`](../../examples/javascript/lexical_laws.hthr) proves that
the two keywords give different answers exactly when the `let` form
passes and a binding lacks an initializer. The shared conditions exclude
`"let"` and repeated names. This makes an interesting boundary case
possible. In `const {} = obj;` there are no bound names. The
[empty-list theorem](../../examples/javascript/lexical_empty.hthr)
shows that **every** such list must already have all its initializers.
For any nonempty list of names there are trees with and without all
initializers. `can_change` characterizes the name lists for which an
example with different answers exists.

[`combined`](../../examples/javascript/lexical_lists.hthr) proves that
concatenating two binding lists under the same keyword passes exactly
when both lists pass separately and their bound names are disjoint.
This is a local syntax result. A surrounding block can also reject
two separate declarations. These tests alone say nothing about
assignments after initialization or the effects of executing a rewrite.

### Can all three errors happen together?

```js
const let, {k: l\u0065t} = {};
```

In a non-strict script both leaves pass the identifier checks in
isolation. They spell the same prohibited name and the first lacks
an initializer. The [source theorem](../../examples/javascript/lexical_source.hthr)
gives a criterion for each flag for arbitrary accepted spellings in
that template. The property key `k` does not contribute a name.
[Eight witnesses](../../examples/javascript/lexical_examples.hthr)
realize every combination of the flags with different spellings.
A parser is free to report just one syntax error.

### Can a different binding pattern hide the same error?

```js
"use strict";
const { key: [ , ... argu\u{6d}ents ] } = 0;
```

The restriction on `arguments` is a test of the decoded binding, even
under a property key and an array rest element. The initializer is
irrelevant to this syntax error. The two declarations below also
agree on all the checks here, despite their different shapes.

```js
let a, b;
let { k: \u0062, a } = 0;
```

Consider each line separately. The second passes the same checks
after changing `let` to `const`. The first fails that change.
Neither the meaning of the initializer nor the evaluation order
can be inferred from this comparison.

[Each binding list](../../examples/javascript/lexical_probe.hthr)
comes with the raw identifier leaves in order. A proof relates each
spelling to its decoded UTF-16 and each keyword test to those units.
Another proof equates the sequence of values to `BoundNames` on the
whole tree. Even a repeated name has to occur the right number of
times. The [following laws](../../examples/javascript/lexical_spelling.hthr)
hold for arbitrary certified lists and binding contexts.

* `compiled_iff` recovers the exact ordered sequence by reading all
  the raw names in context. Success requires that reading and all
  three declaration checks, and those conditions suffice.
* `rearrange` allows any permutation of the bound names, including
  a different grouping into patterns and a different spelling of
  each name. For `const` the two lists also have to agree on whether
  every binding has an initializer.
* `strengthen` characterizes which of these `let` declarations pass
  as `const` while keeping the source names and the context fixed.

```sh
scripts/capped target/release/heather check examples/javascript/lexical_spelling.hthr
scripts/ecma-import/compare-lexical.py --engine node --replay --diff
scripts/ecma-import/compare-lexical.py --engine node --modules --replay
python3 scripts/ecma-import/shell_tests.py "$TEST262" --engine node --group lexical
```

For duplicates the generator supplies the two positions to
[`collision`](../../examples/javascript/lexical_probe.hthr). Heather
checks the same decoded name occurs at those positions and derives
failure from `Lexical::exact`. This avoids running a full equality
decision on two identical surrogate pairs for every pattern.

The [generator](../../scripts/ecma-import/lexical_cases.py) renders
279 binding lists using the checked productions and both keywords.
The [comparison](../../scripts/ecma-import/lexical_probes.py) uses
the same compilation and module drivers as the
[identifier checks](#which-identifier-checks-differ-between-engines).
The enclosing source, projection from text to the chosen binding
tree and engine observations remain outside Heather. Initializers
are literals. No pattern runs and no surrounding declaration can
conflict with the tested names in these blocks.

| Engine | Function bodies agreeing | Modules agreeing | Test262 passes |
|---|---:|---:|---:|
| QuickJS 2025-04-26 | 1,928 | 784 | 558 |
| SpiderMonkey 128.14.0 | 1,900 | 770 | 558 |
| Node 24.22.3 | 1,908 | 750 | 558 |
| Node 26.15.1 and QuickJS 2026-06-04, each | 1,956 | 798 | 558 |
| Chromium 156 and Firefox 153, each | 1,956 | 798 | — |
| **Total per engine** | **1,956** | **798** | **558** |

Node 24 accepted escaped `eval` and `arguments` inside nested
strict functions, 24 cases per word in each comparison. This
includes direct bindings, property values and array rest elements.
Every other difference involved U+088F or U+1C89. QuickJS 2025
rejected the former and SpiderMonkey 128 rejected both. Both Rust
kernels accepted all predictions and the 104 and 76 distinct
differences. A proved difference makes the command exit nonzero.

The six pinned `let` and `const` directories at Test262 `3bdf15a6`
supply 281 files. Four test a global access before initialization.
They run as Scripts in fresh processes. Each must reach a marker
and then exit unsuccessfully with an uncaught `ReferenceError`.
These runs test engines separately from the static model.

## When do two spellings bind the same name?

```js
function f(a, ...\u0061) {} // the proposed rule rejects the duplicate
function g(é, ...e\u0301) {} // the two decoded names remain distinct
```

The first name in `g` contains one code point, U+00E9. The second
contains U+0065 followed by U+0301. JavaScript compares the sequences
after escape replacement without Unicode normalization.

```sh
scripts/ecma-import/translate.py --show IdentifierCodePoints
scripts/ecma-import/translate.py --show 'IdentifierStart[1,0].IdentifierCodePoint'
scripts/ecma-import/translate.py --uses StringValue
```

The [grammar](../../scripts/ecma-import/identifier_grammar.py)
keeps lexical `::` separate from syntactic `:`. The
[reader](../../scripts/ecma-import/identifier_model.py) translates
12 blocks into 17 explicit cases. Six more delegate to a sole child.
The second command shows one of the implicit calls. The backslash
is a terminal. Only the escape contributes a code point.

There are two different ways to refer to `IdentifierName` in these
rules. [`IdentifierCodePoints`](https://tc39.es/ecma262/2026/#sec-identifiercodepoints)
calls itself on the shorter prefix, then appends the last part.
[`StringValue`](https://tc39.es/ecma262/2026/#sec-static-semantics-stringvalue)
calls `IdentifierCodePoints` on the whole name and passes the result
to `CodePointsToString`. Confusing those receivers can drop a character
or introduce a nonterminating call.

[`Identifiers::decoded`](../../examples/javascript/identifier_laws.hthr)
proves that a linear traversal with a trailing list returns the same
points. `literal_iff` says that two decoded strings agree exactly when
replacing the escapes by literal characters gives identical trees.
It assumes every contributed point is a Unicode scalar. `ambiguous`
shows what would go wrong without that hypothesis. For every lead
and trail surrogate, treating the halves as two separate characters
would produce the same UTF-16 as the single supplementary character.
The [examples](../../examples/javascript/identifier_examples.hthr)
check U+10400, the two spellings of `a` and the accent example.

[`Identifiers::one`](../../examples/javascript/identifier_binding.hthr)
proves that `BoundNames` on a binding identifier is the singleton
containing the decoded string, including the keyword cases.
`collision` characterizes `function f(x, ...y) {}` for arbitrary
spelling trees. Given scalar characters and results short enough
to be Strings, the proposed checks change the answer in non-strict
code exactly when the two code point sequences agree.

## Which hex escapes are equivalent?

Try `function f(\u{061}, ...\u0061) {}`. The first parameter uses a
sequence of hexadecimal digits. The second has four fixed places.
Both spell `a`. The [proof](../../examples/javascript/escape_examples.hthr)
goes from those digits to the difference between the two early error
rules. The parameter comparison preserves letter case and leading
zeroes and gives Heather the actual digits.

```sh
scripts/ecma-import/translate.py --show DigitValues
scripts/ecma-import/translate.py --uses 'MV[Hex4Digits]'
scripts/capped target/release/heather check examples/javascript/escape_examples.hthr
```

The specification gives [numeric literals](https://tc39.es/ecma262/2026/#sec-static-semantics-mv)
a positional rule and [string escapes](https://tc39.es/ecma262/2026/#sec-string-literals-static-semantics-mv)
a weighted sum. Changing the second coefficient from 256 to 255
would still produce well-typed code. [`as_quad`](../../examples/javascript/hex_escapes.hthr)
would fail. It proves the two formulas agree on every quadruple.
`interchangeable` lifts that to the actual `IdentifierCodePoint`
operation, including the upper bound on a code unit.

[`same_iff`](../../examples/javascript/digit_laws.hthr) works in
binary, octal, decimal and hexadecimal. Two legal spellings in
the same base denote the same value exactly when the digit values
remaining after removing leading zeroes agree. [`collision`](../../examples/javascript/escape_names.hthr)
transfers that criterion to a pair of braced escapes contributing
scalar values. The [range proof](../../examples/javascript/escape_limit.hthr)
shows that after ignoring leading zeroes, at most five hex digits fit,
or six beginning with `10`. Thus `\u{010FFFF}` fits and `\u{110000}`
does not. `\u{6_1}` fails independently because the production for
`CodePoint` disables separators.

## Which characters can occur in a name?

```sh
scripts/ecma-import/translate.py --show IdentifierCharacters
scripts/ecma-import/unicode_id.py --point U+200C --point U+10940
scripts/capped target/release/heather check examples/javascript/identifier_class_examples.hthr
```

Take `\u0030`. It matches the escape production for the start of
a name. Its value is the digit zero, so the [early error](https://tc39.es/ecma262/2026/#sec-identifier-names-static-semantics-early-errors)
rejects it there. It is allowed after the first character. For a
literal digit the grammar makes that decision directly. The
[generated tests](../../examples/javascript/identifier_checks.hthr)
distinguish the two paths.

[`Identifiers::checked`](../../examples/javascript/identifier_validity.hthr)
proves that the combined result depends only on the decoded list
of characters. The first must be in `ID_Start` or be `$` or `_`.
The rest must be in `ID_Continue` or be `$`. Unicode already puts
`_`, U+200C and U+200D in `ID_Continue`. Every accepted character is
a scalar. This supplies the missing premise for `literal_iff` and rules
out the pair of surrogate escapes in the Deseret example.

Since every possible first character can also occur later,
[`together`](../../examples/javascript/identifier_join.hthr) proves that
joining two accepted names produces another `IdentifierName`. The
UTF-16 strings concatenate in the same order. `prefix_iff` shows that
a renamer adding the same prefix to every name preserves exactly
which names collide. This says nothing about collisions with names
outside the renamed set, nor whether the result is a reserved word.

### Checking the Unicode data

The model fixes [Unicode 17.0.0](https://github.com/unicode-org/unicodetools/blob/243a758f24ad7d9a900235c580d3ac97de8668e8/unicodetools/data/ucd/17.0.0/DerivedCoreProperties.txt)
for reproducibility. ECMAScript refers to the latest version.
To compare with the original file, pass its path to
`scripts/ecma-import/unicode_id.py --unicode`. The reader checks
its digest before extracting the [2,194 numbered rows](../../examples/javascript/identifier-unicode.txt).
Add `--write` to regenerate the excerpt and [interval tree](../../examples/javascript/identifier_unicode.hthr).
Without `--unicode` it checks the pinned excerpt offline.

Python merges adjacent ranges with the same two properties and
reads the generated Heather tree back. A separate expansion checks
both properties at all 1,114,112 code points. The 1,084 intervals
cover 145,916 starts and 149,240 continuations before adding the
ECMAScript exceptions. Heather [checks the ordering](../../examples/javascript/identifier_ranges.hthr)
and proves binary search agrees with the union of intervals.
Splitting the table around the surrogate range excludes it by
construction. The interpretation of the data file remains in Python.

The `--point` output includes a path of left and right choices.
[`uniform`](../../examples/javascript/identifier_intervals.hthr)
proves the result on the whole interval at that path, including gaps.
For example, a single [proof](../../examples/javascript/identifier_class_examples.hthr)
covers all 26 Sidetic letters added in Unicode 17. An incorrect path,
range or property flag fails to type check.

## Reading a name from source text

`IdentifierText::parse_text` consumes exactly one `IdentifierName`.
For a sequence of source code points, including possible surrogates,
use `parse` instead. Here are two of the
[checked examples](../../examples/javascript/identifier_parse_examples.hthr).
Each pair of backslashes in a Heather string represents one in the
JavaScript source.

```heather
theorem mixed: unescape(input("a\\u{62}\\u0030")) = Some(input("ab0")) { Refl() }

theorem no_separator: parse_text("\\u{6_1}") = None { Refl() }
```

There are two useful notions of a round trip.

* **Preserve the spelling.** The [scanner](../../examples/javascript/identifier_lexer.hthr)
  reads a sequence of literal characters, fixed escapes and braced
  escapes. [`read_iff`](../../examples/javascript/identifier_print.hthr)
  proves that a successful scan prints back to the exact input and
  every clean sequence of pieces reads back to itself. A clean
  spelling never treats a backslash as a literal or uses a numeric
  separator in braces. This step preserves case and leading zeroes.
* **Preserve the name.** The [parser](../../examples/javascript/identifier_parse.hthr)
  checks the range of every escape, requires at least one character
  and applies the character rules. [`exact`](../../examples/javascript/identifier_source.hthr)
  proves success exactly when the pieces form such a derivation. It
  uses the mathematical value bound in the statement. The parser
  tests significant digits before constructing the number.
  [`literal_read` and `stable`](../../examples/javascript/identifier_literal.hthr)
  prove that replacing escapes by decoded characters gives a valid
  spelling of the same name, and a second pass leaves it alone.

The [hex glyph checks](../../examples/javascript/hex_glyphs.hthr)
tie the recognized values to the three ASCII ranges. The two
round trips alone would miss a reader and a printer agreeing on
the same wrong digit. A test deliberately changes a glyph code,
another permutes two places in a fixed escape and a third removes
the character check. Each change breaks a client proof.

## Can escapes hide a reserved word?

`IdentifierName` accepts both `if` and `\u{69}f`. Both are legal
after the dot in a member access. Neither can be a variable name.
The two failures have different causes.

| Source spelling | Grammar in a non-strict script without `Yield` or `Await` | After early errors |
|---|---|---|
| `if` | Excluded by `ReservedWord` | Rejected |
| `\u{69}f` | `Identifier` | Rejected by its decoded value |
| `yield` | Literal `yield` alternative | Accepted |
| `yi\u{65}ld` | `Identifier` | Accepted |

```sh
scripts/ecma-import/translate.py --show IdentifierRestrictions
scripts/capped target/release/heather check examples/javascript/reserved_examples.hthr
```

[`syntax`](../../examples/javascript/identifier_restrictions.hthr)
chooses a grammar alternative, then `early` checks it. For instance,
the `Yield` flag removes the literal `yield` alternative from the
grammar of references and labels. It leaves that alternative in the
grammar of bindings, which reject it with an early error. This
distinction matters for semicolon insertion. The [source reader](../../examples/javascript/reserved_source.hthr)
uses exact source equality to decide whether a spelling is literal.
`unescaped` proves that test equivalent to having only literal pieces.

[`combined`](../../examples/javascript/reserved_routes.hthr) proves
the final answer depends only on the context, role and decoded string.
[`string_value`](../../examples/javascript/reserved_values.hthr) proves
that whichever alternative succeeds, its own `StringValue` operation
returns that string. In particular [`replace_escapes`](../../examples/javascript/reserved_source.hthr)
permits erasing every escape in the source without changing the result
of `IdentifierUse::read`. It also preserves rejection. These theorems
concern one whole name. Replacing text in an arbitrary program could
change token boundaries or the surrounding parse.

[`labels` and `binding_iff`](../../examples/javascript/reserved_roles.hthr)
identify the difference between the three roles. A label and a
reference agree. A binding must additionally avoid `eval` and
`arguments` in strict code. For example, the module goal rules out
`await` independently of the `Await` flag. Strict code on its own
rules out `yield` and still permits `await` with that flag clear
in a script.

In [`function f(yield, ...yi\u{65}ld) {}`](../../examples/javascript/reserved_examples.hthr)
both names are legal in the non-strict context. They take different
grammar alternatives and have the same `BoundNames` entry. The
[collision theorem](../../examples/javascript/reserved_binding.hthr)
checks both names in that context and locates the duplicate caught
by the proposed parameter check.

The caller supplies the grammar flags, goal and enclosing code.
The [lexical declaration checks](#when-can-let-become-const) enforce
the separate ban on `let` in the list of bound names. The
surrounding tokenizer and the `SV` of a string literal used as an
export name are also separate.

## Which identifier checks differ between engines?

```sh
scripts/ecma-import/compare-identifier.py --engine node --replay --diff
scripts/ecma-import/compare-identifier.py --engine node --modules --replay
python3 scripts/ecma-import/shell_tests.py "$TEST262" --engine node --group identifiers
```

The first comparison observes 208 property keys and 1,968 uses inside
ordinary functions, generators, async functions and async generators.
[Property access](../../scripts/ecma-import/identifier-cases.js) goes
through a proxy whose getter returns the key. The probe checks the
number of accesses and records every UTF-16 unit. Its source vocabulary
is fixed. The other tests compile function bodies with and without an
extra enclosing function. A `var` declaration forces a binding, object
shorthand forces a reference and a colon introduces a label. A plain
expression could instead be a literal such as `true`.

The second comparison imports 858 distinct modules. An unreachable
block exercises the top-level grammar. A nested declaration tests
the module goal with the function's own `Yield` and `Await` flags.
Modules have no dependencies. Neither the block nor the nested
function runs. Each shell loads temporary local files. Browsers
use temporary blob URLs in fresh frames on an offline page.

[`factor`](../../examples/javascript/identifier_probe.hthr) proves
that the complete reader and a comparison using a shared spelling
certificate give the same observation. The [certificates](../../examples/javascript/identifier_certificates.hthr)
check the exact spelling, the character classes and the UTF-16 units.
For a supplementary character they reconstruct it from the two
proposed units. A spelling used at several sites needs only one
lexical proof. The [driver](../../scripts/ecma-import/identifier_probes.py)
checks all proposed observations, then proves each distinct difference
before printing scores. The wrappers, engine results and observation
code are experimental inputs. Heather checks the name at the supplied
grammar site without parsing the containing JavaScript program.

| Engine | Property and function cases | Modules | Test262 runs |
|---|---:|---:|---:|
| QuickJS 2025-04-26 | 2,171 | 858 | 707 |
| SpiderMonkey 128.14.0 | 2,165 | 858 | 675 |
| Node 24.22.3 | 2,168 | 850 | 723 |
| Node 26.15.1 and QuickJS 2026-06-04, each | 2,176 | 858 | 723 |
| Chromium 156 and Firefox 153, each | 2,176 | 858 | — |
| **Total per engine** | **2,176** | **858** | **723** |

All differences in the first two columns concern syntax. QuickJS
2025 rejected the tested spellings of U+088F and U+10940. SpiderMonkey
128 additionally rejected U+1C89 and U+A7CB. The [Test262 group](../../scripts/ecma-import/shell_tests.py)
pins all 375 files in `identifiers`, `keywords`, `reserved-words`
and `future-reserved-words` at `3bdf15a6`, including the module
parse negative. The QuickJS failures are in the Unicode 17 files.
SpiderMonkey also fails the Unicode 15.1 and 16 files.

Node 24 accepted escaped `eval` and `arguments` bindings in nested
strict functions of all four kinds. Both enclosing forms exposed
eight differences each. Node 24 rejected the literal spellings
and rejected the escaped forms when compiling the strict body
directly. This smaller example uses only the Node syntax checker.

```sh
printf '%s\n' 'function f(){var ev\u{61}l;}' | node --input-type=module --check
```

It exits successfully in Node 24.22.3. Node 26.15.1 reports a syntax
error. Both reject `var ev\u{61}l;` at module top level. Both Rust
kernels accepted 8,201 entries for the first comparison and 6,658
for the second. A proved difference gives the command a nonzero exit.

## Can every code point appear in a name?

The [recorded results](../../scripts/ecma-import/identifier-observations.txt)
cover all 1,114,112 code points in seven engines. This command checks the
saved data offline and reports the first difference for each distinct
column. The two older engines make it exit with status 1 after proof replay.
Pass `--diff` to see every differing range.

```sh
scripts/ecma-import/compare-identifier-sweep.py \
  --read scripts/ecma-import/identifier-observations.txt --replay --point U+200D
```

To make a new capture, pass one or more
`--engine` options or the [browser options](javascript-web.md#comparing-real-browsers).
A live sweep compiles 2,228,224 function bodies per engine. It can take
several minutes.

```sh
scripts/ecma-import/compare-identifier-sweep.py --engine node --write target/ecma/node.txt --replay
```

For each code point the [fixture](../../scripts/ecma-import/sweep-cases.js)
compiles a property access with one six-digit braced escape, then another
with `$` before the escape. For example, `o.\u{00200d}` is invalid and
`o.$\u{00200d}` is valid. The fixture never runs either body. It also
tests the corresponding character against the engine's `ID_Start` and
`ID_Continue` regular expressions. A lone surrogate is a test input.
The escape decodes to that code point before the character tests reject it.

The table counts differences from ECMA-262 with the Unicode 17.0 data.
One code point can contribute to several columns.

| Engine | Initial | Subsequent | ID_Start | ID_Continue | Distinct points |
|---|---:|---:|---:|---:|---:|
| Node 24 and 26, QuickJS 2026-06-04, Chromium 156 and Firefox 153, each | 0 | 0 | 0 | 0 | 0 |
| QuickJS 2025-04-26 | 4,647 | 4,699 | 4,647 | 4,699 | 4,699 |
| SpiderMonkey 128.14.0 | 9,571 | 9,756 | 9,571 | 9,758 | 9,758 |

SpiderMonkey accounts for the two different counts in the last row.
It accepts U+200C and U+200D in the second position while its
`ID_Continue` expression rejects both. The two measurements exercise
different parts of an implementation.

### What does the certificate establish?

1. [`DigitValue::recover`](../../examples/javascript/escape_printer.hthr)
   proves that padded hexadecimal digits read back as their original
   value if the leading digit fits. Six digits suffice for every code point.
2. [`IdentifierSweep::start` and `part`](../../examples/javascript/identifier_sweep.hthr)
   take those digits through the source scanner, escape decoder and
   early errors. For an arbitrary code point the two answers are exactly
   the generated character tests.
3. The [proof generator](../../scripts/ecma-import/sweep_proofs.py)
   splits at Unicode boundaries, `$`, `_` and changes in observations.
   Each of 1,915 ranges has a proof for every point it contains.
   [`Cover`](../../examples/javascript/identifier_coverage.hthr) joins
   adjacent proofs at a shared boundary. The resulting `observations`
   theorem in `target/ecma/identifier_survey.hthr` applies to every
   `JSCodePoint`. It proves the predicted reading, the number of distinct
   engine profiles, and the four difference flags for each profile.
   Naming each pair of leaves keeps individual proofs within the
   default replay limits. Both Rust kernels and Lean accepted all 7,764
   entries with no axioms.

The capture begins with a format identifier and groups of engines with
identical answers. Each following line gives a start point and one hex
digit per group. The four bits from low to high mean initial, subsequent,
`ID_Start` and `ID_Continue`. Each line applies up to the next start,
with `110000` marking the end. The [reader](../../scripts/ecma-import/sweep_observations.py)
checks a lossless round trip. A separate [audit](../../scripts/ecma-import/sweep_probes.py)
expands the ranges against both the capture and the flat Unicode data.
The engines, fixture and transcription of observations remain experimental
inputs. A checked difference alone cannot identify a bug in an engine.

## When is it safe to drop the two joiners?

`a\u200C` and `a\u200D` are both legal identifier spellings. In
[ES2024](https://github.com/tc39/ecma262/blob/0b24a049c11fe0604b1c929772e7cbd671b78492/spec.html#L16576-L16580)
the grammar listed ZERO WIDTH NON-JOINER and ZERO WIDTH JOINER explicitly.
[ES2025](https://github.com/tc39/ecma262/blob/84b38ad852ff426795fa29cebc06949027336c64/spec.html#L16798-L16800)
omits both terminals. What would happen if an implementation took that
edit while keeping an older Unicode table?

[`IdentifierPolicy::can_drop`](../../examples/javascript/identifier_upgrade.hthr)
answers for **any** choice of Unicode properties. The two grammars
return the same parse tree or failure for every spelling exactly when
`ID_Continue` already includes U+200C and U+200D. A dollar sign followed
by an escape for a missing joiner distinguishes the grammars.
[`upgrade`](../../examples/javascript/identifier_joiners.hthr) also
characterizes agreement when the property tables change at the same time.

There is a reason to test the two positions in the [sweep](#can-every-code-point-appear-in-a-name).
For parsers that vary only these two character tests,
[`IdentifierPolicy::sweep`](../../examples/javascript/identifier_upgrade.hthr)
proves that agreement on those two Boolean probes per code point is
equivalent to equality of **all parse results**. One direction uses a
one-character name for the first test and a universally valid dollar
prefix for the second. In the other direction, the common scanner and
escape decoder supply the same sequence, and pointwise equality extends
to the test on the tail of any length. This hypothesis about a shared
parser is essential. The theorem does not establish that a particular
engine tokenizes arbitrary JavaScript correctly.

### Which Unicode upgrades preserve a parse?

[`IdentifierVersion::inclusion`](../../examples/javascript/identifier_growth.hthr)
gives an exact order on four versions of the identifier language. The
15.0 model uses the explicit joiners. From 15.1 onwards
[`new_grammar`](../../examples/javascript/identifier_releases.hthr)
also permits the shorter rule. For these models every successful parse
in version `a` returns the same tree in `b` **if and only if** `a` is
no newer than `b`. Each strict upgrade admits a witness that every
earlier version here rejects.

| Unicode | ID_Start | ID_Continue | A distinguishing initial escape |
|---|---:|---:|---|
| 15.0 | 136,345 | 139,482 | `\u{000041}` is present in all four |
| 15.1 | 136,967 | 140,108 | `\u{02ebf0}` |
| 16.0 | 141,269 | 144,541 | `\u{001c89}` |
| 17.0 | 145,916 | 149,240 | `\u{00088f}` |

The [reader](../../scripts/ecma-import/identifier_editions.py) checks
the character classes, the table giving values to the old terminals,
and the two escape errors in six ECMA-262 snapshots. The [Unicode reader](../../scripts/ecma-import/unicode_updates.py)
reconstructs both properties over the entire code space from the
[78 additions](../../examples/javascript/identifier-additions.txt)
and the [Unicode 17 table](#checking-the-unicode-data). It verifies an
independent digest of each complete pair of property vectors. A removal
or the promotion of an existing continuation to an initial would require
another representation. The importer rejects either change.

```sh
scripts/ecma-import/identifier_editions.py
scripts/ecma-import/unicode_updates.py --compare scripts/ecma-import/identifier-observations.txt
scripts/capped target/release/heather check --root examples/javascript examples/javascript/identifier_growth.hthr
```

To recheck the inputs, pass `--spec 2024 /path/to/spec.html` to
`identifier_editions.py`, repeating the option for other years or
`draft`. Pass `--ucd /path/to/ucd` to `unicode_updates.py` with the
[version directories](https://github.com/unicode-org/unicodetools/tree/243a758f24ad7d9a900235c580d3ac97de8668e8/unicodetools/data/ucd)
`15.0.0` through `17.0.0` from the table. Both readers check the full
input digests before extracting and support `--write`.

The empirical comparison tries each set of grammar rules with each
Unicode table. Every SpiderMonkey 128 result matches Unicode 15.0 with
the older grammar. QuickJS 2025 matches Unicode 16.0, and the remaining
five engines match Unicode 17.0. For the latter two tables both grammars
give the same observations. These matches describe the tested behavior.
They cannot identify which implementation or data files an engine uses.

## Comparing parameter checks with engines

```sh
scripts/ecma-import/compare-parameter.py --engine node --replay
scripts/ecma-import/compare-parameter.py --engine node --edition proposed --replay
python3 scripts/ecma-import/shell_tests.py "$TEST262" --engine node --group parameters
```

The first command compares both versions with the same observations.
It exits with a failure on **any** disagreement. Use `--diff` to print
all examples. On Node 24 the second command passes. The third uses a
[Test262 checkout](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7).

Take `function f(a, ...a) {}`. The published checks miss the
duplicate. The proposed rule and every engine here reject it. For
`function f(a, ...b) {}` both rules predict an own `length` of one,
non-writable, non-enumerable and configurable.

The [generator](../../scripts/ecma-import/parameter_probes.py)
prints scripts and Heather terms from the same
[parameter trees](../../scripts/ecma-import/parameter_cases.py).
It varies inherited and local strictness, directives, function kinds,
methods, setters and arrows. An outer function keeps declarations
local. The [observer](../../scripts/ecma-import/parameter-cases.js)
evaluates the wrapper and inspects the returned function without
calling it. It records a syntax error or a safe non-negative integer
and all three descriptor flags. Any other exception aborts the run.

[`ParameterProbe::install`](../../examples/javascript/parameter_probe.hthr)
connects a successful prediction to `SetFunctionLength` on a fresh
ordinary function. `identifies` proves uniqueness of the count from
the Number under the safe bound. The [report proof](../../examples/javascript/parameter_report.hthr)
lets each tree and each surrounding context be checked separately
and reused. Each of the seven distinct spelling leaves has a
[certificate](../../examples/javascript/source_binding.hthr) that the
parser returns the proposed tree on that exact spelling. Changing
the string or just the proposed tree breaks the certificate.
All 83 parameter trees now have an additional certificate. The generated
grammar constructors must print exactly the parameter text handed to
the engine, project to the same binding tree used for the observation,
and agree with the proposed result of `ContainsExpression`.
Python suggests results. Heather checks the equations
against both sets of early errors and proves each distinct difference
from the observations. The surrounding wrapper, open token fragments, engine
harness and choice of which early errors apply remain part of the experiment.

| Engine builds | Published | Proposed |
| --- | ---: | ---: |
| Node 24 and 26, SpiderMonkey 128, Chromium 156, Firefox 153, QuickJS 2026-06-04 | 1,830/2,060 | 2,060/2,060 |
| QuickJS 2025-04-26 | 1,536/2,060 | 1,766/2,060 |

All seven rejected exactly the 902 cases rejected by the proposed
checks. The published checks reject 672. QuickJS 2025 also reported
a length one too large on 294 accepted scripts spanning 14 parameter
lists. For instance `(function (...[x]) {}).length` and
`(function (...[...{[0]: x}]) {}).length` both returned one.
The same build returned zero for `(function (...x) {})` and for
`(function (a = 0, ...[x]) {})`.

Both Rust kernels accepted 15,566 globals with zero axioms and
no unfinished proofs. The bundle includes 4,120 predictions and
818 distinct disagreements, counting the 230 extra syntax errors
once and the 294 length differences under each rule. The five shells
each passed all 657 runs over 337 Test262 files in the parameter
group, including the QuickJS build that differed on rest patterns.
