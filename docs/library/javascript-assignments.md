# Which setter runs?

Here is a way to tell whether a JavaScript engine saves a property key
across a write. The key changes while evaluating the right operand.

```js
function probe(simple) {
  const log = [], other = Symbol();
  let changed = false;
  const key = {
    [Symbol.toPrimitive](hint) {
      log.push(hint);
      return changed ? other : "";
    }
  };
  const obj = {
    get [""]() { log.push("get"); return null },
    set [""](v) { log.push("first") },
    set [other](v) { log.push("second") },
  };
  function rhs() { log.push("rhs"); changed = true; return 1 }
  if (simple) obj[key] = rhs();
  else obj[key] ??= rhs();
  return log;
}
```

| Expression | Trace from the model |
|---|---|
| `obj[key] ??= rhs()` | string, get, rhs, first |
| `obj[key] = rhs()` | rhs, string, second |

The logical assignment converts the key to read the value and retains
that key. The simple assignment postpones conversion until after the
right operand. See the [general proofs](javascript-design.md#following-a-computed-key).
The checked examples [`saved_key` and `late_key`](../../examples/javascript/assignment_observations.hthr)
also record evaluation of the two left operands, use a fresh symbol as
the assigned value and check each property's descriptor.

## Reproducing the comparison

After the [release build](javascript-design.md#try-it), run one or more
script shells from the repository root.

```sh
scripts/ecma-import/compare-assignments.py --engine node --replay
scripts/ecma-import/compare-assignments.py --engine qjs --engine js128 --engine node --replay --test262 /path/to/test262
```

**A disagreement makes the command exit with an error.** This is an
optional experiment. The offline tests in `scripts/ecma-import/test.py`
require neither a shell nor Test262. They include a deliberately wrong
second conversion.

The [JavaScript](../../scripts/ecma-import/assignment-cases.js) runs
`base()[index()]` with `=`, `&&=`, `||=` and `??=`, in sloppy and strict
mode. The 23 fixtures include inherited accessors and data, missing
properties, refusal to write, throws in each phase, and changes to the
setter, writability or prototype during the right operand. Six fixtures
also exercise a short-circuiting left value for each logical operator.
Each observation records the completion, ordered events including the
receiver and setter argument, any error class and three own descriptors.

The [driver](../../scripts/ecma-import/probe_results.py) proposes one
Heather equation per distinct input and observation. Each equation has
to hold by reduction. A failure at a generated `Refl()` identifies a
disagreement. Other errors stop the comparison. The driver retries the
remaining proofs together and writes three files in `target/ecma`.

| File | Contents |
|---|---|
| `assignment-candidates.hthr` | All distinct equations proposed by the engines |
| `assignment-disagreements.hthr` | Equations for which the proof failed |
| `assignments.hthr` | Equations accepted together, replayed in both Rust kernels with `--replay` |

Engine votes have no role in the proof. A disagreement calls for checking
the edition, the translation, the fixtures and the engine. The model and
the JavaScript describe the same setup separately. Their correspondence
is a review obligation.

The key object has its own data property under `Symbol.toPrimitive`.
The generated `ToPropertyKey` looks it up and calls the method. The trace
includes the receiver and the entire argument list, so passing the base
object as `this` or using the hint `"default"` would fail the equation.
The model takes the decimal printers as parameters. The equations hold
for **every** choice of printers because no fixture formats a number.

## Observations on four shells

Each version below ran the same 220 inputs. The last two columns are a
separate check with [Test262](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions).
Counts include each applicable strictness mode.

| Engine | Agrees with Heather | Test262 logical | Test262 simple |
|---|---:|---:|---:|
| QuickJS 2025-04-26 | 216/220 | 138/138 | 195/195 |
| SpiderMonkey 128.14.0 | 202/220 | 132/138 | 194/195 |
| Node 24.22.3 | 214/220 | 132/138 | 189/195 |
| Node 26.15.1 | 214/220 | 132/138 | 189/195 |

The four runs yielded 248 distinct equations. Heather accepted 220, one
per input. Both Rust kernels replayed them with zero unfinished entries.
Three behaviours account for the other 28.

* Both Node versions converted the changed key twice on all three logical
  writes. The second setter ran. This also shows up in the three
  `*-topropertykey-once.js` Test262 files.
* SpiderMonkey converted an object key on a null base before failing a
  logical assignment. A throwing hook can change which error is observed.
  See `*-lhs-before-rhs.js`.
* QuickJS converted the key on a null base in simple assignment after a
  successful right operand. `null_before_key` proves that the specified
  operation throws a TypeError before that hook could run. A small example
  is `null[{ [Symbol.toPrimitive]() { throw null } }] = 1`.

Other Test262 failures involve identifier bindings. The SpiderMonkey run
missed the ReferenceError for a strict write after deletion in
`assignment-operator-calls-putvalue-lref--rval-.js`. Node failed the six
`S11.13.1_A5_T*.js` and `S11.13.1_A6_T*.js` cases where a binding appears
or disappears during the right operand.

The [runner](../../scripts/ecma-import/shell_tests.py) checks a hash
covering the file names, bodies and harness at Test262 revision
`3bdf15a6e251c469fea90cc613486b84272785a7`. It takes the 81 immediate
`*.js` files in `logical-assignment` and the 109 in `assignment`, excluding
the destructuring subdirectory. It runs each file and mode in a fresh
process. Positive cases run as global scripts, using `node:vm` for Node.
The runner checks that a top-level `var` creates a non-deletable property
of the global object. An indirect eval could silently change this result.
It uses eval to catch expected parse errors, with `$DONOTEVALUATE` to
distinguish execution. These counts measure shell behavior on this
pinned set. To add the three Annex B files
on a shell with the real host hook, use

```sh
scripts/ecma-import/compare-assignments.py --engine js128 --test262 /path/to/test262 --annex-b
```

SpiderMonkey passed all six Annex B runs with `createIsHTMLDDA()`.

## Deleting a property or a binding

Two more groups at the same Test262 revision exercise these operations
directly. Each command checks the hash of the additional inputs and
harness files before running any test. The second group supplies the two
helpers for observing proxy operations in the order requested by each file.

```sh
python3 scripts/ecma-import/shell_tests.py /path/to/test262 --group delete --engine qjs
python3 scripts/ecma-import/shell_tests.py /path/to/test262 --group with --engine js128
```

| Engine | `delete`, 69 files | `with`, 181 files |
|---|---:|---:|
| QuickJS 2025-04-26 | 103/103 | 182/182 |
| SpiderMonkey 128.14 | 101/103 | 171/182 |
| Node 24.22.3 | 101/103 | 174/182 |
| Node 26.15.1 | 101/103 | 174/182 |

The deletion failures distinguish two stages of `delete super[key]`.
SpiderMonkey ran a throwing conversion during the
[computed super test](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/delete/super-property-topropertykey.js).
Both Node builds ran the index expression while
[`this` was still uninitialized](https://github.com/tc39/test262/blob/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/delete/super-property-uninitialized-this.js).
Each file ran in both strict and sloppy mode. In either case the
expected result was a ReferenceError before the observable action.

The `with` tests include proxy call sequences, assignment through a
disappearing binding, statement completion values and typed arrays.
Only a subset of that behavior is covered by the
[binding proofs](javascript-design.md#what-survives-deletion). The
runner reports each failed file and mode and exits nonzero when there
are discrepancies.

### Can converting the key change the error?

```js
function deletion(base) {
  const log = [];
  const key = { [Symbol.toPrimitive]() { log.push("convert"); throw null } };
  function index() { log.push("index"); return key }
  try { delete base[index()] }
  catch (e) { return [log, e === null ? null : e.name] }
}
```

For `null` and `undefined`, [`delete_nullish`](../../examples/javascript/delete_laws.hthr)
predicts `[["index"], "TypeError"]`. An exception thrown by `index()`
itself would propagate. On an object base the conversion can run and
mutate the very property under discussion. `delete_at` proves that
the removal starts with the state **after** conversion. In
[`refuse_after_lock`](../../examples/javascript/assignment_observations.hthr)
the hook makes a configurable accessor non-configurable and the strict
deletion throws. Neither the getter nor the setter runs.

```sh
scripts/ecma-import/compare-delete.py --engine node --engine qjs --replay --test262 /path/to/test262
```

The [48 cases](../../scripts/ecma-import/delete_probes.py) use the
same descriptors, observations and keys as the assignment comparison.
SpiderMonkey and both Node builds matched all 48. QuickJS matched 40,
despite passing the entire pinned Test262 group. It called the hook on
both nullish bases in both modes. When the hook throws, the result in
the example above becomes `[["index", "convert"], null]`. The comparison
checks the 48 model equations and eight inequalities in
`target/ecma/deletions.hthr`.

## Which binding receives the write?

Change the visibility of the inner binding during the first lookup.
Use a function created inside `with` so that its body can be strict.
The outer source containing the `with` statements must be sloppy.

```js
function choose(expanded) {
  let hidden = false;
  const inner = {x: null}, outer = {x: null}, fresh = Symbol();
  const mask = { get x() { const before = hidden; hidden = true; return before } };
  Object.defineProperty(inner, Symbol.unscopables, {get() { return mask }});
  const expression = expanded ? "x ?? (x = rhs())" : "x ??= rhs()";
  const run = Function("outer", "inner",
    'with (outer) { with (inner) { return function(rhs) { "use strict"; return ' +
    expression + '; }; } }')(outer, inner);
  const result = run(() => fresh);
  return [result === fresh, inner.x === fresh, outer.x === fresh];
}
```

| Source | `choose(false)`, direct | `choose(true)`, expanded |
|---|---|---|
| [Heather](../../examples/javascript/scope_observations.hthr), QuickJS and SpiderMonkey | `[true, true, false]` | `[true, false, true]` |
| Both Node versions | `[true, false, true]` | `[true, false, true]` |

The getter hides the inner name for **future** lookups. The logical
assignment already has its reference. The expanded form looks up `x` a
second time before `rhs()`. `ScopeProbe::same_answer_wrong_object` proves
that just checking the completion would miss the difference. See the
[general criterion for expansion](javascript-design.md#when-can-we-expand-a-logical-assignment).

```sh
scripts/ecma-import/compare-scopes.py --engine qjs --engine js128 --engine node --replay --test262 /path/to/test262
```

The [fixture](../../scripts/ecma-import/scope-cases.js) checks reads,
writes, the three logical assignments and their expansions, and sloppy
deletion. It includes disappearing properties, throwing getters, new
bindings and an object that becomes non-extensible. It observes the
result or exception, the two final descriptors, visibility, extensibility
and the event sequence. The instrumented runs add a proxy to log calls
to `has`, `get`, `set` and `deleteProperty` on `x`. Their Heather
counterpart logs these method boundaries and delegates to the ordinary
store. It assumes the transparent forwarding used here. General proxy
invariants and compilation of the surrounding function are outside this
experiment.

| Shell | Plain | Instrumented | All |
|---|---:|---:|---:|
| QuickJS 2025-04-26 | 73/73 | 287/287 | 360/360 |
| SpiderMonkey 128.14 | 58/73 | 135/287 | 193/360 |
| Node 24.22.3 | 6/73 | 41/287 | 47/360 |
| Node 26.15.1 | 6/73 | 41/287 | 47/360 |

On the instrumented example, SpiderMonkey omitted the final `has`
before the direct write. Both Node versions repeated the visibility
lookup **after** `rhs()` in both forms. Many mismatches differ only in
the event trace. The [predictions](../../scripts/ecma-import/scope_probes.py)
must pass the same proof checks as the super experiment below. The four
shells supplied 812 distinct observations. Inspect the 360 equations and
452 inequalities in `target/ecma/scopes.hthr`.

A proposed trace comes with intermediate heaps after lookup and read,
and after a second lookup when the expansion needs one. The lemmas
`picked`, `read_at`, `write_at` and `erase_at` connect those steps to
the translated operations. Heather checks the entire intermediate store
before projecting the final observation. Changing just the visibility
flag in a proposed intermediate heap invalidates the proof. This keeps
the reference kernel from repeating all the lookups for each output field.

## Computed super properties

The [`super` rules](javascript-design.md#when-does-super-choose-its-prototype)
also have a dedicated Test262 group. It pins the 43 `prop-*.js` files under
`test/language/expressions/super`. Constructor calls are a separate production.

```sh
python3 scripts/ecma-import/shell_tests.py /path/to/test262 --group super --engine node
```

QuickJS and Node 26 passed all 82 runs. SpiderMonkey passed 78 and
Node 24 passed 74. The differences were in the
[GetSuperBase before ToPropertyKey cases](https://github.com/tc39/test262/tree/3bdf15a6e251c469fea90cc613486b84272785a7/test/language/expressions/super).
SpiderMonkey failed the compound assignment and increment files in
both modes. Node 24 also failed the read and simple assignment files.
The latter two operators have direct proofs here. The other two files
are additional engine checks.

### Which prototype receives the write?

A simple test checks for the right value. Here all four shells returned
the same value and **none** gave the event sequence of the pinned rule.
Try a method that moves its home object's prototype at each step.

```js
function movingSuper() {
  const log = [], receiver = {}, replacement = Symbol();
  const parents = Array.from({length: 5}, (_, i) => ({
    get x() { log.push("get " + i); move(3); return null },
    set x(v) { log.push("set " + i) }
  }));
  const home = { m() { "use strict"; return super[index()] ??= rhs() } };
  function move(i) { Object.setPrototypeOf(home, parents[i]) }
  function index() {
    log.push("index"); move(1);
    return { [Symbol.toPrimitive](hint) { log.push(hint); move(2); return "x" } };
  }
  function rhs() { log.push("rhs"); move(4); return replacement }
  move(0);
  home.m.call(receiver);
  return [log, parents.indexOf(Object.getPrototypeOf(home))];
}
```

| Source | Events | Final parent | Agreement across 246 inputs |
|---|---|---:|---:|
| [Heather](../../examples/javascript/super_observations.hthr), `saved_base` | index, string, get 1, rhs, set 1 | 4 | |
| QuickJS 2025-04-26 | index, string, get 0, rhs, set 0 | 4 | 171/246 |
| SpiderMonkey 128.14 | index, string, get 2, rhs, set 2 | 4 | 203/246 |
| Node 24.22.3 | index, string, get 2, rhs, string, set 2 | 2 | 143/246 |
| Node 26.15.1 | index, string, get 1, rhs, string, set 4 | 2 | 155/246 |

The [full fixture](../../scripts/ecma-import/super-cases.js) also checks
the receiver, method arguments, completion and error class. It varies the
five forms of the key, strictness, short circuits, null prototypes, early
access to `this`, errors and missing setters. Run it on one or more shells.

```sh
scripts/ecma-import/compare-super.py --engine qjs --engine js128 --engine node --replay --test262 /path/to/test262
```

The [predictor](../../scripts/ecma-import/super_probes.py) proposes an
outcome using the order of operations in the general proofs. Heather
must prove every prediction by reduction. For each distinct alternative
it first rewrites with that proof, then proves an **inequality** with the
engine observation. A bad prediction or a false inequality stops the
run. Inspect `target/ecma/super_members.hthr` for both kinds of proof
and `super-disagreements.hthr` for the engine proposals that differ.

Across the four versions above, 442 distinct input and observation
pairs yielded 246 proved model outcomes and 217 proved differences.
On 21 inputs no shell matched the model. These proofs compare concrete
data. Whether a trace accurately represents an engine or the fixture
accurately models its JavaScript remains a separate question.
