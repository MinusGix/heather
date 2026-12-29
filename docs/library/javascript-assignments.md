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
the destructuring subdirectory. It runs each file and mode in a new
process via indirect eval, including the parse-negative cases. This is
a small harness for this pinned set. These counts are shell results,
not translations of the tests to Heather. To add the three Annex B files
on a shell with the real host hook, use

```sh
scripts/ecma-import/compare-assignments.py --engine js128 --test262 /path/to/test262 --annex-b
```

SpiderMonkey passed all six Annex B runs with `createIsHTMLDDA()`.
