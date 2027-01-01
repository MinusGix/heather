# Which error survives closing an iterator?

This loop throws `"body"` and closes the iterator. The call to `return`
throws too. Run it in a JavaScript console to see both effects.

```js
const seen = []
const xs = {
  [Symbol.iterator]() { return this },
  next() { return { value: undefined, done: false } },
  get return() {
    seen.push("get return")
    return function () { seen.push("call return"); throw "close" }
  }
}
try {
  for (const value of xs) { seen.push(value); throw "body" }
} catch (e) { seen.push(e) }
seen  // [undefined, "get return", "call return", "body"]
```

Change `throw "body"` to `break`. The last entry becomes `"close"`.
If the close function returns a primitive, `break` produces a `TypeError`,
while the throwing body still gives `"body"`. A missing `return` method
skips the call entirely.

The [close proof](../../examples/javascript/iterator_close.hthr) covers
the iterator operation for arbitrary state and arbitrary outcomes of
property reads and calls. The loop above supplies the incoming completion.
Its syntax and control flow are outside this proof.

## Follow one saved result

From a checkout with Heather built, run

```sh
scripts/ecma-import/translate.py --show IteratorNext
scripts/ecma-import/translate.py --uses Call
scripts/capped target/release/heather check examples/javascript/iterator_order.hthr
```

The [2026 text](https://tc39.es/ecma262/2026/#sec-iteratornext)
calls the saved next method with the iterator as receiver. Step 1.1
passes no argument, while step 2.1 passes a singleton list even when
the supplied value is `undefined`. Each saves the result through
`Completion`. The branches join at step 3. A throw sets `[[Done]]`
and returns the exception at 3.2. This is why the normal unwrap
`! _result_` in step 4 is safe. Both unwrappings read a local.
Neither repeats the call.

The [source reader](../../scripts/ecma-import/iterator_model.py) binds
the two results to the same fresh name, checks the throw test and
follows each return. The [index](../../scripts/ecma-import/source_map.py)
links the unwrap to its possible producers using the original nested
step numbers. The two `!` reads include the test and return that justify
them. Across these ten rules there are 22 calls, seven captured results
and ten reads with `?` or `!` on a local. The enclosing `Completion`
and its argument count as two calls. A marker on a nested argument
belongs to that argument alone.

The [ESMeta reader](../../scripts/ecma-import/iterator_tree.py)
checks all fields of a second syntax tree, then emits its own equations
for the generated functions and their continuations. It checks the
argument list, call order, saved variables, flags, primitive result
guards and the direction of the close loop. Changing a recognized
`[[Done]]` literal changes the equation. An unfamiliar shape stops
translation. The two readers share Heather's value and effect model.

## Reading a result object

An [Iterator Record](../../examples/javascript/iterator_inputs.hthr)
contains an object identity, the value read from `"next"` and a Boolean
`done`. Its method can be non-callable. `GetIteratorDirect` saves the
value and defers that check to `Call`. The state during a step is a pair
of the record and an arbitrary store. Code invoked by getters can change
the store. Throwing preserves the store and any changes to the record.

[`cached` and `observed`](../../examples/javascript/iterator_order.hthr)
expose the state passed between the factory call, next-method lookup,
the next call and the `"done"` getter. The next call uses the saved
method even if the property has since changed. `observed` applies the
imported `ToBoolean` with the caller's host.

[`step_value_exact`](../../examples/javascript/iterator_step.hthr)
equates the generated steps with a sequence of ordinary reads followed
by one update to the record. There is no assumption that getters are
pure or that `done` was initially false.

| Outcome | Last user-code operation | Record after the step | Result |
|---|---|---|---|
| Next call throws | Call | Done | Same exception |
| Next call returns a primitive | Call | Done | Allocated TypeError |
| Reading `done` throws | Getter for `done` | Done | Same exception |
| `done` is truthy | Getter for `done` | Done | `Ok(None)` |
| Reading `value` throws | Getter for `value` | Done | Same exception |
| `done` is falsy and `value` is `v` | Getter for `value` | Unchanged | `Ok(Some(v))` |

In particular `Some(Undefined)` reaches the loop body. `None` skips
the value read. A record's `done` flag does not itself prevent a
subsequent call to `IteratorNext`. Callers decide when to stop.

## Several iterators

[`IteratorCloseAll`](https://tc39.es/ecma262/2026/#sec-iteratorcloseall)
works from the end of the input list. Each attempted close looks up
`"return"` in the state left by later entries. When present and callable,
the method receives the iterator as `this` and an empty argument list.
Each failure can change what the next lookup sees.

The [list proofs](../../examples/javascript/iterator_closing.hthr) give
three useful ways to reason about a caller.

- `close_append` decomposes closing `xs ++ ys` into closing `ys` and then
  `xs`, threading both the completion and the store.
- `drain` proves that an incoming throw survives all attempts, including
  errors in lookup or invocation. The resulting store is exactly the
  store from all those attempts. An invalid return value does not allocate
  another error on this path.
- `first_throw` lets a successful suffix change the store. If the next
  close throws, its error survives every remaining close. Repeated
  records are visited once per occurrence.

The non-throw payload is a type parameter. It may include a return
value, a break target or a continue target. The close proofs preserve
that payload on success without inspecting it. Full statement evaluation,
async iteration and iterator helpers still need their own translations.
