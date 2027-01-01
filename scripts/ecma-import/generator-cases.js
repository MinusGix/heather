// A distinct symbol for each role. Retain the actual result objects
// across all calls so reuse and changes to earlier objects are visible.
function generatorCase([started, first, firstArgs, second, secondArgs]) {
  const tokens = Array.from({length: 7}, (_, i) => Symbol(String(i)));
  function* job() {
    try { yield tokens[0]; return tokens[2]; }
    finally { yield tokens[1]; }
  }
  const g = job();
  const results = [];
  function call(method, args, i) {
    const values = {
      Missing: [], Explicit: [undefined], Single: [tokens[i]], Extra: [tokens[i], tokens[6]],
    };
    try {
      results.push({returned: true, value: g[method](...values[args])});
    } catch (value) {
      results.push({returned: false, value});
    }
  }
  if (started) call("next", "Single", 3);
  call(first, firstArgs, 4);
  call(second, secondArgs, 5);

  const seen = new Set();
  function label(x) {
    return x === undefined ? "Undefined" : tokens.indexOf(x);
  }
  function property(d) {
    return d && Object.hasOwn(d, "value") && d.enumerable && d.writable && d.configurable;
  }
  return results.map(({returned, value}) => {
    if (!returned) return label(value) === -1 ? ["Wrong"] : ["Throw", label(value)];
    if (value === null || typeof value !== "object" || value === g || seen.has(value)
        || Object.getPrototypeOf(value) !== Object.prototype) return ["Wrong"];
    seen.add(value);
    const keys = Reflect.ownKeys(value);
    if (keys.length !== 2 || keys[0] !== "value" || keys[1] !== "done") return ["Wrong"];
    const v = Object.getOwnPropertyDescriptor(value, "value");
    const d = Object.getOwnPropertyDescriptor(value, "done");
    if (!property(v) || !property(d) || typeof d.value !== "boolean" || label(v.value) === -1) return ["Wrong"];
    return ["Result", label(v.value), d.value];
  });
}
