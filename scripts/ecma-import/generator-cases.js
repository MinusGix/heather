// A distinct symbol for each role. Retain the actual result objects
// across all calls so reuse and changes to earlier objects are visible.
function generatorCase(input) {
  if (input[0] === "entry") return observeEntry(input);
  const [started, first, firstArgs, second, secondArgs] = input;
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

  return generatorResults(g, tokens, results);
}

// Calling a generator instantiates the parameters before reading the
// prototype. Borrow the intrinsic methods even if the new prototype has
// none. Record the function's own property before either method can run.
function observeEntry([, kind, body, mode, first, second]) {
  const tokens = Array.from({length: 7}, (_, i) => Symbol(String(i)));
  const replacement = {};
  const job = {
    normal: function* (x = init()) { x; },
    return: function* (x = init()) { return x; },
    throw: function* (x = init()) { throw x; },
  }[body];
  const original = job.prototype;
  const intrinsic = Object.getPrototypeOf(job).prototype;
  function init() {
    job.prototype = kind === "Null" ? null : kind === "Primitive" ? tokens[3] : replacement;
    if (kind === "Abrupt") throw tokens[1];
    return tokens[0];
  }
  function own() {
    const d = Object.getOwnPropertyDescriptor(job, "prototype");
    if (!d) return null;
    const x = d.value;
    const v = x === original ? "Original" : x === replacement ? "Object"
      : x === null ? "Null" : x === undefined ? "Undefined" : tokens.indexOf(x);
    return [v, d.writable, d.enumerable, d.configurable];
  }
  const args = {Missing: [], Explicit: [undefined], Single: [tokens[2]], Extra: [tokens[2], tokens[6]]};
  let g;
  try {
    g = job(...args[mode]);
  } catch (x) {
    return [own(), ["AtCall", x === undefined ? "Undefined" : tokens.indexOf(x)]];
  }
  const descriptor = own();
  if (g === null || typeof g !== "object") return [descriptor, ["BadCall"]];
  const parent = [original, replacement, intrinsic].indexOf(Object.getPrototypeOf(g)) + 1;
  function call(method, arg) {
    try {
      return {returned: true, value: Reflect.apply(intrinsic[method], g, [arg])};
    } catch (value) {
      return {returned: false, value};
    }
  }
  const results = [call(first, tokens[4]), call(second, tokens[5])];
  return [descriptor, ["AtMethods", parent, ...generatorResults(g, tokens, results)]];
}

function generatorResults(g, tokens, results) {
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
