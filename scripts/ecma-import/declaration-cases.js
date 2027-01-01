// Every input gets a private lexical scope and a new set of identities.
// The two potentially failing reads use the source identifiers literally.
async function declarationCase([mode, first, read, last]) {
  const events = [], values = [Symbol("outside")];
  const errors = [null, Symbol("a"), Symbol("x")];
  const key = mode === "sync" ? Symbol.dispose : Symbol.asyncDispose;
  const label = value => ["outer", "a", "x"][values.indexOf(value)] || "other";
  function release(i, action, valid) {
    events.push(valid ? "call-" + i : "wrong");
    if (action === "throw") throw errors[i];
    if (action === "reject") return Promise.reject(errors[i]);
  }
  let original;
  function savedError(error) {
    if (!(error instanceof ReferenceError)) return "other";
    return error === original ? "same" : "tdz";
  }
  function outcome(error) {
    const chain = [];
    let shape = true;
    while (error instanceof SuppressedError) {
      if (chain.length > 8) throw new Error("unexpected suppression depth");
      if (Object.getPrototypeOf(error) !== SuppressedError.prototype) shape = false;
      for (const name of ["error", "suppressed"]) {
        const d = Object.getOwnPropertyDescriptor(error, name);
        if (!d || !d.writable || d.enumerable || !d.configurable) shape = false;
      }
      chain.push(tag(error.error));
      error = error.suppressed;
    }
    original = error;
    return [chain.concat(tag(error)), shape];
  }
  function tag(error) {
    if (error instanceof ReferenceError) return "tdz";
    if (error === errors[1]) return "a";
    if (error === errors[2]) return "x";
    return "other";
  }

  const prefix = first === "absent" ? "" : `a = values[1] = {
    get [key]() {
      events.push(this === values[1] ? "get-1" : "wrong");
      return function () { return release(1, first, this === a && arguments.length === 0); };
    }
  }, `;
  const fallback = mode === "fallback" ? `get [Symbol.asyncDispose]() {
    events.push(this === values[2] ? "missing" : "wrong");
    return undefined;
  },` : "";
  const inspect = {
    self: "return x;", forward: "return z;",
    earlier: 'events.push("read-" + label(a));', call: ""
  }[read];
  const tail = read === "forward" ? ", z = null" : "";
  const using = mode === "sync" ? "using" : "await using";
  const AsyncFunction = (async function () {}).constructor;
  const run = AsyncFunction("first", "last", "key", "second", "events", "values",
    "release", "label", "outcome", "savedError", `
    "use strict";
    const a = values[0], x = values[0], z = values[0];
    let capture, result = [];
    try {
      ${using} ${prefix}x = values[2] = {
        ${fallback}
        get [second]() {
          capture = () => x;
          events.push(this === values[2] ? "get-2" : "wrong");
          ${inspect}
          return function () { return release(2, last, this === x && arguments.length === 0); };
        }
      }${tail};
    } catch (e) {
      result = outcome(e);
    }
    const outer = label(x);
    let saved;
    try { saved = label(capture()); }
    catch (e) { saved = savedError(e); }
    return [events, result, outer, saved];
  `);
  return run(first, last, key, mode === "fallback" ? Symbol.dispose : key, events,
             values, release, label, outcome, savedError);
}
