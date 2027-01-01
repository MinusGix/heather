// Every invocation has its own sentinel values, resources and event log.
// The getters return ordinary functions. A throw can therefore happen
// before Await, even when the key is Symbol.asyncDispose.
async function disposalCase([first, middle, last, body]) {
  const events = [];
  const tokens = [0, 1, 2, 3].map(i => Symbol(String(i)));
  const value = (index, action) => {
    if (action === "none" || action === "null") return null;
    if (action === "undefined") return undefined;
    if (action === "primitive") return 42;
    const resource = {};
    const run = function () {
      const valid = this === resource && arguments.length === 0;
      events.push([valid ? "call" : "bad", index]);
      if (action === "throw" || action === "syncThrow") throw tokens[index];
      if (action === "reject") return Promise.reject(tokens[index]);
      if (action === "fulfill") return Promise.resolve(tokens[index]);
      // Synchronous results are discarded. A thenable makes an
      // accidental use of the result immediately visible.
      return { get then() { events.push(["then", index]); } };
    };
    Object.defineProperties(resource, {
      [Symbol.asyncDispose]: {
        get() {
          events.push([this === resource ? "async" : "bad", index]);
          if (action === "getThrow") throw tokens[index];
          if (action === "invalid") return false;
          if (action === "viaSync") return null;
          if (["syncThrow", "missing", "backupThrow", "badBackup"].includes(action)) return undefined;
          return run;
        }
      },
      [Symbol.dispose]: {
        get() {
          events.push([this === resource ? "sync" : "bad", index]);
          if (action === "backupThrow") throw tokens[index];
          if (action === "badBackup") return 0;
          if (action === "missing") return undefined;
          return run;
        }
      }
    });
    return resource;
  };

  const AsyncFunction = (async function () {}).constructor;
  const second = middle === "none" ? "" : "await using b = y;";
  const after = last === "none" ? "" : "await using c = z;";
  const exit = {normal: "", return: "return token;", throw: "throw token;"}[body];
  const f = AsyncFunction("x", "y", "z", "token", "events",
    '"use strict"; using a = x; ' + second + after +
    ' events.push(["body", 0]); ' + exit);
  function tag(e) {
    return e instanceof TypeError ? 4 : tokens.indexOf(e);
  }
  try {
    const result = await f(value(1, first), value(2, middle), value(3, last), tokens[0], events);
    return [events, result === undefined ? ["normal"] : ["return", tag(result)]];
  } catch (e) {
    const failures = [];
    let shape = true;
    let message = false;
    while (e instanceof SuppressedError) {
      if (failures.length > 12) throw new Error("unexpected error depth");
      for (const key of ["error", "suppressed"]) {
        const d = Object.getOwnPropertyDescriptor(e, key);
        if (!d || !d.writable || d.enumerable || !d.configurable) shape = false;
      }
      if (Object.getPrototypeOf(e) !== SuppressedError.prototype) shape = false;
      if (Object.hasOwn(e, "message")) message = true;
      failures.push(tag(e.error));
      e = e.suppressed;
    }
    return [events, ["throw", [...failures, tag(e)], shape, message]];
  }
}
