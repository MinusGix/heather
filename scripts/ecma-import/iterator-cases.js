// Each getter and method is observable. The first lookup of next
// installs a replacement that must never be called by the loop.
function iteratorCase([action, closing, exit, twice]) {
  const events = [];
  const errors = Object.create(null);
  function fail(name) {
    errors[name] = Symbol(name);
    throw errors[name];
  }
  function check(tag, actual, expected, args) {
    events.push(actual === expected && args.length === 0 ? tag : "Wrong");
  }
  function next() {
    check("NextCall", this, iterator, arguments);
    const first = twice && calls === 0;
    if (++calls > (twice ? 2 : 1)) fail("Unexpected");
    if (!first && action === "NextThrows") fail("ThrewNext");
    if (!first && action === "BadNext") return null;
    const result = {
      get done() {
        check("ReadDone", this, result, arguments);
        if (first) return false;
        if (action === "DoneThrows") fail("ThrewDone");
        if (action === "StopObject") {
          return { [Symbol.toPrimitive]() { events.push("Wrong"); return false; } };
        }
        return action === "StopTrue";
      },
      get value() {
        check("ReadValue", this, result, arguments);
        if (first) return true;
        if (action === "ValueThrows") fail("ThrewValue");
        return action === "YieldUndefined" ? undefined : true;
      },
    };
    return result;
  }
  function close() {
    check("ReturnCall", this, iterator, arguments);
    if (closing === "ReturnThrows") fail("ThrewReturn");
    if (closing === "ReturnUndefined") return undefined;
    if (closing === "ReturnTrue") return true;
    return {};
  }
  const iterator = {
    get next() {
      check("ReadNext", this, iterator, arguments);
      if (action === "MethodThrows") fail("ThrewMethod");
      Object.defineProperty(iterator, "next", { value() { events.push("Wrong"); fail("Unexpected"); } });
      return action === "BadMethod" ? null : next;
    },
    get return() {
      check("ReadReturn", this, iterator, arguments);
      if (closing === "NoReturn") return undefined;
      if (closing === "NullReturn") return null;
      if (closing === "LookupThrows") fail("ThrewLookup");
      if (closing === "BadReturn") return true;
      return close;
    },
  };
  const iterable = {
    [Symbol.iterator]() {
      check("Factory", this, iterable, arguments);
      if (action === "FactoryThrows") fail("ThrewFactory");
      if (action === "BadFactory") return false;
      return iterator;
    },
  };
  let calls = 0;
  function run() {
    let continued = false;
    let stopped = false;
    for (const v of iterable) {
      events.push(v === undefined ? "BodyUndefined" : v === true ? "BodyTrue" : "Wrong");
      if (twice && !continued) { continued = true; continue; }
      if (exit === "ByThrow") fail("ThrewBody");
      if (exit === "ByReturn") return "Returned";
      stopped = true;
      break;
    }
    return stopped ? "Broke" : "Ended";
  }
  try {
    return [run(), events];
  } catch (e) {
    if (e instanceof TypeError) return ["TypeFault", events];
    for (const name of Object.keys(errors)) if (errors[name] === e) return [name, events];
    throw e;
  }
}
