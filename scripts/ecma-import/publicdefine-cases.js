// Drive an extensible proxy by a sequence of responses. The key names
// and receiver checks in the log come from the engine, not that sequence.
function publicdefineCase([reflect, open, answers]) {
  const values = {
    undef: undefined, null: null, yes: true, no: false,
    object: {}, getter() {}, setter() {}, symbol: Symbol(),
  };
  function encode(v) {
    for (const name of Object.keys(values)) if (Object.is(v, values[name])) return name;
    throw new Error("unexpected descriptor value");
  }
  const target = Object.create(null);
  if (!open) Object.preventExtensions(target);
  const key = Symbol();
  const log = [];
  let i = 0;
  const attributes = new Proxy(Object.create(null), {
    has(_, k) {
      log.push(["has", k]);
      if (answers[i] === "hasError") {
        i++;
        throw null;
      }
      if (i === answers.length) return false;
      if (answers[i] !== "skip") return true;
      i++;
      return false;
    },
    get(_, k, receiver) {
      log.push(["get", k, receiver === attributes]);
      const value = answers[i++];
      if (value === "getError") throw false;
      return values[value];
    },
  });

  let result;
  try {
    const value = reflect
      ? Reflect.defineProperty(target, key, attributes)
      : Object.defineProperty(target, key, attributes);
    result = value === target ? "target" : value === true ? "yes" : value === false ? "no" : "other";
  } catch (e) {
    result = e === null ? "hasError" : e === false ? "getError" : e instanceof TypeError ? "type" : "other";
  }
  const d = Object.getOwnPropertyDescriptor(target, key);
  const slot = !d ? null : "value" in d
    ? ["data", encode(d.value), d.writable, d.enumerable, d.configurable]
    : ["accessor", encode(d.get), encode(d.set), d.enumerable, d.configurable];
  return [result, slot, log];
}
