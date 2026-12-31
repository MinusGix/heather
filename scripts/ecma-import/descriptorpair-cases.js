// Ordinary objects only. The first getter can live on the prototype.
// Either both getters throw, or the first installs the second on its
// actual receiver. In both cases only the second getter can throw "c".
function descriptorpairCase([reflect, inherited, install]) {
  const target = {};
  const log = [];
  function later() {
    log.push(["c", this === desc, arguments.length]);
    throw "c";
  }
  const field = { configurable: true, enumerable: true, get: later };
  const attrs = {
    get enumerable() {
      log.push(["e", this === desc, arguments.length]);
      if (!install) throw "e";
      return Reflect.defineProperty(this, "configurable", field);
    },
  };
  const desc = inherited ? Object.create(attrs) : attrs;
  if (!install) Object.defineProperty(desc, "configurable", field);
  let result;
  try {
    const value = reflect
      ? Reflect.defineProperty(target, "x", desc)
      : Object.defineProperty(target, "x", desc);
    result = value === target ? "target" : value === true ? "yes" : "other";
  } catch (e) {
    result = e;
  }
  const d = Object.getOwnPropertyDescriptor(target, "x");
  const c = Object.getOwnPropertyDescriptor(desc, "configurable");
  const slot = !d ? null : "value" in d && d.value === undefined
    ? ["data", "undef", d.writable, d.enumerable, d.configurable] : "other";
  return [result, log, slot, !!c && c.get === later && c.set === undefined && c.enumerable && c.configurable];
}
