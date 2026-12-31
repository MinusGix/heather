// Observe the returned object before handing it to Reflect.defineProperty.
// Install the inherited getter only for this synchronous operation. There
// must be no preexisting descriptor field on Object.prototype.
function publiclookupCase([reflect, inherited, accessor, a, b, enumerable, configurable]) {
  const key = Symbol("property");
  const source = Object.create(null);
  const target = Object.create(null);
  let called = 0;
  function get() { ++called; }
  function set() { ++called; }
  const own = accessor
    ? {get: a ? get : undefined, set: b ? set : undefined, enumerable, configurable}
    : {value: a ? key : undefined, writable: b, enumerable, configurable};
  Object.defineProperty(source, key, own);
  const proto = Object.prototype;
  const hook = accessor ? "value" : "get";
  for (const name of ["value", "writable", "get", "set", "enumerable", "configurable"]) {
    if (Reflect.has(proto, name)) throw new Error("unexpected inherited descriptor field");
  }
  const encode = x => x === undefined ? "undefined" : x === null ? "null"
    : x === key ? "symbol" : x === get ? "getter" : x === set ? "setter"
    : typeof x === "boolean" ? x : "unknown";
  function shape(d) {
    if (!d) return null;
    const data = Object.prototype.hasOwnProperty.call(d, "value");
    return data ? ["data", encode(d.value), d.writable, d.enumerable, d.configurable]
      : ["accessor", encode(d.get), encode(d.set), d.enumerable, d.configurable];
  }

  let desc, fields, result, fresh;
  const calls = [];
  const field = Object.create(null);
  field.configurable = true;
  field.get = function () {
    "use strict";
    calls.push([this === desc, arguments.length]);
    if (accessor) {
      delete this.get;
      delete this.set;
      return null;
    }
    delete this.value;
    delete this.writable;
    return undefined;
  };
  if (inherited) Object.defineProperty(proto, hook, field);
  try {
    const read = reflect ? Reflect.getOwnPropertyDescriptor : Object.getOwnPropertyDescriptor;
    desc = read(source, key);
    fresh = desc !== source && desc !== target && Object.getPrototypeOf(desc) === proto
      && Object.isExtensible(desc);
    fields = Reflect.ownKeys(desc).map(k => [k, shape(Reflect.getOwnPropertyDescriptor(desc, k))]);
    try {
      result = Reflect.defineProperty(target, key, desc);
    } catch (e) {
      if (!(e instanceof TypeError)) throw e;
      result = "TypeError";
    }
  } finally {
    if (inherited && !Reflect.deleteProperty(proto, hook)) throw new Error("failed to restore prototype");
  }
  return [fresh, fields, result, shape(Object.getOwnPropertyDescriptor(target, key)), calls, called];
}
