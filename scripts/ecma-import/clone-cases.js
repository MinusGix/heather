// Restore the prototype before inspecting the results or starting
// another case. Only the two calls under test see these definitions.
function cloneCase([data, accessor, value, writable, get, set, variant, inherit, shadow]) {
  const proto = Object.prototype;
  const names = ["value", "writable", "get", "set", "enumerable", "configurable"];
  const selected = [value, writable, get, set, shadow, shadow];
  const same = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]);
  const own = Object.getOwnPropertyDescriptor;
  const raw = Object.defineProperty;
  const keys = Reflect.ownKeys;
  const before = Object.create({ inherited: 1 });
  const parent = inherit ? before : null;
  let calls = 0;
  function trap() {
    ++calls;
    throw new Error("unexpected getter or setter");
  }
  for (const name of names) {
    if (own(proto, name)) throw new Error("expected a clean initial prototype");
  }
  if (data) {
    raw(before, Symbol("k"), { value: undefined, enumerable: true });
    raw(before, "__proto__", { value: {}, configurable: true });
    raw(before, "02", { value: NaN, writable: true });
    raw(before, "9", { value: -0, enumerable: true });
  }
  if (accessor) {
    raw(before, "x", { get: trap, set: trap, configurable: true });
    raw(before, Symbol("k"), { set: trap, enumerable: true });
    raw(before, "2", { get: undefined, set: undefined });
  }
  Object.preventExtensions(before);
  const list = keys(before);
  const stored = list.map(k => own(before, k));
  let dictionary, result, rejected = false;
  try {
    for (let i = 0; i < names.length; ++i) {
      if (!selected[i]) continue;
      // A null prototype keeps setup independent of earlier definitions.
      const attribute = { __proto__: null, configurable: true };
      if (i >= 4) attribute.get = trap;
      else if (variant === "setterOnly") attribute.set = trap;
      else attribute.value = variant === "callable" ? trap : variant === "number" ? 0 : undefined;
      raw(proto, names[i], attribute);
    }
    dictionary = Object.getOwnPropertyDescriptors(before);
    try {
      result = Object.create(parent, dictionary);
    } catch (error) {
      if (!(error instanceof TypeError)) throw error;
      rejected = true;
    }
  } finally {
    for (let i = names.length - 1; i >= 0; --i) {
      if (selected[i] && !Reflect.deleteProperty(proto, names[i])) throw new Error("restoration failed");
    }
  }
  if (calls) throw new Error("unexpected call");
  function check(actual, expected) {
    const fields = own(expected, "value") ? names.slice(0, 2) : names.slice(2, 4);
    fields.push("enumerable", "configurable");
    if (!same(keys(actual), fields) || !fields.every(f => Object.is(actual[f], expected[f]))) {
      throw new Error("descriptor mismatch");
    }
  }
  if (Object.getPrototypeOf(dictionary) !== proto || !Object.isExtensible(dictionary) ||
      !same(keys(dictionary), list) || !same(keys(before), list) || Object.isExtensible(before)) {
    throw new Error("unexpected source or dictionary");
  }
  const identities = new Set([before, dictionary, proto]);
  for (let i = 0; i < list.length; i++) {
    const k = list[i];
    const entry = own(dictionary, k);
    const child = entry.value;
    if (!entry.writable || !entry.enumerable || !entry.configurable ||
        Object.getPrototypeOf(child) !== proto || !Object.isExtensible(child) || identities.has(child)) {
      throw new Error("unexpected descriptor allocation");
    }
    identities.add(child);
    check(child, stored[i]);
    check(own(before, k), stored[i]);
  }
  if (!rejected) {
    if (identities.has(result) || !Object.isExtensible(result) ||
        Object.getPrototypeOf(result) !== parent || !same(keys(result), list)) {
      throw new Error("unexpected result object");
    }
    list.forEach((k, i) => check(own(result, k), stored[i]));
  }
  return rejected;
}
