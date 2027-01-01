// All five queries start with the same ordinary cells. Neither the trap
// nor the two possible accessor bodies can edit them. Never stringify
// a raw value (JSON alone conflates -0 and +0, NaN and null).
function ownershipCase([keyKind, open, old, action]) {
  const names = ["value", "writable", "get", "set", "enumerable", "configurable"];
  function first() { throw new Error("unexpected accessor call"); }
  function second() { throw new Error("unexpected accessor call"); }
  const atoms = new Map([
    ["undef", undefined], ["nil", null], ["pos", 0], ["neg", -0], ["nan", NaN],
    ["a", {}], ["b", {}], ["s", Symbol("x")], ["t", Symbol("x")], ["first", first], ["second", second]
  ]);
  const key = keyKind === "symbol" ? atoms.get("s") : "x";

  function value(x) {
    if (typeof x === "boolean") return x;
    if (!atoms.has(x)) throw new Error("unknown atom");
    return atoms.get(x);
  }

  function atom(x) {
    if (typeof x === "boolean") return x;
    for (const [tag, item] of atoms) if (Object.is(x, item)) return tag;
    throw new Error("unexpected returned value");
  }

  function record(fields) {
    const result = Object.create(null);
    fields.forEach((item, i) => {
      if (item !== null) result[names[i]] = value(item);
    });
    return result;
  }

  const target = Object.create(null);
  if (old !== null) Object.defineProperty(target, key, record(old));
  if (!open) Object.preventExtensions(target);

  const handler = Object.create(null);
  if (action === "NullTrap") handler.getOwnPropertyDescriptor = null;
  else if (action === "NonCallable") handler.getOwnPropertyDescriptor = atoms.get("a");
  else if (action !== "AbsentTrap") {
    const reply = Array.isArray(action) ? record(action) : action === "PrimitiveResult" ? null : undefined;
    handler.getOwnPropertyDescriptor = function () { return reply; };
  }
  const {proxy, revoke} = Proxy.revocable(target, handler);
  if (action === "Dead") revoke();

  function read(f) {
    try { return f(); }
    catch (e) {
      if (Object.getPrototypeOf(e) !== TypeError.prototype) throw e;
      return "TypeError";
    }
  }

  function display(f) {
    const d = read(f);
    if (d === "TypeError") return d;
    if (d === undefined) return "missing";
    return names.map(name => {
      const field = Object.getOwnPropertyDescriptor(d, name);
      if (field === undefined) return null;
      if ("value" in field) {
        return [atom(field.value), field.writable, field.enumerable, field.configurable];
      }
      return ["accessor", atom(field.get), atom(field.set), field.enumerable, field.configurable];
    });
  }

  return [
    read(() => Object.hasOwn(proxy, key)),
    read(() => Object.prototype.hasOwnProperty.call(proxy, key)),
    read(() => Object.prototype.propertyIsEnumerable.call(proxy, key)),
    display(() => Object.getOwnPropertyDescriptor(proxy, key)),
    display(() => Reflect.getOwnPropertyDescriptor(proxy, key))
  ];
}
