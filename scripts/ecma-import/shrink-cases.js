// Use genuine arrays, holes, inherited properties, a symbol and
// noncanonical index spellings. Capture all descriptors without
// invoking accessors, including those of the surviving prefix.
function shrinkCase([base, mask, size, locked, attr, effect, invalid]) {
  const a = [];
  const proto = Object.create(Array.prototype);
  const token = Symbol("token");
  const own = Object.getOwnPropertyDescriptor;
  const raw = Object.defineProperty;
  const keys = Reflect.ownKeys;
  const snapshot = () => keys(a).map(k => [k, own(a, k)]);
  const same = (p, q) => ["value", "writable", "enumerable", "configurable", "get", "set"]
    .every(k => Object.prototype.hasOwnProperty.call(p, k) === Object.prototype.hasOwnProperty.call(q, k) && Object.is(p[k], q[k]));
  function trap() { throw new Error("array update invoked an accessor"); }

  Object.setPrototypeOf(a, proto);
  raw(proto, base + 3, { get: trap, set: trap });
  for (const k of [token, "4294967295", "01", "-0", "1e0", "other"]) {
    raw(a, k, { get: trap, enumerable: true });
  }
  for (const i of [2, 0, 3, 1]) {
    const fields = i & 1 ? { get: trap, set: trap } : { value: { i }, writable: i > 0 };
    raw(a, base + 2 * i, { ...fields, configurable: !(mask & (1 << i)), enumerable: i % 3 === 0 });
  }
  if (locked) raw(a, "length", { writable: false });
  if (effect === "closed") Object.preventExtensions(a);
  if (a.length !== base + 7) throw new Error("bad initial length");

  let calls = 0;
  let before = snapshot();
  const value = {
    valueOf() {
      ++calls;
      if (effect === "add" + calls) raw(a, base + 5, { value: token, configurable: false });
      if (effect === "lock" + calls) raw(a, "length", { writable: false });
      if (effect === "grow" + calls) a.length += 2;
      before = snapshot();
      if (calls === 1) return 2 ** 32 + size;
      return size === 0 ? -0 : size;
    },
  };
  const descriptor = { value: effect === "direct" ? size : value };
  if (attr !== null) descriptor.writable = attr;
  if (invalid) descriptor[invalid] = true;
  const success = Reflect.defineProperty(a, "length", descriptor);
  if (calls !== (effect === "direct" ? 0 : 2)) throw new Error("wrong number of length conversions");

  const header = own(a, "length");
  if (header.enumerable || header.configurable || !Object.is(header.value, a.length) ||
      Object.is(header.value, -0) || Object.getPrototypeOf(a) !== proto ||
      Object.isExtensible(a) !== (effect !== "closed")) throw new Error("unexpected array header or frame");
  const present = before.filter(([k]) => !(typeof k === "string" && /^(0|[1-9][0-9]*)$/.test(k)
    && Number(k) < 4294967295 && Number(k) >= a.length));
  const after = snapshot();
  if (after.length !== present.length || present.some(([k, d], i) =>
      after[i][0] !== k || (k !== "length" && !same(d, after[i][1])))) {
    throw new Error("unexpected property order or surviving descriptor");
  }
  return [success, header.value, header.writable];
}
