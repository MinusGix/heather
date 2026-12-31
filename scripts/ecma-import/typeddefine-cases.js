// Each definition receives the same descriptor object. Its value has
// a conversion hook which invalidates element 0 and optionally throws.
function typeddefineCase([name, kind, abrupt]) {
  const C = globalThis[name];
  if (name === "Float16Array" && typeof C === "undefined") return "no Float16";
  const width = C.BYTES_PER_ELEMENT;
  const size = kind === "tracking" ? 3 * width - 1 : 2 * width;
  const resize = kind === "fixed" || kind === "tracking";
  const b = resize ? new ArrayBuffer(size, { maxByteLength: 3 * width }) : new ArrayBuffer(size);
  if (kind === "detach" && typeof detachArrayBuffer !== "function" &&
      typeof b.transfer !== "function" && typeof structuredClone !== "function") return "no detach";
  if (resize && typeof b.resize !== "function") return "no resize";
  const a = kind === "tracking" ? new C(b, width) : new C(b, width, 1);
  const calls = [];
  const value = {
    [Symbol.toPrimitive](...args) {
      calls.push(this === value && args.length === 1 && args[0] === "number");
      if (resize) b.resize(0);
      else if (typeof detachArrayBuffer === "function") detachArrayBuffer(b);
      else if (typeof b.transfer === "function") b.transfer();
      else if (typeof structuredClone === "function") structuredClone(b, { transfer: [b] });
      if (abrupt) throw null;
      return false;
    }
  };
  const edits = {
    EmptyEdit: {},
    SameFlags: { writable: true, enumerable: true, configurable: true },
    LockConfigurable: { configurable: false, value },
    LockEnumerable: { enumerable: false, value },
    LockWritable: { writable: false, value },
    ClearGetter: { get: undefined },
    ClearSetter: { set: undefined }
  };
  const desc = edits[kind] || { value };
  function attempt() {
    try {
      return Reflect.defineProperty(a, "0", desc);
    } catch (e) {
      if (e === null) return "null";
      return "other";
    }
  }
  const first = attempt();
  const second = attempt();
  return [first, second, calls.length, calls.every(Boolean), Reflect.has(a, "0")];
}
