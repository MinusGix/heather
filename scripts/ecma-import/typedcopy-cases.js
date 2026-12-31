// Two own properties on one TypedArray, starting with identical descriptors.
function typedcopyCase([name, kind, fill]) {
  const C = globalThis[name];
  if (name === "Float16Array" && typeof C === "undefined") return "no Float16";
  const width = C.BYTES_PER_ELEMENT;
  const size = kind === "tracking" ? 3 * width - 1 : 2 * width;
  const b = kind === "fixed" ? new ArrayBuffer(size) : new ArrayBuffer(size, { maxByteLength: 3 * width });
  if (kind !== "fixed" && typeof b.resize !== "function") return "no resize";
  const a = kind === "tracking" ? new C(b, width) : new C(b, width, 1);
  if (kind === "revived") {
    b.resize(0);
    b.resize(size);
  }
  new Uint8Array(b).fill(fill);
  const other = Symbol();
  const first = Object.getOwnPropertyDescriptor(a, "0");
  // In particular, all-one bits produce NaN at every floating-point width.
  if (fill === 255 && name.startsWith("Float") && !Number.isNaN(first.value)) throw new Error("expected NaN");
  Object.defineProperty(a, other, first);
  const copy = Object.getOwnPropertyDescriptor(a, other);
  const x = Reflect.deleteProperty(a, "0");
  const y = Reflect.deleteProperty(a, other);
  const left = Object.getOwnPropertyDescriptor(a, "0");
  const right = Object.getOwnPropertyDescriptor(a, other);
  const flags = d => !!d && d.writable === true && d.enumerable === true && d.configurable === true;
  const same = d => !!d && Object.is(d.value, first.value);
  return [flags(first), flags(copy), same(copy), x, y, flags(left) && same(left), right === undefined];
}
