// Check all three Reflect operations at the same property key. Only
// the omitted argument uses the array as its default receiver.
function reflectidCase([name, kind, other]) {
  const C = globalThis[name];
  const n = kind === "empty" ? 0 : C.BYTES_PER_ELEMENT;
  if (kind === "shared" && typeof SharedArrayBuffer === "undefined") return "no shared";
  const resizable = kind === "shrunk" || kind === "tracking";
  const b = kind === "shared" ? new SharedArrayBuffer(n) :
    resizable ? new ArrayBuffer(n, { maxByteLength: n }) : new ArrayBuffer(n);
  if (resizable && typeof b.resize !== "function") return "no resize";
  const a = kind === "tracking" ? new C(b) : new C(b, 0, n === 0 ? 0 : 1);
  const alias = new C(b);
  const proxy = Proxy.revocable(a, {});
  proxy.revoke();
  if (resizable) b.resize(0);
  if (kind === "detached") {
    if (typeof detachArrayBuffer === "function") detachArrayBuffer(b);
    else if (typeof b.transfer === "function") b.transfer();
    else if (typeof structuredClone === "function") structuredClone(b, { transfer: [b] });
    else return "no detach";
    if (b.byteLength !== 0) throw new Error("detach failed");
  }
  const choices = { omitted: a, self: a, alias, absentValue: undefined, nil: null, bool: false,
    nan: NaN, symbol: Symbol(), integer: 1n, object: {}, revoked: proxy.proxy };
  if (!Object.hasOwn(choices, other)) throw new Error("unknown receiver");
  const r = choices[other];
  const args = other === "omitted" ? [] : [r];
  const has = Reflect.has(a, "-0");
  const missing = Reflect.get(a, "-0", ...args) === undefined;
  let result;
  try {
    result = Reflect.set(a, "-0", Symbol(), ...args);
  } catch (error) {
    if (!(error instanceof TypeError)) throw error;
    result = "TypeError";
  }
  // A successful ordinary assignment may create a property. Checking
  // its Boolean result alone would hide this behavior on a fresh object.
  const created = other === "object" && Object.hasOwn(r, "-0");
  return [Object.is(a, r), has, missing, result, created];
}
