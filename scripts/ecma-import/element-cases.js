// Every store starts with the same String. Preserve signed zero and
// record actual bytes independently of the value we get back.
function elementCase([text, names]) {
  const little = new Uint8Array(new Uint16Array([1]).buffer)[0] === 1;
  function hex(bytes) {
    return Array.from(bytes, x => x.toString(16).padStart(2, "0")).join("");
  }
  function tag(x) {
    if (typeof x === "bigint") return String(x) + "n";
    if (typeof x !== "number") throw new Error("expected a numeric element");
    const view = new DataView(new ArrayBuffer(8));
    view.setFloat64(0, x, false);
    return hex(new Uint8Array(view.buffer));
  }

  const seen = [];
  return names.map(name => {
    const C = globalThis[name];
    if (name === "Float16Array" && C === undefined) return null;
    const a = new C(1);
    a[0] = text;
    const value = a[0];
    seen.push(value);
    const first = seen.findIndex(old => Object.is(old, value));
    const bytes = new Uint8Array(a.buffer);
    const stored = hex(little ? bytes.slice().reverse() : bytes);
    const lane = name.slice(0, -5);
    // DataView has no clamped lane. Exercise unaligned access with a
    // sentinel at either end, in both byte orders, everywhere else.
    const views = lane === "Uint8Clamped" ? [] : [false, true].map(order => {
      const buffer = new ArrayBuffer(a.byteLength + 2);
      const data = new DataView(buffer);
      new Uint8Array(buffer).fill(0xa5);
      data["set" + lane](1, text, order);
      return [hex(new Uint8Array(buffer)), tag(data["get" + lane](1, order))];
    });
    return [tag(value), stored, first, views];
  });
}
