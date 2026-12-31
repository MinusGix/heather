// Only the engine constructs the view. Observe the effects of both
// conversions, then use the intrinsics on the resulting object.
function typedcreateCase([tag, kind, n, max, first, second, later]) {
  const C = globalThis[tag + "Array"];
  if (typeof C !== "function") {
    if (tag === "Float16") return "no Float16";
    throw new Error("missing constructor " + tag);
  }
  if (kind === "shared" && typeof SharedArrayBuffer === "undefined") return "no shared";
  const b = kind === "shared" ? new SharedArrayBuffer(n) :
    kind === "resize" ? new ArrayBuffer(n, { maxByteLength: max }) : new ArrayBuffer(n);
  if (kind === "resize" && typeof b.resize !== "function") return "no resize";
  if (kind === "resize" && (!b.resizable || b.maxByteLength !== max)) throw new Error("wrong buffer type");
  if ([first[0], second && second[0], later].includes("Detach") &&
      typeof detachArrayBuffer !== "function" && typeof b.transfer !== "function" &&
      typeof structuredClone !== "function") return "no detach";
  function detach() {
    if (typeof detachArrayBuffer === "function") detachArrayBuffer(b);
    else if (typeof b.transfer === "function") b.transfer();
    else structuredClone(b, { transfer: [b] });
    if (b.byteLength !== 0) throw new Error("failed to detach");
  }
  let detached = false;
  const calls = [];
  function hook(id, [edit, value]) {
    const o = Object.create(null);
    o[Symbol.toPrimitive] = function(hint) {
      "use strict";
      if (this !== o || hint !== "number" || arguments.length !== 1) throw new Error("wrong primitive call");
      calls.push(id);
      if (edit === "Detach") {
        detach();
        detached = true;
      } else if (edit === "Shrink" || edit === "Restore") {
        b.resize(0);
        if (edit === "Restore") b.resize(10);
        if (b.byteLength !== (edit === "Restore" ? 10 : 0)) throw new Error("failed to resize");
      } else if (edit !== "Keep") throw new Error("unknown edit");
      if (value === null) throw null;
      return value;
    };
    return o;
  }
  let view;
  try {
    const offset = hook(4, first);
    view = second === null ? new C(b, offset) : new C(b, offset, hook(5, second));
  } catch (e) {
    if (e !== null && !(e instanceof RangeError) && !(e instanceof TypeError)) throw e;
    return [e === null ? "null" : e.name, calls, detached ? null : b.byteLength];
  }
  const finalSize = b.byteLength;
  if (later === "Detach") detach();
  else if (later !== null) {
    b.resize(later);
    if (b.byteLength !== later) throw new Error("wrong final size");
  }
  if (view.buffer !== b || Object.getPrototypeOf(view) !== C.prototype) throw new Error("wrong buffer or prototype");
  let validates = true;
  try {
    const iterator = view.values();
    if (typeof iterator.next !== "function") throw new Error("no iterator");
  } catch (e) {
    if (!(e instanceof TypeError)) throw e;
    validates = false;
  }
  return [[view.length, view.byteLength, view.byteOffset, validates], calls, finalSize];
}
