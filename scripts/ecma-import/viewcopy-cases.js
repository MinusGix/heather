// The reader and writer alias bytes 1 through 8. The saved value
// comes from the real getter. Each hook checks its own receiver,
// hint and arity before changing the same buffer as the other hook.
function viewcopyCase([tag, op, route, first, second, readFlag, writeFlag]) {
  const methods = op === "copy" ? ["get", "set"] : [op];
  if (tag === "Float16" && methods.some(name => typeof DataView.prototype[name + tag] !== "function")) return "no Float16";
  if ([readFlag, writeFlag].includes("web") && (typeof document === "undefined" || !("all" in document)))
    return "no document.all";
  const resize = [first, second].some(e => e === "Shrink" || e === "Restore");
  const buffer = resize ? new ArrayBuffer(10, { maxByteLength: 12 }) : new ArrayBuffer(10);
  if (resize && typeof buffer.resize !== "function") return "no resize";
  if (resize && (!buffer.resizable || buffer.maxByteLength !== 12)) throw new Error("wrong buffer type");
  function detach() {
    if (typeof detachArrayBuffer === "function") detachArrayBuffer(buffer);
    else if (typeof buffer.transfer === "function") buffer.transfer();
    else structuredClone(buffer, { transfer: [buffer] });
  }
  if ([first, second].includes("Detach") && typeof detachArrayBuffer !== "function" &&
      typeof buffer.transfer !== "function" && typeof structuredClone !== "function") return "no detach";
  new Uint8Array(buffer).set([165, 18, 52, 86, 120, 154, 188, 222, 240, 90]);
  const reader = new DataView(buffer, 1, 8);
  const receiver = route === "brand" ? Object.create(DataView.prototype) : new DataView(buffer, 0, 9);
  const events = [];
  function object(id, edit, fail, result) {
    const obj = Object.create(null);
    obj[Symbol.toPrimitive] = function(hint) {
      "use strict";
      if (this !== obj || arguments.length !== 1 || hint !== "number")
        throw new Error("wrong receiver or arguments");
      events.push(id);
      if (edit === "Shrink" || edit === "Restore") {
        buffer.resize(0);
        if (buffer.byteLength !== 0) throw new Error("failed to shrink");
        if (edit === "Restore") buffer.resize(10);
      } else if (edit === "Detach") {
        detach();
      }
      if (fail) throw null;
      return result;
    };
    return obj;
  }
  const poison = object(6, "Keep", true);
  function args(flag) {
    if (flag === "omit") return [];
    if (flag === "undefined") return [undefined];
    if (flag === "poison") return [poison];
    if (flag === "web") return [document.all];
    return [flag];
  }
  const saved = op === "copy" ? reader["get" + tag](0, ...args(readFlag)) : tag.startsWith("Big") ? 0n : 0;
  const index = object(4, first, route === "brand" || route === "index", op === "copy" ? 1 : 9);
  const value = object(5, second, route !== "bounds" && route !== "copy", saved);
  let completion;
  try {
    const result = op === "get" ? receiver["get" + tag](index, ...args(readFlag))
      : receiver["set" + tag](index, value, ...args(writeFlag));
    completion = result === undefined ? "undefined" : "unexpected return";
  } catch (e) {
    if (e === null) completion = "null";
    else if (e instanceof TypeError) completion = "TypeError";
    else if (e instanceof RangeError) completion = "RangeError";
    else throw e;
  }
  let bytes;
  try { bytes = Array.from(new Uint8Array(buffer)); }
  catch (e) {
    if (!(e instanceof TypeError)) throw e;
    bytes = null;
  }
  return [completion, events, bytes];
}
