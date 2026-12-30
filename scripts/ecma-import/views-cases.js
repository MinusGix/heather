// Construct valid views first. Empty views at the end and views whose
// buffer shrinks below the offset differ by only one byte.
function viewsCase([storage, offset, length, edits, receiver, type]) {
  const C = type ? globalThis[type] : DataView;
  if (type === "Float16Array" && typeof C !== "function") return "no Float16";
  const initial = type ? 3 * C.BYTES_PER_ELEMENT : 3;
  const shared = storage === "shared" || storage === "growable";
  if (shared && typeof SharedArrayBuffer !== "function") return "no shared";
  const Buffer = shared ? SharedArrayBuffer : ArrayBuffer;
  const variable = storage === "resizable" || storage === "growable";
  const buffer = variable ? new Buffer(initial, { maxByteLength: type ? 64 : 8 }) : new Buffer(initial);
  if (variable && typeof buffer[shared ? "grow" : "resize"] !== "function")
    return shared ? "no grow" : "no resize";
  const view = length === null ? new C(buffer, offset) : new C(buffer, offset, length);
  const data = receiver === "data" ? new DataView(buffer, offset) : null;
  for (const size of edits) {
    if (size === null) {
      if (typeof detachArrayBuffer === "function") detachArrayBuffer(buffer);
      else if (typeof buffer.transfer === "function") buffer.transfer();
      else if (typeof structuredClone === "function") structuredClone(buffer, { transfer: [buffer] });
      else return "no detach";
      let detached = false;
      try { new DataView(buffer); } catch (e) { detached = e instanceof TypeError; }
      if (!detached) throw new Error("failed to detach the buffer");
    } else {
      if (shared) buffer.grow(size);
      else buffer.resize(size);
      if (buffer.byteLength !== size) throw new Error("incorrect buffer length after resize");
    }
  }
  const obj = receiver === "view" ? view : receiver === "proxy" ? new Proxy(view, {}) :
    receiver === "fake" ? Object.create(C.prototype) : receiver === "data" ? data :
    receiver === "buffer" ? buffer : null;
  function read(proto, key, x) {
    const get = Object.getOwnPropertyDescriptor(proto, key).get;
    try {
      const value = get.call(x);
      if (key === "buffer") return value === buffer ? "same" : "other";
      return Object.is(value, -0) ? "-0" : value;
    } catch (e) {
      if (!(e instanceof TypeError)) throw e;
      return "TypeError";
    }
  }
  if (!type) return ["buffer", "byteLength", "byteOffset"].map(key => read(DataView.prototype, key, obj));
  const proto = Object.getPrototypeOf(C.prototype);
  return [ArrayBuffer.isView(obj), ...["buffer", "length", "byteLength", "byteOffset"].map(key => read(proto, key, obj)),
    read(Buffer.prototype, "byteLength", buffer), read(Buffer.prototype, "byteLength", obj)];
}
