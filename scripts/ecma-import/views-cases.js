// Construct valid views first. Empty views at the end and views whose
// buffer shrinks below the offset differ by only one byte.
function viewsCase([storage, offset, length, edits, receiver]) {
  const shared = storage === "shared" || storage === "growable";
  if (shared && typeof SharedArrayBuffer !== "function") return "no shared";
  const Buffer = shared ? SharedArrayBuffer : ArrayBuffer;
  const variable = storage === "resizable" || storage === "growable";
  const buffer = variable ? new Buffer(3, { maxByteLength: 8 }) : new Buffer(3);
  if (variable && typeof buffer[shared ? "grow" : "resize"] !== "function")
    return shared ? "no grow" : "no resize";
  const view = length === null ? new DataView(buffer, offset) : new DataView(buffer, offset, length);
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
    receiver === "fake" ? Object.create(DataView.prototype) : null;
  return ["buffer", "byteLength", "byteOffset"].map(key => {
    const get = Object.getOwnPropertyDescriptor(DataView.prototype, key).get;
    try {
      const value = get.call(obj);
      if (key === "buffer") return value === buffer ? "same" : "other";
      return Object.is(value, -0) ? "-0" : value;
    } catch (e) {
      if (!(e instanceof TypeError)) throw e;
      return "TypeError";
    }
  });
}
