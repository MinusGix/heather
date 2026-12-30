// Read A first. A final read of B checks that the write succeeded.
// The second read is a separate, fifth event in the Heather model.
function memoryCase(x) {
  if (typeof SharedArrayBuffer !== "function") {
    throw new Error("SharedArrayBuffer is unavailable in this context");
  }
  const a = new Uint8Array(new SharedArrayBuffer(1));
  const b = new Uint8Array(new SharedArrayBuffer(1));
  b[0] = x;
  return [a[0], b[0]];
}
