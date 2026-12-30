// Compare the two reads of every 16-bit word. For the floating-point
// lane record all NaN encodings emitted on writeback. Different inputs
// can be distinguishable to the implementation even when Object.is agrees.
function endianCase(start) {
  const src = new DataView(new ArrayBuffer(4));
  const dst = new DataView(new ArrayBuffer(4));
  const have = typeof src.getFloat16 === "function" && typeof dst.setFloat16 === "function";
  const signed = [], unsigned = [], half = [], nans = [];
  dst.setUint8(0, 0x55);
  dst.setUint8(3, 0xaa);
  for (let i = start; i < start + 4096; ++i) {
    src.setUint16(1, i, true);
    const a = src.getInt16(1, true);
    const b = src.getUint16(1, true);
    if (Object.is(a, src.getInt16(1, false))) signed.push(i);
    if (Object.is(b, src.getUint16(1, false))) unsigned.push(i);
    dst.setInt16(1, a, true);
    if (dst.getUint16(1, true) !== i || b !== i) throw new Error("integer readback " + i);
    if (!have) continue;
    const x = src.getFloat16(1, true);
    if (Object.is(x, src.getFloat16(1, false))) half.push(i);
    dst.setFloat16(1, x, true);
    const result = dst.getUint16(1, true);
    if (Number.isNaN(x)) nans.push([i, result]);
    else if (result !== i) throw new Error("binary16 readback " + i);
  }
  if (dst.getUint8(0) !== 0x55 || dst.getUint8(3) !== 0xaa) throw new Error("neighbour overwritten");
  return [signed, unsigned, have ? half : null, have ? nans : null];
}