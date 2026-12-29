"use strict";

// Transmit two exact unsigned words, including the sign bit of zero.
function roundCase(units) {
  const bytes = new DataView(new ArrayBuffer(8));
  bytes.setFloat64(0, Number(String.fromCharCode(...units)), false);
  return [bytes.getUint32(0, false), bytes.getUint32(4, false)];
}
