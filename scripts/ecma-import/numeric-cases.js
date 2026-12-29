"use strict";

// Null requests an exhaustive sweep, returning every accepted code unit
// and both values. The other inputs are arrays of exact UTF-16 units.
function numericCase(units) {
  function parse(text) {
    const n = Number(text);
    let big;
    try { big = String(BigInt(text)); }
    catch (e) {
      if (!(e instanceof SyntaxError)) throw e;
      big = null;
    }
    return [Number.isNaN(n) ? null : Object.is(n, -0) ? "-0" : String(n), big];
  }
  if (units !== null) return parse(String.fromCharCode(...units));
  const accepted = [];
  for (let i = 0; i < 65536; i++) {
    const [number, big] = parse(String.fromCharCode(i));
    if (number !== null || big !== null) accepted.push([i, number, big]);
  }
  return accepted;
}
