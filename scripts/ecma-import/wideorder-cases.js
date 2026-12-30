// One check of each predicted binary32 word. For binary64, one
// non-palindrome per possible leading half of a NaN and one palindrome
// per sign and exponent. Each gets a different-reading control.
function wideorderCase([bits, first, last]) {
  const view = new DataView(new ArrayBuffer(bits / 8 + 2));
  const single = bits === 32;
  const set = single ? "setUint16" : "setUint32";
  const floating = single ? "getFloat32" : "getFloat64";
  const signed = single ? "getInt32" : "getBigInt64";
  const unsigned = single ? "getUint32" : "getBigUint64";
  const right = 1 + bits / 16;
  let equal = 0, different = 0, palindromes = 0, nans = 0;
  function read(a, b, want) {
    view[set](1, a, false);
    view[set](right, b, true);
    const x = view[floating](1, false);
    const y = view[floating](1, true);
    if (Object.is(x, y) !== want ||
        (view[signed](1, true) === view[signed](1, false)) !== (a === b) ||
        (view[unsigned](1, true) === view[unsigned](1, false)) !== (a === b)) {
      throw new Error("unexpected " + bits + "-bit decision for " + a + " / " + b);
    }
    if (want) {
      ++equal;
      if (a === b) ++palindromes;
      if (Number.isNaN(x) && Number.isNaN(y)) ++nans;
    } else {
      ++different;
    }
  }
  function check(a, b) {
    read(a, b, true);
    // The new right half cannot start a NaN and is distinct from a.
    read(a, a === 0 ? 1 : 0, false);
  }
  function prefix(i) {
    if (single) return (i < 128 ? 0x7f80 : 0xff00) + i;
    return (i < 2 ** 20 ? 0x7ff00000 : 0xffe00000) + i;
  }
  for (let i = first; i < last; ++i) {
    if (single) {
      if (i < 65536) check(i, i);
      else {
        const r = Math.floor((i - 65536) / 255);
        const c = (i - 65536) % 255;
        check(prefix(r), prefix(c < r ? c : c + 1));
      }
    } else {
      check(prefix(i), prefix(i ^ 1));
      if (i < 4096) check(i * 2 ** 20, i * 2 ** 20);
    }
  }
  return [equal, different, palindromes, nans];
}