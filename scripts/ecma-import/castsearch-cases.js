// Search the binary64 encodings between two successive binary16
// magnitudes. Each search uses only the observed side of the gap.
// Neither the location of the midpoint nor an error bound is supplied.
function castsearchCase([exponent, sign]) {
  if (typeof Math.f16round !== "function") return null;
  const view = new DataView(new ArrayBuffer(8));
  function bits(x) {
    view.setFloat64(0, x);
    return view.getBigUint64(0);
  }
  function value(i) {
    view.setBigUint64(0, i);
    return view.getFloat64(0);
  }

  const results = [];
  const step = 2 ** (Math.max(1, exponent) - 25);
  for (let i = 0; i < 1024; ++i) {
    const low = (exponent === 0 ? i : 1024 + i) * step;
    const top = low + step;
    const high = top === 65536 ? Infinity : top;
    function first(viaSingle) {
      function crosses(index) {
        const x = sign * value(index);
        const y = Math.f16round(viaSingle ? Math.fround(x) : x);
        if (Object.is(y, sign * high)) return true;
        if (Object.is(y, sign * low)) return false;
        throw new Error("Unexpected result at " + x);
      }
      let a = bits(low), b = bits(top);
      if (crosses(a) || !crosses(b)) throw new Error("Invalid endpoints");
      while (a + 1n < b) {
        const c = (a + b) >> 1n;
        if (crosses(c)) b = c;
        else a = c;
      }
      return b.toString(16).padStart(16, "0");
    }
    results.push([first(false), first(true)]);
  }
  return results;
}
