// Record which side of each binary16 gap the actual Math results
// land on. Send the decisions to the driver in probe order. Each
// fixture covers one exponent field, fraction fields 0 through 1023.
function castCase([exponent, sign, offsets]) {
  const result = [];
  const half = typeof Math.f16round === "function";
  const a = typeof Float16Array === "function" ? new Float16Array(1) : null;
  const b = new Float32Array(1);
  const step = 2 ** (Math.max(1, exponent) - 25);
  for (let i = 0; i < 1024; ++i) {
    const k = exponent * 1024 + i;
    const low = (exponent === 0 ? i : 1024 + i) * step;
    const high = k === 31743 ? Infinity : low + step;
    const center = low + step / 2;
    // Count bits in the odd numerator to handle the subnormal gaps.
    const exp = exponent === 0 ? 31 - Math.clz32(2 * i + 1) - 25 : exponent - 15;
    const right = 2 ** (exp - 52);
    const left = k === 0 ? right / 2 : right;
    const before = center - left * (2 ** 29);
    const after = center + right * (2 ** 29);
    let singles = 0, direct = 0, twice = 0;
    for (const offset of offsets) {
      const x = sign * (center + offset * (offset < 0 ? left : right));
      const y = Math.fround(x);
      b[0] = x;
      if (!Object.is(y, b[0])) throw new Error("Math.fround disagrees with Float32Array at " + x);
      const single = y * sign;
      const code = single === before ? 0 : single === center ? 1 : single === after ? 2 : 3;
      singles = 4 * singles + code;
      if (half) {
        const f = Math.f16round(x);
        const g = Math.f16round(y);
        if (a) {
          a[0] = x;
          if (!Object.is(a[0], f)) throw new Error("Float16Array disagrees at " + x);
          a[0] = y;
          if (!Object.is(a[0], g)) throw new Error("Float16Array disagrees at " + y);
        }
        const pick = z => Object.is(z, sign * low) ? 0 : Object.is(z, sign * high) ? 1 : 2;
        direct = 4 * direct + pick(f);
        twice = 4 * twice + pick(g);
      }
    }
    result.push(half ? [singles, direct, twice] : [singles]);
  }
  return [half, !!a, result];
}
