// The numerator fits in 53 bits. Python independently checks the input
// bits with nextafter, and Heather checks the exact dyadic construction.
function mathroundCase([kind, negative, i, e, side]) {
    let magnitude;
    switch (kind) {
    case "half": {
        const k = 53 - e;
        magnitude = ((2 * i + 1) * 2 ** k + side) / 2 ** (k + 1);
        break;
    }
    case "integer": magnitude = i; break;
    case "zero": magnitude = 0; break;
    case "infinity": magnitude = Infinity; break;
    case "nan": magnitude = NaN; break;
    case "tiny": magnitude = Number.MIN_VALUE; break;
    default: throw new Error("unknown rounding case");
    }
    const x = negative ? -magnitude : magnitude;
    const bits = new DataView(new ArrayBuffer(8));
    bits.setFloat64(0, x);
    // Reading halves avoids depending on an engine's BigInt formatting.
    const word = offset => bits.getUint32(offset).toString(16).padStart(8, "0");
    const key = Number.isNaN(x) ? "NaN" : word(0) + word(4);
    const read = v => Object.is(v, -0) ? "-0" : String(v);
    const clamp = v => Uint8ClampedArray.of(v)[0];
    const up = Math.round(x);
    return [key, ...[Math.floor(x), Math.ceil(x), Math.trunc(x), up, clamp(x), clamp(up)].map(read)];
}
