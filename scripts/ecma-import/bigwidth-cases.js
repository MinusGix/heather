// Strings preserve the full payload, including values outside binary64.
// The two typed-array reads exercise the fixed-width 64-bit conversions.
function bigwidthCase([width, typed, source]) {
    const n = BigInt(source);
    const signed = typed ? x => BigInt64Array.of(x)[0] : x => BigInt.asIntN(width, x);
    const unsigned = typed ? x => BigUint64Array.of(x)[0] : x => BigInt.asUintN(width, x);
    const s = signed(n);
    const u = unsigned(n);
    return [String(n), String(s), String(u), String(signed(u)), String(unsigned(s))];
}
