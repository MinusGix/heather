// Each pair of BigInts is one whole word modulus apart. Only the
// second is too large for its residue to occur as a Number.
function numberwordCase([width, first, next]) {
    const x = BigInt(first), y = BigInt(next);
    const a = Number(x), b = Number(y);
    const s = BigInt.asIntN(width, y), u = BigInt.asUintN(width, y);
    const signed = {8: Int8Array, 16: Int16Array, 32: Int32Array}[width];
    const unsigned = {8: Uint8Array, 16: Uint16Array, 32: Uint32Array}[width];
    const view = new DataView(new ArrayBuffer(4));
    function store(kind, n) {
        view["set" + kind + width](0, n);
        return view["get" + kind + width](0);
    }
    const exact = n => Object.is(n, -0) ? "-0" : String(n);
    function read(pair) {
        const [i, j] = pair(a);
        const [k, l] = pair(b);
        return [exact(i), exact(j), exact(k) === String(s), exact(l) === String(u)];
    }
    return [width, String(x), String(y), String(s), String(u),
        ...read(n => [new signed([n])[0], new unsigned([n])[0]]),
        ...read(n => [store("Int", n), store("Uint", n)])];
}
