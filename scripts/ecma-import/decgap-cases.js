// Batch adjacent offsets. Every input still supplies both signs,
// the two decimal spellings, and the exact integers after conversion.
function decgapCase([first, last]) {
    function read(n) {
        const text = n.toString();
        const string = String(n);
        const a = Number(n);
        const b = Number(text);
        if (!Object.is(b, Number(string))) throw new Error("inconsistent parse " + text);
        return [text, string, BigInt(a).toString(), BigInt(b).toString(), a === b];
    }
    const start = 10n ** 20n;
    const out = [];
    for (let i = first; i <= last; ++i) {
        const n = start + BigInt(i);
        out.push([i, read(n), read(-n)]);
    }
    return out;
}
