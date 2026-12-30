// Two independent hooks. A marker distinguishes a failing property read
// from a failing call. Neither uses an engine's error message.
function bigentryCase([operation, bits, value]) {
    const events = [];
    const marker = Symbol();
    const values = {
        undefined, null: null, true: true, false: false, "0": 0, "-0": -0,
        "-1": -1, "-0.5": -0.5, "0.5": 0.5, "1.5": 1.5, "-1.5": -1.5,
        max: Number.MAX_SAFE_INTEGER, past: 2 ** 53,
        "1": 1, NaN, Infinity, "-Infinity": -Infinity, symbol: marker,
        "0n": 0n, "1n": 1n, "-1n": -1n, "2n": 2n, "-3n": -3n
    };
    function scalar(tag) {
        if (tag.startsWith("str:")) return tag.slice(4);
        if (!Object.prototype.hasOwnProperty.call(values, tag)) throw new Error("unknown scalar");
        return values[tag];
    }
    function argument(which, [kind, tag]) {
        if (kind === "direct") return scalar(tag);
        const object = {};
        Object.defineProperty(object, Symbol.toPrimitive, {
            get() {
                events.push(this === object ? "get-" + which : "invalid");
                if (kind === "get") throw null;
                if (kind === "bad") return false;
                return function (...args) {
                    const valid = this === object && args.length === 1 && args[0] === "number";
                    events.push(valid ? "run-" + which : "invalid");
                    if (kind === "call") throw marker;
                    if (kind === "self") return this;
                    if (kind !== "return") throw new Error("unknown hook");
                    return scalar(tag);
                };
            }
        });
        return object;
    }
    const w = argument("bits", bits);
    const v = argument("value", value);
    let result;
    try {
        switch (operation) {
            case "builtin": result = BigInt(v); break;
            case "construct": result = Reflect.construct(BigInt, [v]); break;
            case "signed": result = BigInt.asIntN(w, v); break;
            case "unsigned": result = BigInt.asUintN(w, v); break;
            case "int64": result = BigInt64Array.of(v)[0]; break;
            case "uint64": result = BigUint64Array.of(v)[0]; break;
            default: throw new Error("unknown operation");
        }
    } catch (e) {
        if (e === null) return ["get", events];
        if (e === marker) return ["call", events];
        for (const type of [TypeError, RangeError, SyntaxError]) {
            if (e instanceof type) return [type.name, events];
        }
        throw e;
    }
    if (typeof result !== "bigint") throw new Error("not a BigInt");
    return [String(result), events];
}
