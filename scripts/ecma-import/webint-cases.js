"use strict";

// Both events are detached. No database is opened.
function webintCase([kind, high, low]) {
    if (kind === "flags") {
        const dict = {bubbles: !!(high & 4), cancelable: !!(high & 2), composed: !!(high & 1)};
        const flags = e => [e.bubbles, e.cancelable, e.composed];
        return [flags(new Event("x", dict)), flags(new IDBVersionChangeEvent("x", dict))];
    }
    const bits = new DataView(new ArrayBuffer(8));
    bits.setUint32(0, high);
    bits.setUint32(4, low);
    const x = bits.getFloat64(0);
    function key(n) {
        if (n === null) return null;
        bits.setFloat64(0, n);
        return [bits.getUint32(0), bits.getUint32(4)];
    }
    const input = Number.isNaN(x) ? null : key(x);
    if (kind === "number") {
        const make = n => new IDBVersionChangeEvent("x", {oldVersion: n, newVersion: n});
        const first = make(x);
        const second = make(first.oldVersion);
        return [input, key(first.oldVersion), key(first.newVersion), key(second.oldVersion), key(second.newVersion)];
    }
    if (x !== 0) throw new Error("unexpected hook input");
    const trace = [];
    const stop = {};
    let current = Symbol();
    const init = {
        get oldVersion() {
            trace.push("oldVersion");
            if (kind === "stop-old") throw stop;
            if (kind === "defaults") return undefined;
            return {
                [Symbol.toPrimitive](hint) {
                    trace.push("old:" + hint);
                    if (kind === "old-bigint") return 1n;
                    return current;
                }
            };
        },
        get newVersion() {
            trace.push("newVersion");
            if (kind === "defaults") return undefined;
            if (kind === "null") return null;
            if (kind === "stop-get") throw stop;
            return {
                [Symbol.toPrimitive](hint) {
                    trace.push("new:" + hint);
                    current = x;
                    if (kind === "stop-convert") throw stop;
                    if (kind === "new-bigint") return 1n;
                    if (kind === "new-symbol") return Symbol();
                    return x;
                }
            };
        },
        get composed() { trace.push("composed"); return true; },
        get cancelable() { trace.push("cancelable"); return false; },
        get bubbles() { trace.push("bubbles"); return true; }
    };
    try {
        new IDBVersionChangeEvent("x", init);
        return [trace, "returned"];
    } catch (e) {
        return [trace, e === stop ? "stop" : e.name];
    }
}
