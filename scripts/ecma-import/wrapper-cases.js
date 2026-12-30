// The method is borrowed from the base constructor. The prototype
// returned by the new target may have no methods of its own.
function wrapperCase(test) {
    "use strict";
    const [kind, input, target] = test;
    const events = [];
    const custom = Object.create(null);
    const F = kind === "Number" ? Number : Boolean;
    const proxy = Proxy.revocable((function () {}).bind(null), {
        get(_, key, receiver) {
            if (key !== "prototype" || receiver !== proxy.proxy) throw new Error("unexpected prototype read");
            events.push("prototype");
            if (target.startsWith("revoke-")) proxy.revoke();
            if (target.endsWith("throw")) throw null;
            return target.endsWith("object") ? custom : undefined;
        }
    });

    let value;
    function deliver(tag) {
        switch (tag) {
            case "undefined": return undefined;
            case "null": return null;
            case "true": return true;
            case "false": return false;
            case "0": return 0;
            case "-0": return -0;
            case "1": return 1;
            case "NaN": return NaN;
            case "Infinity": return Infinity;
            case "-Infinity": return -Infinity;
            case "0n": return 0n;
            case "1n": return 1n;
            case "symbol": return Symbol("probe");
            case "throw": throw null;
            case "self": return value;
            case "all": return document.all;
            default: throw new Error("unknown argument");
        }
    }
    function payload(v) {
        if (typeof v === "boolean") return v;
        if (typeof v !== "number") throw new Error("unexpected payload");
        return Object.is(v, -0) ? "-0" : String(v);
    }
    if (input[0] === "direct") {
        value = deliver(input[1]);
    } else if (input[0] !== "missing") {
        value = new Proxy(Object.create(null), {
            get(_, key, receiver) {
                if (receiver !== value) throw new Error("changed proxy receiver");
                if (key === Symbol.toPrimitive) {
                    events.push("get-primitive");
                    if (input[0] === "get-error") throw null;
                    if (input[0] === "non-callable") return true;
                    if (input[0] === "ordinary") return undefined;
                    return function (...args) {
                        if (this !== value || args.length !== 1 || args[0] !== "number") throw new Error("bad exotic call");
                        events.push("call-primitive");
                        if (input[0] === "revoke") proxy.revoke();
                        return deliver(input[1]);
                    };
                }
                if (key === "toSource") {
                    events.push("get-toSource");
                    return function () {
                        events.push("call-toSource");
                        return "probe";
                    };
                }
                if (key !== "valueOf" && key !== "toString") throw new Error("unexpected method");
                events.push("get-" + key);
                return function (...args) {
                    if (this !== value || args.length) throw new Error("bad conversion call");
                    events.push("call-" + key);
                    return deliver(input[key === "valueOf" ? 1 : 2]);
                };
            }
        });
    }

    const args = input[0] === "missing" ? [] : [value];
    let result;
    try {
        switch (target) {
            case "call": result = F(...args); break;
            case "direct": result = args.length ? F(value) : F(); break;
            case "apply": result = Reflect.apply(F, undefined, args); break;
            case "new": result = args.length ? new F(value) : new F(); break;
            default: result = Reflect.construct(F, args, proxy.proxy);
        }
    } catch (error) {
        if (error === null) return ["threw", events];
        if (error instanceof TypeError) return ["type-error", events];
        throw error;
    }
    if (["call", "direct", "apply"].includes(target)) return ["value", events, payload(result)];
    const proto = Object.getPrototypeOf(result);
    const name = proto === custom ? "custom" :
        proto === Number.prototype ? "Number" :
        proto === Boolean.prototype ? "Boolean" : "unknown";
    return ["box", events, name, Object.isExtensible(result), Boolean(result),
            payload(F.prototype.valueOf.call(result))];
}
