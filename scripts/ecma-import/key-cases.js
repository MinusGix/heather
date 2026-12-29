// One read consumes one instruction. No branch predicts the property name
// or a language operation's answer. Record the actual key and arguments.
"use strict";

function keyCase([request, receiver, hint, replies]) {
  const events = [], errors = [];
  const ordering = ["<", ">", "<=", ">="].includes(request);
  const symbol = Symbol("result"), distinct = Symbol("result");
  let current = "undefined", index = 0;
  const web = receiver === "all" || hint === "all";
  const trapped = () => new Proxy(Object.create(null), {
    get(target, key, receiver) { return read(key, receiver); }
  });
  const proxy = web ? document.all : trapped();
  const other = ordering ? trapped() : Object.create(null);
  // Each browser input runs in its own fresh document. Intercept the
  // lookup on the collection itself so it keeps its special internal slot.
  if (web) Object.defineProperty(proxy, Symbol.toPrimitive, {
    configurable: true,
    get() { return read(Symbol.toPrimitive, this); }
  });
  function read(key, receiver) {
    events.push(["get", tag(key), tag(receiver)]);
    const next = replies[index++];
    if (next === undefined) return undefined;
    if (next === "read-throw") throw null;
    if (next.startsWith("call-")) {
      current = next.slice(5);
      return method;
    }
    return value(next);
  }

  function value(input) {
    if (input.startsWith("s:")) return input.slice(2);
    switch (input) {
      case "proxy": case "all": return proxy;
      case "object": return other;
      case "symbol": return symbol;
      case "distinct": return distinct;
      case "zero": return 0;
      case "negzero": return -0;
      case "one": return 1;
      case "nan": return NaN;
      case "inf": return Infinity;
      case "negative-inf": return -Infinity;
      case "0n": return 0n;
      case "1n": return 1n;
      case "2n": return 2n;
      case "3n": return 3n;
      case "-1n": return -1n;
      case "16n": return 16n;
      case "undefined": return undefined;
      case "null": return null;
      case "false": return false;
      case "true": return true;
      case "empty": return "";
      case "number": case "string": case "default": case "String": return input;
      default: throw new Error("unexpected input");
    }
  }
  function tag(v) {
    if (v === proxy) return "proxy";
    if (v === other) return "object";
    if (v === symbol) return "symbol";
    if (v === Symbol.toPrimitive) return "toPrimitive";
    if (typeof v === "string") return "s:" + v;
    if (v === undefined || v === null || typeof v === "boolean") return String(v);
    throw new Error("unexpected observed value");
  }
  function method(...args) {
    events.push(["call", tag(this), args.map(tag)]);
    if (current === "throw") throw null;
    if (current === "throw-symbol") throw symbol;
    return value(current);
  }

  // Evaluating slot(...).current and getting its value are separately
  // observable. Each can throw before any conversion method runs.
  function slot(right, input) {
    events.push(["evaluate", right]);
    if (input === "fail-evaluation") throw symbol;
    return {
      get current() {
        events.push(["read", right]);
        if (input === "fail-read") throw null;
        return value(input);
      }
    };
  }
  function run() {
    switch (request) {
      case "key": return Reflect.ownKeys({ [proxy]: true })[0];
      case "text": return `${proxy}`;
      case "date": return Date.prototype[Symbol.toPrimitive].call(value(receiver), value(hint));
      case "<": return slot(false, receiver).current < slot(true, hint).current;
      case ">": return slot(false, receiver).current > slot(true, hint).current;
      case "<=": return slot(false, receiver).current <= slot(true, hint).current;
      case ">=": return slot(false, receiver).current >= slot(true, hint).current;
      case "==": return value(receiver) == value(hint);
      case "!=": return value(receiver) != value(hint);
      case "===": return value(receiver) === value(hint);
      case "!==": return value(receiver) !== value(hint);
      default: throw new Error("unexpected request");
    }
  }
  try {
    return [["ok", tag(run())], events, errors];
  } catch (error) {
    if (error === null || error === symbol) return [["throw", tag(error)], events, errors];
    if (!(error instanceof TypeError)) throw error;
    return [["throw", "error"], events, ["TypeError"]];
  }
}
