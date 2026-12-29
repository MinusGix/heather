// One read consumes one instruction. No branch predicts the property name
// or a language operation's answer. Record the actual key and arguments.
"use strict";

function keyCase([request, receiver, hint, replies]) {
  const events = [], errors = [];
  const other = Object.create(null), symbol = Symbol("result");
  let current = "undefined", index = 0;
  const proxy = new Proxy(Object.create(null), {
    get(target, key, receiver) {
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
  });

  function value(input) {
    switch (input) {
      case "proxy": return proxy;
      case "object": return other;
      case "symbol": return symbol;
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

  function run() {
    switch (request) {
      case "key": return Reflect.ownKeys({ [proxy]: true })[0];
      case "text": return `${proxy}`;
      case "date": return Date.prototype[Symbol.toPrimitive].call(value(receiver), value(hint));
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
