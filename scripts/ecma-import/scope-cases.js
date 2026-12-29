// A strict function is allowed to close over an outer sloppy with
// statement. Only the proxy cases log the internal methods for x.
function scopeCase([op, scene, old, strict, proxy]) {
  const events = [], errors = [];
  const replacement = Symbol();
  const outer = Object.create(null), raw = Object.create(null);
  let hidden = ["Hidden", "RevealNext", "RevealRight"].includes(scene);
  outer.x = old;
  if (scene !== "Missing" && scene !== "AddRight") raw.x = old;
  if (scene === "Locked") Object.defineProperty(raw, "x", {configurable: false});
  const mask = {
    get x() {
      events.push(["marker", tag(this)]);
      if (scene === "FailMarker") throw null;
      if (scene === "EraseAtMarker") delete raw.x;
      const answer = hidden;
      if (scene === "HideNext") hidden = true;
      if (scene === "RevealNext") hidden = false;
      return answer;
    }
  };
  Object.defineProperty(raw, Symbol.unscopables, {
    get() {
      events.push(["table", tag(this)]);
      if (scene === "FailTable") throw null;
      if (scene === "EraseAtTable") delete raw.x;
      return scene === "PrimitiveMask" ? true : mask;
    },
    configurable: true
  });
  const inner = proxy ? new Proxy(raw, {
    has(t, name) {
      if (name === "x") events.push("has");
      return Reflect.has(t, name);
    },
    get(t, name, receiver) {
      if (name === "x") events.push(["get", tag(receiver)]);
      return Reflect.get(t, name, receiver);
    },
    set(t, name, value, receiver) {
      if (name === "x") events.push(["set", tag(receiver), tag(value)]);
      return Reflect.set(t, name, value, receiver);
    },
    deleteProperty(t, name) {
      if (name === "x") events.push("delete");
      return Reflect.deleteProperty(t, name);
    }
  }) : raw;
  function tag(v) {
    if (v === outer) return "outer";
    if (v === inner) return "inner";
    if (v === mask) return "mask";
    if (v === raw) return "target";
    if (v === replacement) return "replacement";
    if (v === undefined) return "undefined";
    if (v === null || typeof v === "boolean") return v;
    throw new Error("unexpected scope value");
  }
  function right() {
    events.push("right");
    switch (scene) {
      case "FailRight": throw null;
      case "EraseRight": delete raw.x; break;
      case "AddRight": raw.x = false; break;
      case "HideRight": hidden = true; break;
      case "RevealRight": hidden = false; break;
      case "FreezeRight": Object.defineProperty(raw, "x", {writable: false}); break;
      case "ClosedRight": delete raw.x; Object.preventExtensions(raw); break;
    }
    return replacement;
  }
  function descriptor(obj) {
    const d = Object.getOwnPropertyDescriptor(obj, "x");
    if (!d) return null;
    if (!("value" in d)) throw new Error("expected a data descriptor");
    return ["data", tag(d.value), d.writable, d.enumerable, d.configurable];
  }
  const expr = op === "read" ? "x" : op === "delete" ? "delete x"
    : op.endsWith("=") ? "x " + op + " rhs()" : "x " + op + " (x = rhs())";
  const mode = strict ? '"use strict";' : "";
  const run = Function("outer", "inner", `with (outer) { with (inner) {
    return function(rhs) { ${mode} return ${expr}; };
  } }`)(outer, inner);
  let answer;
  try {
    answer = ["ok", tag(run(right))];
  } catch (e) {
    if (e === null) answer = ["throw", null];
    else if (e instanceof TypeError || e instanceof ReferenceError) {
      errors.push(e.name);
      answer = ["throw", "error"];
    } else throw e;
  }
  return [answer, events, errors, descriptor(raw), descriptor(outer), hidden, Object.isExtensible(raw)];
}
