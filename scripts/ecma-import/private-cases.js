"use strict";

// Each input creates fresh lexical names. Even the proxy tests use the
// objects themselves as receivers. No call passes through the handler
// unless a public internal method is actually invoked.
function privateCase([site, seed, kind, op, effect, previous]) {
  const events = [];
  const old = previous === "undefined" ? undefined : previous;
  const replacement = Symbol("replacement"), token = Symbol("public");
  const wrapped = site.startsWith("Wrapped");
  const browser = site.startsWith("Browser");
  function platform() {
    switch (site.slice(7)) {
      case "Window": return window;
      case "Location": return window.location;
      case "Document": return document;
      case "All": return document.all;
      case "Element": return document.createElement("div");
      default: throw new Error("Unknown platform object " + site);
    }
  }
  const origin = wrapped ? platform() : {};
  let self = browser ? platform() : {};
  if (site === "Inheriting") self = Object.create(origin);
  if (site === "Frozen") Object.freeze(self);
  if (site === "Proxied" || site === "Revoked" || wrapped) {
    const trap = () => { events.push("Trap"); throw null; };
    const pair = Proxy.revocable(origin, {
      get: trap, set: trap, has: trap, defineProperty: trap, getOwnPropertyDescriptor: trap,
      getPrototypeOf: trap, isExtensible: trap, ownKeys: trap, deleteProperty: trap,
    });
    self = pair.proxy;
    if (site === "Revoked") pair.revoke();
  }

  function receiver(obj) {
    if (obj === self) return "self";
    if (obj === origin) return "origin";
    return "other";
  }
  let reenter = effect === "Reenter";
  function init(obj) {
    events.push(["Init", receiver(obj)]);
    if (effect === "FailInit") throw null;
    if (reenter) {
      reenter = false;
      new Stamp(obj);
    }
    return old;
  }
  function getter(obj, args) {
    events.push(["Getter", receiver(obj), Array.from(args, encode)]);
    if (effect === "FailGet") throw null;
    return old;
  }
  function setter(obj, args) {
    events.push(["Setter", receiver(obj), Array.from(args, encode)]);
    if (effect === "FailSet") throw null;
    return false;
  }
  function base() {
    events.push("Base");
    if (effect === "FailBase") throw null;
    return site === "NullBase" ? null : self;
  }
  function right() {
    events.push("Right");
    if (effect === "InstallRight" || effect === "InstallAndThrow") new Stamp(self);
    if (effect === "FailRight" || effect === "InstallAndThrow") throw null;
    return replacement;
  }

  const get = "get #x() { return getter(this, arguments); }";
  const set = "set #x(v) { return setter(this, arguments); }";
  const field = "#x = init(this);";
  const declarations = {
    Field: field, EmptyField: "#x;", Method: "#x() {}",
    GetterOnly: get, SetterOnly: set, Pair: get + set,
    Mixed: field + " #m() {} static method(o) { return #m in o; }",
    PublicFirst: "[token]; " + field,
    PrivateFirst: field + " [token];",
  };
  class Base { constructor(obj) { return obj; } }
  class Outer extends Base {
    #x;
    static has(obj) { return #x in obj; }
    static inner() {
      // Use the same source expressions for every declaration. Only a
      // fixed class body from the table above is spliced into this scope.
      return eval(`(class extends Base {
        ${declarations[kind]}
        static has(o) { return #x in o; }
        static read(o) { return o.#x; }
        static run() {
          switch (op) {
            case "Install": return new Stamp(self);
            case "Check": return #x in base();
            case "Read": return base().#x;
            case "=": return base().#x = right();
            case "&&=": return base().#x &&= right();
            case "||=": return base().#x ||= right();
            case "??=": return base().#x ??= right();
            default: throw new Error("Unknown operation " + op);
          }
        }
      })`);
    }
  }
  const Stamp = Outer.inner();
  const method = kind === "Method" ? Stamp.read(new Stamp({})) : null;
  function encode(v) {
    if (v === undefined) return "undefined";
    if (v === replacement) return "replacement";
    if (v === self) return "self";
    if (v === origin) return "origin";
    if (method !== null && v === method) return "method";
    if (v === null || typeof v === "boolean") return v;
    throw new Error("Unexpected private access value");
  }

  let result;
  try {
    if (seed === "OuterOnly" || seed === "BothNames") new Outer(self);
    if (seed === "OnSelf" || seed === "BothNames") new Stamp(self);
    if (seed === "OnOrigin") new Stamp(origin);
    result = ["Ok", encode(Stamp.run())];
  } catch (e) {
    if (e !== null && !(e instanceof TypeError)) throw e;
    result = ["Err", e === null ? null : "TypeError"];
  }
  function slot(o) {
    if (!Stamp.has(o)) return "Absent";
    return ["Field", "EmptyField", "Mixed", "PrivateFirst", "PublicFirst"].includes(kind)
      ? ["Stored", encode(Stamp.read(o))] : "Present";
  }
  const hasPublic = (kind === "PublicFirst" || kind === "PrivateFirst") && Object.hasOwn(self, token);
  return [result, events, slot(self), slot(origin), Outer.has(self), kind === "Mixed" && Stamp.method(self), hasPublic];
}
