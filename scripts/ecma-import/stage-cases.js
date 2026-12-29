"use strict";

// Execute genuine class initializers and proxy traps. The same script
// runs on both sides of a proposal, with no flags to emulate an engine.
function stageCase([handlerKind, open, action, effect]) {
  const target = {};
  if (!open) Object.preventExtensions(target);
  const events = [];
  let revoked = false;

  function revoke() {
    pair.revoke();
    revoked = true;
  }

  function tag(o) {
    if (o === target) return "target";
    if (o === pair.proxy) return "proxy";
    if (o === handler) return "handler";
    if (typeof o === "boolean") return o;
    throw new Error("Unexpected object or argument");
  }

  function trap(...args) {
    events.push(["Trap", tag(this), args.map(tag)]);
    switch (handlerKind) {
      case "CallThrows": throw null;
      case "AlwaysTrue": return true;
      case "AlwaysFalse": return false;
      case "Truthy": return target;
      case "Falsy": return null;
      case "CloseTrue": Object.preventExtensions(target); return true;
      case "CloseFalse": Object.preventExtensions(target); return false;
      case "RevokeCall": revoke(); break;
    }
    return Object.isExtensible(target);
  }

  const handler = new Proxy({}, {
    get(_, key, receiver) {
      events.push(["Lookup", key, tag(receiver)]);
      switch (handlerKind) {
        case "GetThrows": throw null;
        case "Missing": return undefined;
        case "NullTrap": return null;
        case "NotCallable": return true;
        case "RevokeGet": revoke(); break;
      }
      return trap;
    },
  });
  const pair = Proxy.revocable(target, handler);
  if (handlerKind === "AlreadyRevoked") revoke();
  const obj = handlerKind === "Plain" ? target : pair.proxy;

  function init(index, receiver) {
    events.push(["Init", index, tag(receiver)]);
    const when = index === 0 ? "First" : "Second";
    if (effect === "Close" + when) Object.preventExtensions(target);
    if (effect === "Fail" + when) throw null;
    return receiver;
  }

  class Give { constructor() { return obj; } }
  class Methods extends Give {
    #m() {}
    get #g() {}
    static snapshot(o) { return [#m in o, #g in o, false, false]; }
  }
  class Fields extends Give {
    #x = init(0, this);
    #y = init(1, this);
    static snapshot(o) { return [false, false, #x in o, #y in o]; }
  }
  class Both extends Give {
    #x = init(0, this);
    #m() {}
    #y = init(1, this);
    get #g() {}
    static snapshot(o) { return [#m in o, #g in o, #x in o, #y in o]; }
  }
  class Uninitialized extends Give {
    #x;
    static snapshot(o) { return [false, false, #x in o, false]; }
  }
  const Stamp = { Methods, Fields, Both, Uninitialized }[action];
  function one() {
    if (action === "AskObject") return Object.isExtensible(obj);
    if (action === "AskReflect") return Reflect.isExtensible(obj);
    return new Stamp();
  }
  let result;
  try {
    if (effect === "Twice") { one(); events.push(["Again"]); }
    result = tag(one());
  } catch (e) {
    if (e === null) result = null;
    else if (e instanceof TypeError) result = "TypeError";
    else throw e;
  }
  const names = Stamp ? Stamp.snapshot(obj) : [false, false, false, false];
  return [result, events, Object.isExtensible(target), revoked, names];
}
