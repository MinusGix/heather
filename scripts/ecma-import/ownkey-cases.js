// The keys a and symbol 0 are on the target. Symbols 0 and 1 have
// identical descriptions but distinct identities. No events outside
// this realm are observed.
function ownkeyCase([mode, open, fixed, fixedSymbol, stage, edit, items]) {
  const s = Symbol("k"), extra = Symbol("k"), sentinel = {}, wrong = {}, invalid = {};
  const values = { a: "a", b: "b", s, extra, bad: invalid, nil: null };
  function key(k) {
    if (k === s) return "s";
    if (k === extra) return "extra";
    if (typeof k !== "string" || k === "s" || k === "extra") throw new Error("unknown key identity");
    return k;
  }
  const base = Object.create(null);
  Object.defineProperty(base, "a", { value: undefined, writable: true, enumerable: true, configurable: !fixed });
  Object.defineProperty(base, s, { get: undefined, set: undefined, configurable: !fixedSymbol });
  if (!open) Object.preventExtensions(base);
  const log = [];
  let revoke, revoked = false;
  function stop() {
    revoke();
    revoked = true;
  }
  function visit(where, ...e) {
    log.push(e);
    if (where !== stage) return;
    switch (edit) {
      case "Keep": break;
      case "DropName": Reflect.deleteProperty(base, "a"); break;
      case "LockName": Object.defineProperty(base, "a", { configurable: false }); break;
      case "Close": Object.preventExtensions(base); break;
      case "Revoke": stop(); break;
      case "Interrupt": throw sentinel;
      default: throw new Error("unknown edit");
    }
  }
  const target = new Proxy(base, {
    isExtensible(t) {
      visit("Extensible", "open", t === base ? 0 : -1);
      return Reflect.isExtensible(t);
    },
    ownKeys(t) {
      visit("Enumerate", "keys", t === base ? 0 : -1);
      return Reflect.ownKeys(t);
    },
    getOwnPropertyDescriptor(t, k) {
      visit("desc." + key(k), "desc", t === base ? 0 : -1, key(k));
      return Reflect.getOwnPropertyDescriptor(t, k);
    }
  });
  const result = new Proxy(Object.create(null), {
    get(t, k, r) {
      visit(k === "length" ? "Measure" : "item." + key(k), "get", 3, key(k), r === result ? 3 : -1);
      return k === "length" ? items.length : values[items[k]];
    }
  });
  const handler = {
    get ownKeys() {
      visit("TrapGetter", "get", 1, "ownKeys", this === handler ? 1 : -1);
      if (mode === "Absent") return undefined;
      if (mode === "NullTrap") return null;
      if (mode === "NonCallable") return wrong;
      return function (...args) {
        visit("InvokeTrap", "call", 2, this === handler ? 1 : -1, args.map(x => x === target ? 0 : -1));
        return mode === "PrimitiveResult" ? null : result;
      };
    }
  };
  const pair = Proxy.revocable(target, handler);
  revoke = pair.revoke;
  if (mode === "Dead") stop();
  let reply;
  try {
    reply = Reflect.ownKeys(pair.proxy).map(key);
  } catch (e) {
    if (e === sentinel) reply = "sentinel";
    else if (e instanceof TypeError) reply = "TypeError";
    else throw e;
  }
  const desc = Reflect.getOwnPropertyDescriptor(base, "a");
  return [reply, log, Reflect.isExtensible(base), !!desc, !!desc && !desc.configurable, revoked];
}
