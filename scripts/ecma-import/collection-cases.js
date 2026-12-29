// Real intrinsics and an ordered snapshot of both collections.
// Each action names its receiver so a Proxy does not inherit its target's slots.
"use strict";

function collectionCase([initial, request, edits, reply]) {
  const map = new Map(), set = new Set(), calls = [], errors = [];
  const { proxy: revoked, revoke } = Proxy.revocable(callback, {});
  revoke();
  const objects = {
    map, set, callback, revoked, object: {}, twin: {},
    mapProxy: new Proxy(map, {}), setProxy: new Proxy(set, {}),
    symbol: Symbol("same"), other: Symbol("same"),
    undefined, null: null, false: false, true: true,
    "0": 0, "-0": -0, NaN, inf: Infinity, negInf: -Infinity,
    "0n": 0n, "1n": 1n, "-1n": -1n, "s:": "", "s:0": "0", "s:x": "x",
    "1": 1, "2": 2,
  };
  function encode(value) {
    for (const tag of Object.keys(objects)) {
      if (Object.is(value, objects[tag])) return tag;
    }
    throw new Error("unexpected collection value");
  }

  function callback(...args) {
    calls.push([encode(this), args.map(encode)]);
    edits.forEach(step);
    if (reply[0] === "err") throw objects[reply[1]];
    return objects[reply[1]];
  }

  function step([method, receiver, key, argument]) {
    const proto = method.startsWith("Set") ? Set.prototype : Map.prototype;
    const op = {
      MapGet: "get", MapSet: "set", MapDelete: "delete", MapHas: "has", MapClear: "clear", MapSize: "size",
      SetAdd: "add", SetDelete: "delete", SetHas: "has", SetClear: "clear", SetSize: "size",
      Insert: "getOrInsert", Compute: "getOrInsertComputed",
    }[method];
    const base = objects[receiver];
    if (op === "size") return Reflect.get(proto, op, base);
    if (typeof proto[op] !== "function") throw new Error("engine lacks " + op);
    const args = op === "clear" ? [] : [objects[key]];
    if (method === "MapSet" || method === "Insert" || method === "Compute") args.push(objects[argument]);
    return Reflect.apply(proto[op], base, args);
  }

  let result;
  initial.forEach(step);
  try {
    result = ["ok", encode(step(request))];
  } catch (e) {
    if (e instanceof TypeError) {
      errors.push("TypeError");
      result = ["err", "error"];
    } else {
      if (e instanceof Error) throw e;
      result = ["err", encode(e)];
    }
  }
  return [result, calls, errors, Array.from(map, ([k, v]) => [encode(k), encode(v)]), Array.from(set, encode)];
}
