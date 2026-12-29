// The parent can move independently at four points. Each accessor has
// a distinct identity and this method always runs on a different object.
function superCase([op, form, scene, old, strict]) {
  const events = [], errors = [];
  const token = Symbol(), replacement = Symbol(), receiver = {};
  const name = form === "Token" || form === "ViaToken" ? token : "x";
  const protos = [];
  let home;
  function tag(v) {
    if (v === receiver) return "receiver";
    if (v === home) return "home";
    if (v === key) return "key";
    if (v === token) return "token";
    if (v === replacement) return "replacement";
    if (v === undefined) return "undefined";
    if (v === null || typeof v === "boolean" || typeof v === "string") return v;
    throw new Error("unexpected value in super test");
  }
  function move(stage, i) {
    if (scene === stage || scene === "EveryStep") Object.setPrototypeOf(home, protos[i]);
  }
  const key = {
    [Symbol.toPrimitive](...args) {
      events.push(["convert", tag(this), args.map(tag)]);
      move("AtConversion", 2);
      if (scene === "FailConversion") throw null;
      return name;
    },
  };
  function index() {
    events.push("index");
    move("AtIndex", 1);
    if (scene === "FromNull") Object.setPrototypeOf(home, protos[1]);
    if (scene === "ToNull") Object.setPrototypeOf(home, null);
    if (scene === "FailIndex" || scene === "BeforeSuperFail") throw null;
    return form === "ViaText" || form === "ViaToken" ? key : name;
  }
  function rhs() {
    events.push("right");
    move("AtRight", 4);
    if (scene === "FailRight") throw null;
    return replacement;
  }
  for (let i = 0; i < 5; ++i) {
    const p = Object.create(null);
    function get() {
      events.push(["get", 10 + i, tag(this)]);
      move("AtGetter", 3);
      if (scene === "FailGetter") throw null;
      return old;
    }
    function set(v) {
      events.push(["set", 15 + i, tag(this), tag(v)]);
      if (scene === "FailSetter") throw null;
    }
    Object.defineProperty(p, name, {get, set: scene === "NoSetter" ? undefined : set, configurable: true});
    protos.push(p);
  }

  const target = form === "Named" ? "super.x" : "super[index()]";
  const expr = op === "read" ? target : op === "delete" ? "delete " + target : target + " " + op + " rhs()";
  const derived = scene === "BeforeSuper" || scene === "BeforeSuperFail";
  let run;
  if (derived) {
    const C = Function("index", "rhs", `return class extends Object {
      constructor() { return {result: (${expr})}; }
    }`)(index, rhs);
    home = C.prototype;
    run = () => new C().result;
  } else {
    const mode = strict ? '"use strict";' : "";
    home = Function("index", "rhs", `return { m() { ${mode} return ${expr}; } }`)(index, rhs);
    run = () => home.m.call(receiver);
  }
  Object.setPrototypeOf(home, scene === "FromNull" || scene === "NullBase" ? null : protos[0]);
  let result;
  try {
    result = ["ok", tag(run())];
  } catch (e) {
    if (e === null) result = ["throw", null];
    else if (e instanceof TypeError || e instanceof ReferenceError) {
      result = ["throw", "error"];
      errors.push(e.name);
    } else throw e;
  }
  const parent = Object.getPrototypeOf(home);
  return [result, events, errors, parent === null ? null : protos.indexOf(parent)];
}
