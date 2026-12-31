// Evaluate the outer source with indirect eval. Direct and indirect
// eval and the Function constructor must all see the same object.
function directiveCase([scene, script, path]) {
  const target = Object.create(null);
  const events = [];
  const getter = function () {
    events.push(["getter", this === target, Array.from(arguments)]);
    return false;
  };
  const setter = function (value) {
    events.push(["setter", this === target, Array.from(arguments)]);
    if (scene === "FailSetter") throw null;
    return false;
  };
  switch (scene) {
    case "Locked":
    case "Writable":
    case "LockOnRight":
      Object.defineProperty(target, "x", { value: false, writable: scene !== "Locked" });
      break;
    case "ReadOnlyAccessor":
    case "Setter":
    case "FailRight":
    case "FailSetter":
      Object.defineProperty(target, "x", { get: getter, set: scene === "ReadOnlyAccessor" ? undefined : setter });
      break;
    default:
      throw new Error("unknown descriptor");
  }
  function rhs() {
    events.push("right");
    if (scene === "FailRight") throw undefined;
    if (scene === "LockOnRight") Object.defineProperty(target, "x", { writable: false });
    return true;
  }

  let expr = "globalThis.heatherDirective.target.x = globalThis.heatherDirective.rhs()";
  for (const [kind, body] of path) {
    const statements = body + "return (" + expr + ");";
    const code = JSON.stringify(body + expr + ";");
    switch (kind) {
      case "closure": expr = "(function () {" + statements + "})()"; break;
      case "arrow": expr = "(() => {" + statements + "})()"; break;
      case "class": expr = "(class { static run() {" + statements + "} }).run()"; break;
      case "direct": expr = "eval(" + code + ")"; break;
      case "indirect": expr = "(0, eval)(" + code + ")"; break;
      case "dynamic": expr = "Function(" + JSON.stringify(statements) + ")()"; break;
      default: throw new Error("unknown layer");
    }
  }
  if ("heatherDirective" in globalThis) throw new Error("fixture binding already exists");
  Object.defineProperty(globalThis, "heatherDirective", { value: { target, rhs }, configurable: true });
  let result;
  try {
    result = (0, eval)(script + expr + ";");
    if (typeof result !== "boolean") throw new Error("unexpected assignment result");
  } catch (err) {
    if (err === null) result = "null";
    else if (err === undefined) result = "undefined";
    else if (err instanceof SyntaxError) result = "SyntaxError";
    else if (err instanceof TypeError) result = "TypeError";
    else throw err;
  } finally {
    delete globalThis.heatherDirective;
  }
  const desc = Object.getOwnPropertyDescriptor(target, "x");
  if (desc && "value" in desc && typeof desc.value !== "boolean") throw new Error("bad stored value");
  for (const event of events) {
    if (event !== "right" && event[2].some(v => typeof v !== "boolean")) throw new Error("bad argument");
  }
  if (desc && "get" in desc && ((desc.get !== undefined && desc.get !== getter) ||
      (desc.set !== undefined && desc.set !== setter))) throw new Error("unknown accessor");
  const cell = !desc ? null : ["value" in desc ? "data" : "accessor",
    "value" in desc ? desc.value : desc.get === getter,
    "value" in desc ? desc.writable : desc.set === setter, desc.enumerable, desc.configurable];
  return [result, events, cell];
}
