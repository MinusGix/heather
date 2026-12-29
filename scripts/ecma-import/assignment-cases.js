// A script that runs unchanged in a JS shell or Node. The driver supplies
// the cases. All observations come from executing the assignment itself.
function assignmentCase([op, test, old, strict]) {
  const events = [], errors = [];
  const parent = {}, child = {};
  const primary = test === "SymbolName" ? Symbol("primary") : "";
  const other = Symbol("other"), replacement = Symbol("right");
  let changed = false;

  function value(v) {
    if (v === key) return "key";
    if (v === child) return "child";
    if (v === parent) return "parent";
    if (v === replacement) return "replacement";
    if (v === undefined) return "undefined";
    if (v === null || typeof v === "boolean") return v;
    throw new Error("unexpected observed value");
  }
  function getter() {
    events.push(["get", value(this)]);
    if (test === "FailGetter") throw null;
    return old;
  }
  function setter(id) {
    return function (v) {
      events.push(["set", id, value(this), value(v)]);
      if (test === "FailSetter") throw null;
      return false;
    };
  }
  const first = setter(3), second = setter(4);
  const accessor = { get: getter, set: first, configurable: true };
  const data = { value: old, writable: true, configurable: true };
  function install(object, descriptor, key = primary) {
    Object.defineProperty(object, key, descriptor);
  }
  switch (test) {
    case "ChangeKey":
      install(child, accessor);
      install(child, { set: second, configurable: true }, other);
      break;
    case "OwnData":
    case "FreezeDuringRight":
      install(child, data);
      break;
    case "Missing":
    case "InstallByKey":
      break;
    case "Frozen":
      install(child, { value: old });
      break;
    case "Closed":
      Object.preventExtensions(child);
      break;
    case "NoSetter":
      install(child, { get: getter, configurable: true });
      break;
    case "NoGetter":
      install(child, { set: first, configurable: true });
      break;
    case "ParentData":
    case "ParentAccessor":
    case "Shadow":
    case "ChangeParent":
      Object.setPrototypeOf(child, parent);
      install(parent, test === "ParentData" ? data : accessor);
      if (test === "Shadow") install(child, data);
      break;
    default:
      install(child, accessor);
  }

  function base() {
    events.push("base");
    if (test === "FailBase") throw null;
    if (test === "UndefinedBase" || test === "UndefinedThrowKey") return undefined;
    return ["NullBase", "NullThrowKey", "NullThrowRight"].includes(test) ? null : child;
  }
  const key = {
    [Symbol.toPrimitive](hint) {
      events.push(["convert", value(this), ...arguments]);
      if (test === "InstallByKey") install(child, data);
      if (test === "LockByKey" || test === "LockAndThrow") install(child, { configurable: false });
      if (["FailConversion", "NullThrowKey", "UndefinedThrowKey", "LockAndThrow"].includes(test)) throw null;
      return changed ? other : primary;
    }
  };
  function index() {
    events.push("index");
    if (test === "FailName") throw null;
    switch (test) {
      case "ChangeKey":
      case "NullBase":
      case "NullThrowKey":
      case "NullThrowRight":
      case "UndefinedBase":
      case "UndefinedThrowKey":
      case "InstallByKey":
      case "LockByKey":
      case "LockAndThrow":
      case "FailConversion":
      case "FailRight":
      case "FailGetter":
        return key;
      default:
        return primary;
    }
  }
  function right() {
    events.push("right");
    switch (test) {
      case "FailRight":
      case "NullThrowRight": throw null;
      case "ChangeKey": changed = true; break;
      case "ReplaceSetter": install(child, { set: second }); break;
      case "FreezeDuringRight": install(child, { writable: false }); break;
      case "ChangeParent": Object.setPrototypeOf(child, null); break;
    }
    return replacement;
  }
  function describe(object, key) {
    const d = Object.getOwnPropertyDescriptor(object, key);
    if (d === undefined) return null;
    const attributes = [d.enumerable, d.configurable];
    if ("value" in d) return ["data", value(d.value), d.writable, ...attributes];
    if (d.get && d.get !== getter) throw new Error("unexpected getter");
    if (d.set && d.set !== first && d.set !== second) throw new Error("unexpected setter");
    return ["accessor", d.get ? 2 : null, d.set === first ? 3 : d.set ? 4 : null, ...attributes];
  }

  const directive = strict ? '"use strict";\n' : "";
  const expr = op === "delete" ? "delete base()[index()]" : "base()[index()] " + op + " right()";
  const run = Function("base", "index", "right", directive + "return " + expr);
  let result;
  try {
    result = ["ok", value(run(base, index, right))];
  } catch (error) {
    if (error === null) {
      result = ["throw", null];
    } else if (error instanceof TypeError || error instanceof ReferenceError) {
      errors.push(error.name);
      result = ["throw", "error"];
    } else {
      throw error;
    }
  }
  return [result, events, errors, describe(child, primary), describe(parent, primary), describe(child, other)];
}
