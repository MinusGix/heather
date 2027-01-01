// Each action has a fresh module instance. Its own namespace is
// available before the exported let declaration has executed.
async function namespacesCase([phase, method, field, edit, body, path]) {
  let url = path;
  if (!url) {
    const source = body.replaceAll('"./self.mjs"', '"current-module"');
    url = URL.createObjectURL(new Blob([source], { type: "text/javascript" }));
    const map = document.createElement("script");
    map.type = "importmap";
    map.textContent = JSON.stringify({ imports: { "current-module": url } });
    document.head.append(map);
  }
  let observed, identity;
  function inspect(ns) {
    const receiver = {};
    const symbol = Symbol("other");
    const key = field === "tag" ? Symbol.toStringTag : field === "other" ? symbol : field;
    const values = new Map([
      ["-0", -0], ["+0", 0], ["nan", NaN], ["undef", undefined], ["self", ns],
      ["label", "Module"], ["null", null], ["yes", true], ["no", false],
    ]);
    function atom(x) {
      for (const [name, value] of values) if (Object.is(x, value)) return name;
      throw new Error("unexpected namespace value");
    }
    function descriptor() {
      const result = {};
      for (const [k, value] of Object.entries(edit)) {
        if (typeof value === "boolean") result[k] = value;
        else if (values.has(value)) result[k] = values.get(value);
        else throw new Error("unknown descriptor value");
      }
      return result;
    }
    function keys(tag) {
      return Reflect.ownKeys(ns).map(k => {
        if (k === Symbol.toStringTag) return tag;
        if (typeof k !== "string") throw new Error("unexpected namespace symbol");
        return k;
      });
    }
    const normal = x => ["value", atom(x)];
    switch (method) {
      case "Get": return normal(Reflect.get(ns, key, receiver));
      case "Own": {
        const d = Reflect.getOwnPropertyDescriptor(ns, key);
        if (d === undefined) return ["missing"];
        if (!("value" in d)) throw new Error("unexpected accessor on namespace");
        return ["data", atom(d.value), d.writable, d.enumerable, d.configurable];
      }
      case "Has": return normal(Reflect.has(ns, key));
      case "Delete": return normal(Reflect.deleteProperty(ns, key));
      case "Set": return normal(Reflect.set(ns, key, 0, receiver));
      case "SetHere": return normal(Reflect.set(ns, key, 0));
      case "Receive": return normal(Reflect.set({}, key, values.get(edit.value), ns));
      case "Super":
      case "Setter": {
        const value = values.get(edit.value);
        const log = [];
        class Base { constructor() { return ns; } }
        class WithSetter extends Base {
          set x(v) { log.push([this, v]); }
        }
        let result;
        class Derived extends (method === "Setter" ? WithSetter : Base) {
          constructor() {
            super();
            result = (super.x = value);
          }
        }
        new Derived();
        if (method === "Setter" &&
            (log.length !== 1 || log[0][0] !== ns || !Object.is(log[0][1], value))) {
          throw new Error("setter was not called with the receiver and assigned value");
        }
        return normal(result);
      }
      case "Define": return normal(Reflect.defineProperty(ns, key, descriptor()));
      case "Keys": return ["keys", keys("tag")];
      case "Order": return ["ordered", keys(null)];
      case "Parent": return normal(Reflect.getPrototypeOf(ns));
      case "KeepParent": return normal(Reflect.setPrototypeOf(ns, null));
      case "ChangeParent": return normal(Reflect.setPrototypeOf(ns, receiver));
      case "Extensible": return normal(Reflect.isExtensible(ns));
      case "Prevent": return normal(Reflect.preventExtensions(ns));
      default: throw new Error("unknown namespace operation");
    }
  }
  globalThis.inspectExport = (ns, step) => {
    if (phase !== step) return;
    if (identity) throw new Error("duplicate namespace observation");
    identity = ns;
    try {
      observed = inspect(ns);
    } catch (error) {
      if (!(error instanceof ReferenceError || error instanceof TypeError)) throw error;
      observed = ["throw", error.name];
    }
  };
  try {
    const result = await import(url);
    if (identity !== result) throw new Error("self import returned a different namespace");
    return observed;
  } catch (error) {
    if (method === "Order" && error instanceof SyntaxError && !identity) return ["syntax"];
    throw error;
  } finally {
    delete globalThis.inspectExport;
    if (!path) URL.revokeObjectURL(url);
  }
}
