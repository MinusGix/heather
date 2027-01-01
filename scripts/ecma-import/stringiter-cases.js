// Retain the objects until the final call. Read code units by index
// so the observation never asks the String iterator to encode itself.
function stringiterCase([units, count]) {
  const text = String.fromCharCode(...units);
  const iter = String.prototype[Symbol.iterator].call(text);
  const next = Object.getPrototypeOf(iter).next;
  const objects = [];
  for (let i = 0; i < count; i++) {
    try {
      objects.push(next.call(iter));
    } catch {
      objects.push(null);
    }
  }
  function plain(p) {
    return p && Object.hasOwn(p, "value") && p.writable && p.configurable && p.enumerable;
  }
  const seen = new Set([iter]);
  return objects.map(obj => {
    if (obj === null || typeof obj !== "object" || seen.has(obj)
        || Object.getPrototypeOf(obj) !== Object.prototype) return ["Wrong"];
    seen.add(obj);
    const keys = Reflect.ownKeys(obj);
    if (keys.length !== 2 || keys[0] !== "value" || keys[1] !== "done") return ["Wrong"];
    const v = Object.getOwnPropertyDescriptor(obj, "value");
    const d = Object.getOwnPropertyDescriptor(obj, "done");
    if (!plain(v) || !plain(d) || typeof d.value !== "boolean") return ["Wrong"];
    if (v.value === undefined) return ["Result", "Undefined", d.value];
    if (typeof v.value !== "string") return ["Wrong"];
    const chars = [];
    for (let i = 0; i < v.value.length; i++) chars.push(v.value.charCodeAt(i));
    return ["Result", chars, d.value];
  });
}
