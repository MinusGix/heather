// Each input is the exact FunctionBody printed by the grammar witness.
// Return before executing any of the function declarations themselves.
function blockCase([first, source]) {
  let entry;
  try {
    entry = Function(source);
  } catch (e) {
    if (e instanceof SyntaxError) return "SyntaxError";
    throw e;
  }
  const [f, g] = entry();
  if (typeof f !== "function" || typeof g !== "function") throw new Error("missing entry binding");
  function flags(d) {
    if (!d) return null;
    const tail = [d.enumerable, d.configurable];
    return "writable" in d ? [d.writable, ...tail] : tail;
  }
  function isConstructor(candidate) {
    // Use candidate as newTarget. Do not call its body.
    try {
      Reflect.construct(Object, [], candidate);
      return true;
    } catch (e) {
      if (e instanceof TypeError) return false;
      throw e;
    }
  }
  function prototype(d) {
    if (!d) return null;
    if (!d.value || (typeof d.value !== "object" && typeof d.value !== "function")) return false;
    const own = Object.getOwnPropertyDescriptor(d.value, "constructor");
    const link = own ? [flags(own), f.prototype.constructor === f, f.prototype.constructor === g] : null;
    return [flags(d), Reflect.ownKeys(d.value), link];
  }
  let name, length, keys;
  if (first === "name") {
    name = f.name;
    length = f.length;
    keys = Reflect.ownKeys(f);
  } else if (first === "length") {
    length = f.length;
    name = f.name;
    keys = Reflect.ownKeys(f);
  } else if (first === "keys") {
    keys = Reflect.ownKeys(f);
    name = f.name;
    length = f.length;
  } else throw new Error("unknown first operation");
  return [
    name, length, flags(Object.getOwnPropertyDescriptor(f, "name")),
    flags(Object.getOwnPropertyDescriptor(f, "length")), keys,
    isConstructor(f), f === g, prototype(Object.getOwnPropertyDescriptor(f, "prototype")),
  ];
}
