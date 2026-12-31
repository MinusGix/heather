// Numbers in the fixture stand for distinct symbols with the same
// description. Every string (including each numeral) is used as is.
function keyorderCase([names, position, drop]) {
  const keys = names.map(x => typeof x === "number" ? Symbol("k") : x);
  if (new Set(keys).size !== keys.length) throw new Error("duplicate input key");
  const object = Object.create({ inherited: 1 });
  keys.forEach((key, i) => Object.defineProperty(object, key,
    { value: i, writable: true, configurable: true, enumerable: i % 2 === 0 }));
  const k = keys[position];
  if (drop && !Reflect.deleteProperty(object, k)) throw new Error("deletion failed");
  Object.defineProperty(object, k, {
    get() { throw new Error("enumeration read an accessor"); },
    configurable: true, enumerable: false,
  });
  return Reflect.ownKeys(object).map(key => keys.indexOf(key));
}
