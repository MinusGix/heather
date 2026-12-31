// The input suite supplies one complete spelling or a fixed syntax
// test. Only the dot-access case is executed. Observe the exact key
// including lone code units, without normalization or string indexing.
function identifierCase([kind, source]) {
  let read;
  try {
    if (kind !== "key") {
      switch (kind) {
        case "function":
        case "nested":
          Function(source);
          break;
        case "function*":
          (function* () {}).constructor(source);
          break;
        case "async function":
          (async function () {}).constructor(source);
          break;
        case "async function*":
          (async function* () {}).constructor(source);
          break;
        default:
          throw new Error("unknown identifier observation");
      }
      return ["compiled"];
    }
    read = Function("receiver", "return receiver." + source + ";");
  } catch (error) {
    if (error instanceof SyntaxError) return ["syntax"];
    throw error;
  }
  const keys = [];
  const key = read(new Proxy({}, {get(_, k) { keys.push(k); return k; }}));
  if (typeof key !== "string" || keys.length !== 1 || key !== keys[0]) {
    throw new Error("expected exactly one string key");
  }
  const units = [];
  for (let i = 0; i < key.length; ++i) units.push(key.charCodeAt(i));
  return ["key", units];
}
