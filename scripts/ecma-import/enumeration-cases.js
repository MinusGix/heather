// This arrow has two own properties before the first read or edit.
// Keep all read values so a preliminary access is itself observable.
function enumerationCase([prior, edits]) {
  const fn = () => {};
  const reads = [];
  for (const k of prior) reads.push(fn[k]);
  Object.defineProperty(fn, "a", {
    value: 1, writable: true, enumerable: true, configurable: true
  });
  for (const k of edits) Object.defineProperty(fn, k, { enumerable: true });
  const keys = Object.keys(fn);
  const values = Object.values(fn);
  const entries = Object.entries(fn);
  const own = Reflect.ownKeys(fn);
  // JSON would silently turn -0 into +0 and unbox e.g. new Number(1).
  // Refuse unrepresentable observations at the measurement boundary.
  for (const list of [reads, own, keys, values, entries, ...entries]) {
    if (!Array.isArray(list)) throw new Error("expected an Array");
  }
  for (const list of [reads, own, keys, values, ...entries]) {
    for (const v of list) {
      if (typeof v !== "string" && !(typeof v === "number" && !Object.is(v, -0))) {
        throw new Error("unexpected function property observation");
      }
    }
  }
  return [reads, own, keys, values, entries];
}
