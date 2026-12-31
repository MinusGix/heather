// Each source creates one function without invoking it. The wrapper
// keeps any declaration local to this observation.
function parameterCase(source) {
  let fn;
  try {
    fn = (0, eval)(source);
  } catch (error) {
    if (error instanceof SyntaxError) return ["syntax"];
    throw error;
  }
  if (typeof fn !== "function") throw new Error("expected a function");
  const d = Object.getOwnPropertyDescriptor(fn, "length");
  if (!d || !Number.isSafeInteger(d.value) || d.value < 0 || Object.is(d.value, -0)) {
    throw new Error("expected a safe non-negative own data length");
  }
  return ["length", d.value, d.writable, d.enumerable, d.configurable];
}
