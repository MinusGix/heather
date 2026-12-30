// JSON loses NaN, undefined and negative zero. Preserve those tags
// and transport even a single unpaired surrogate as its raw unit.
function accessCase({ units, position }) {
  const text = String.fromCharCode(...units);
  const index = Number(position);
  function observe(x) {
    if (x === undefined) return "undefined";
    if (Number.isNaN(x)) return "NaN";
    if (Object.is(x, -0)) return "-0";
    if (typeof x !== "string") return x;
    // Keep the JSON string. Measuring it with charCodeAt would make the
    // other two observations depend on another method under test.
    return { text: x };
  }
  return [text.at(index), text.charAt(index), text.charCodeAt(index), text.codePointAt(index)].map(observe);
}
