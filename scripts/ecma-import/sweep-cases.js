// Compile one complete IdentifierName at each position. Escapes keep
// line terminators, spaces and punctuation from changing tokenization.
// No compiled body is executed.
function sweepCase([begin, end]) {
  if (!Number.isInteger(begin) || !Number.isInteger(end) || begin < 0 || end > 0x110000 || begin >= end) {
    throw new Error("invalid code point interval");
  }
  const first = /\p{ID_Start}/u;
  const rest = /\p{ID_Continue}/u;
  function parses(text) {
    try {
      Function("o", "return o." + text + ";");
      return true;
    } catch (error) {
      if (error instanceof SyntaxError) return false;
      throw error;
    }
  }
  const runs = [];
  let last = -1;
  for (let n = begin; n < end; ++n) {
    const token = "\\u{" + n.toString(16).padStart(6, "0") + "}";
    const char = String.fromCodePoint(n);
    const flags = Number(parses(token)) + 2 * parses("$" + token)
                + 4 * first.test(char) + 8 * rest.test(char);
    if (last !== flags) {
      runs.push([n, flags]);
      last = flags;
    }
  }
  return runs;
}
