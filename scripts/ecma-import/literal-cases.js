// Only the closed probes and the pinned Test262 projections supply source.
function literalCase([strict, kind, left, right]) {
  const start = strict ? '"use strict";\n' : "";
  function value(operand) {
    if (Array.isArray(operand)) return String.fromCharCode(...operand);
    const text = typeof operand === "string" ? operand : "eval(" + operand.eval + ")";
    return Function(start + "return (" + text + ");")();
  }
  try {
    if (kind === "prologue") {
      Function(start + left + ";" + right + ";");
      return ["compiled"];
    }
    if (kind === "compare") return [value(left) === value(right) ? "equal" : "different"];
    const text = kind === "raw" ? '"' + String.fromCharCode(...left) + '"' : left;
    const s = value(text);
    if (typeof s !== "string") throw new Error("expected a string");
    const units = [];
    for (let i = 0; i < s.length; ++i) units.push(s.charCodeAt(i));
    return ["units", units];
  } catch (error) {
    if (error instanceof SyntaxError) return ["syntax"];
    throw error;
  }
}
