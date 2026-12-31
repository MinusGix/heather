// Exercise a real declaration, including the scope of the spelling x.
// Only the expression that uses x may be strict. The functions that
// delete a binding live outside it, in sloppy code.
function localCase([scene, old, op, strict, change, fails]) {
  const seed = Symbol(), replacement = Symbol(), updated = Symbol();
  function measure(evaluate, read, parent, self, drop, write) {
    let calls = 0, deleted = null;
    function rhs() {
      ++calls;
      if (change !== "Keep") deleted = drop();
      if (change === "DropAndWrite") write();
      if (fails) throw new RangeError();
      return replacement;
    }
    function tag(value) {
      if (value === seed) return "outer";
      if (value === replacement) return "new";
      if (value === updated) return "changed";
      if (typeof value === "function" && value === self) return "self";
      if (value === null) return "nil";
      if (value === undefined) return "void";
      if (typeof value === "boolean") return value;
      if (typeof value === "string") return ["typeof", value];
      throw new Error("unexpected value from a local binding");
    }
    function observe(action) {
      let value;
      try {
        value = action();
      } catch (error) {
        if (error instanceof TypeError || error instanceof ReferenceError || error instanceof RangeError) {
          return ["throw", error.name];
        }
        throw error;
      }
      return ["ok", tag(value)];
    }
    const result = observe(() => evaluate(rhs));
    const visible = observe(read);
    const external = observe(parent);
    const cleanup = scene === "EvalName" ? observe(drop) : null;
    return [result, visible, external, calls, deleted, cleanup];
  }

  const prefix = { LetName: "let x = value;", ConstName: "const x = value;",
                   EvalName: 'eval("var x = value;");' }[scene] || "";
  const suffix = { BeforeLet: "let x;", BeforeConst: "const x = value;" }[scene] || "";
  const named = scene === "SelfName";
  const expr = op === "read" ? "x" : op === "typeof" ? "typeof x"
    : op === "delete" ? "delete x" : "x " + op + " rhs()";
  const mode = strict ? '"use strict";' : "";
  // The outer read closes over a separate lexical binding even when
  // evaluating the operand removes the inner, eval-created variable.
  const run = Function("measure", "value", "seed", "updated", `
    let x = seed;
    const parent = () => x;
    return (function ${named ? "x" : ""}() {
      ${prefix}
      return measure(function(rhs) { ${mode} return ${expr}; },
        () => x, parent, ${named ? "x" : "undefined"}, () => delete x, () => x = updated);
      ${suffix}
    })();
  `);
  return run(measure, old === "void" ? undefined : old, seed, updated);
}
