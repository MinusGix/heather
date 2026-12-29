// Observe the arguments and expected Booleans of Test262's value-level
// Object.is assertions. Node prepares the values and runs the real harness.
import { createHash } from "node:crypto";
import { readFileSync, readdirSync } from "node:fs";
import { join } from "node:path";
import { createContext, runInContext } from "node:vm";

const revision = "3bdf15a6e251c469fea90cc613486b84272785a7";
const digest = "b86bbe002f46e61ec015fdbaa62588e077ed673c16b845973d3a11eff5c2984a";
const directory = "test/built-ins/Object/is";

export function observeTest262(root, record) {
  const tests = readdirSync(join(root, directory)).filter(f => f.includes("same-value") && f.endsWith(".js")).sort();
  // Check the reviewed inputs before running any of them. A VM context
  // isolates test globals. Only run the reviewed files.
  const hash = createHash("sha256");
  const files = ["harness/sta.js", "harness/assert.js", ...tests.map(f => `${directory}/${f}`)];
  const [sta, assert, ...sources] = files.map(file => {
    const source = readFileSync(join(root, file), "utf8");
    hash.update(file).update("\0").update(source).update("\0");
    return source;
  });
  if (hash.digest("hex") !== digest) throw new Error(`expected unmodified Test262 inputs at ${revision}`);

  let count = 0;
  for (const [i, source] of sources.entries()) {
    for (const strict of [false, true]) {
      const context = createContext({});
      runInContext(sta, context);
      runInContext(assert, context);
      // Each selected assertion has exactly one Object.is call. Check
      // that association and leave both actual comparisons in place.
      const results = runInContext(`
        const nativeIs = Object.is;
        const sameValue = assert.sameValue;
        const results = [];
        let pending;
        Object.is = function (x, y) {
          if (pending) throw new Error("unpaired call");
          pending = [x, y];
          return nativeIs(x, y);
        };
        assert.sameValue = function (actual, expected, message) {
          sameValue(actual, expected, message);
          if (!pending || typeof expected !== "boolean") throw new Error("unexpected assertion");
          results.push([...pending, expected]);
          pending = undefined;
        };
        results;
      `, context);
      runInContext((strict ? '"use strict";\n' : "") + source, context, { filename: tests[i] });
      if (!results.length || runInContext("pending", context)) throw new Error(`unpaired test ${tests[i]}`);
      const mode = strict ? "strict" : "sloppy";
      const test = tests[i].slice(0, -3).replaceAll("-", "_");
      for (const [n, [x, y, expected]] of results.entries()) {
        record(`test262_${test}_${mode}_${n}`, x, y, expected);
        count++;
      }
    }
  }
  return `${count} assertions from ${tests.length} Test262 files in both modes`;
}
