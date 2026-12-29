// Turn observations of a real JS engine into closed equations for Heather.
// Run from the checkout root after building the checker. No network or npm.
// Pass --test262 <checkout> to add the pinned Object.is assertions.
import { spawnSync } from "node:child_process";
import { mkdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";

const samples = [
  undefined, null, false, true, 0, -0, NaN, Infinity, -Infinity, 1, -1, 1 + Number.EPSILON,
  Number.MIN_VALUE, 2 ** -1022, Number.MAX_VALUE, 0n, 1n, -(2n ** 90n),
  "", "0", "\0", "\u00e9", "e\u0301", "\ud800", "\udc00", "🙂",
  Symbol("x"), Symbol("x"), {}, {}, new Boolean(false), [],
];

function parts(x) {
  const view = new DataView(new ArrayBuffer(8));
  view.setFloat64(0, x);
  const bits = view.getBigUint64(0);
  const exponent = Number(bits >> 52n & 2047n);
  const fraction = bits & ((1n << 52n) - 1n);
  return { negative: bits >> 63n === 1n, exponent, fraction };
}

function literal(value, id) {
  if (value === null) return "Null";
  switch (typeof value) {
    case "undefined": return "Undefined";
    case "boolean": return `Boolean(${value})`;
    case "bigint": return `BigInt(${value})`;
    case "symbol": return `Symbol(${id})`;
    case "object": return `Object(${id})`;
    case "string": {
      const units = Array.from({ length: value.length }, (_, i) => `CodeUnit::literal(${value.charCodeAt(i)})`);
      return `Str(JSString::units([${units.join(", ")}]))`;
    }
    case "number": {
      if (Number.isNaN(value)) return "Number(JSNumber::nan)";
      if (!Number.isFinite(value)) return `Number(Inf(${value < 0}, ()))`;
      // Canonical finite parts of an IEEE binary64, including the sign of zero.
      const { negative, exponent, fraction } = parts(value);
      if (exponent && fraction <= 1n) {
        return `Sample::power(${negative}, ${exponent - 1}, ${fraction === 1n})`;
      }
      if (value === Number.MAX_VALUE) return "Number(FFin(max_finite(binary64())))";
      const mag = exponent ? fraction + (1n << 52n) : fraction;
      return `Number(FFin(Finite::mk(${negative}, ${mag}, ${exponent ? exponent - 1 : 0}, ())))`;
    }
    default: throw new Error("unknown sample");
  }
}

function name(value) {
  const id = samples.findIndex(x => Object.is(x, value));
  if (id < 0) throw new Error("unexpected JS result");
  return `v${id}`;
}

// A witness of inequality avoids computing equality by counting up to
// the two significands. Heather verifies every proposed witness.
function pairProof(i, j) {
  const x = samples[i], y = samples[j];
  if (Object.is(x, y) && !Number.isNaN(x) && !Object.is(x, -0)) {
    return `v${i}.ordinary_self(Refl(), Refl())`;
  }
  function apart(proof, swap = false) {
    const a = swap ? j : i, b = swap ? i : j;
    const reason = proof(`v${a}`, `v${b}`);
    const argument = swap ? `λ h => (${reason})(h.symm)` : reason;
    return `v${i}.ordinary_apart(v${j}, ${argument}, Refl(), Refl(), Refl())`;
  }
  if (typeof x === "string" && typeof y === "string" && x && y) {
    const l = x.charCodeAt(0), r = y.charCodeAt(0);
    // Supply a positive difference. The checker verifies both ends.
    if (l !== r) return apart((a, b) => `Sample::diff_unit(${a}, ${b}, ${Math.abs(l - r) - 1}, Refl())`, l > r);
  }
  if (Number.isFinite(x) && Number.isFinite(y) && x && y) {
    const l = parts(x), r = parts(y);
    if (l.negative !== r.negative) {
      return apart((a, b) => `Sample::diff_bit(${a}, ${b}, Sample::negative, Refl(), Refl())`, !l.negative);
    }
    if (l.exponent && r.exponent && l.exponent !== r.exponent) {
      return apart((a, b) => `Sample::diff_exponent(${a}, ${b}, Refl())`);
    }
    if (l.exponent && l.exponent === r.exponent && l.fraction + r.fraction === 1n) {
      return apart(() => `Sample::power_next(${l.negative}, ${l.exponent - 1})`, l.fraction > r.fraction);
    }
  }
  return "Refl()";
}

const lines = ["import observations;", ""];
for (const [i, x] of samples.entries()) lines.push(`fn v${i} → Value { ${literal(x, i)} }`);

let count = 0;
function expect(tag, expression, result, proof = "Refl()") {
  lines.push(`theorem ${tag}: ${expression} = ${result} { ${proof} }`);
  count++;
}

for (const [i, x] of samples.entries()) {
  const [key] = new Set([x]);
  expect(`unary_${i}`, `(Standard.to_boolean(v${i}), v${i}.canonicalize_keyed_collection_key())`,
    `(${Boolean(x)}, ${name(key)})`);
  for (const [j, y] of samples.entries()) {
    expect(`pair_${i}_${j}`, `v${i}.comparisons(v${j})`,
      `(${x === y}, (${Object.is(x, y)}, ${[x].includes(y)}))`, pairProof(i, j));
  }
}

// Reflect.apply checks IsCallable before touching the argument list.
// The throwing length getter makes that check observable without ever
// invoking the target. Even a revoked proxy retains its callability.
function isCallable(value) {
  const reached = {};
  try {
    Reflect.apply(value, null, { get length() { throw reached; } });
  } catch (error) {
    if (error === reached) return true;
    if (error instanceof TypeError) return false;
    throw error;
  }
  throw new Error("expected the callable check or the length getter to throw");
}

const revoked = Proxy.revocable(() => {}, {});
revoked.revoke();
const objects = [
  [function f() {}, true], [() => {}, true], [class C {}, true],
  [function* g() {}, true], [Array.bind(null), true], [revoked.proxy, true],
  [new Proxy({}, {}), false], [{ [Symbol.toStringTag]: "Function" }, false],
];
const queries = samples.map((x, i) => [x, `v${i}`, false]);
for (const [x, callable] of objects) {
  queries.push([x, `Object(${queries.length})`, callable]);
}
for (const [i, [x, value, callable]] of queries.entries()) {
  const load = `Eval::pure(Immediate(${value}))`;
  expect(`type_${i}<S>(ops: PropertyOps<S>, s: S)`,
    `(${value}.is_callable(λ _ => ${callable}), ops.type_of(Standard, λ _ => ${callable}, ${load}).run(s))`,
    `(${isCallable(x)}, (Ok(TypeName::${typeof x}), s))`);
}

// Each operation runs with ordinary operands, and then with a throw at
// every evaluation and read site, including ones JS should never reach.
const operations = [
  ["Discard", 1, p => void p(0).x],
  ["LogicalNot", 1, p => !p(0).x],
  ["LogicalAnd", 2, p => p(0).x && p(1).x],
  ["LogicalOr", 2, p => p(0).x || p(1).x],
  ["Coalesce", 2, p => p(0).x ?? p(1).x],
  ["StrictEq", 2, p => p(0).x === p(1).x],
  ["StrictNe", 2, p => p(0).x !== p(1).x],
  ["Comma", 2, p => (p(0).x, p(1).x)],
  ["Conditional", 3, p => p(0).x ? p(1).x : p(2).x],
];
for (const [op, arity, js] of operations) {
  for (const [i, x] of samples.entries()) {
    const values = [x, samples[(i + 1) % samples.length], samples[(i + 2) % samples.length]].slice(0, arity);
    if (op.startsWith("Strict") && i % 2) values[1] = x;
    for (let fail = 0; fail <= 2 * arity; fail++) {
      const trace = [];
      function probe(id) {
        trace.push(`Evaluate(${id})`);
        if (fail === 2 * id + 1) throw null;
        return { get x() {
          trace.push(`Get(${id})`);
          if (fail === 2 * id + 2) throw undefined;
          return values[id];
        }};
      }
      let result;
      try {
        result = `Ok(${name(js(probe))})`;
      } catch (error) {
        if (error !== null && error !== undefined) throw error;
        result = `Err(${name(error)})`;
      }
      const args = values.map((v, id) => {
        if (fail === 2 * id + 1) return `Probe::fail(${id}, Null)`;
        const answer = fail === 2 * id + 2 ? "Err(Undefined)" : `Ok(${name(v)})`;
        return `Probe::access(${id}, ${answer})`;
      });
      const tree = `${op}(${args.map(a => `Input(${a})`).join(", ")})`;
      let proof;
      if (op.startsWith("Strict") && !fail) {
        const j = samples.findIndex(y => Object.is(values[1], y));
        const lemma = op === "StrictEq" ? "observed_eq" : "observed_ne";
        proof = `${lemma}(v${i}, v${j}, pair_${j}_${i})`;
      }
      expect(`run_${op}_${i}_${fail}`, `observe(${tree})`, `(${result}, [${trace.join(", ")}])`, proof);
    }
  }
}

let report;
if (process.argv.length > 2) {
  if (process.argv.length !== 4 || process.argv[2] !== "--test262") {
    throw new Error("usage: node scripts/ecma-import/compare.mjs [--test262 <checkout>]");
  }
  const { observeTest262 } = await import("./test262.mjs");
  const identities = new Map(), strings = new Map();
  function value(x) {
    if (!identities.has(x)) identities.set(x, identities.size);
    const term = literal(x, identities.get(x));
    if (typeof x !== "string") return term;
    // Share the proof that each code unit and the length fit their bounds.
    if (!strings.has(x)) {
      const name = `text_${strings.size}`;
      lines.push(`fn ${name} → Value { ${term} }`);
      strings.set(x, name);
    }
    return strings.get(x);
  }
  report = observeTest262(process.argv[3], (tag, x, y, expected) => {
    const lhs = value(x), rhs = value(y);
    const proof = expected ? `Value::object_is_iff(${lhs}, ${rhs}).mpr(Refl())` : "Refl()";
    expect(tag, `${lhs}.object_is(${rhs})`, expected, proof);
  });
}

const target = process.env.CARGO_TARGET_DIR ?? "target";
mkdirSync(join(target, "ecma"), { recursive: true });
const path = join(target, "ecma/node.hthr");
writeFileSync(path, lines.join("\n") + "\n");
const check = spawnSync("scripts/capped", [
  join(target, "release/heather"), "check", "--root", "examples/javascript", "--cache", join(target, "k1-cache"), path,
], { stdio: "inherit" });
if (check.error) throw check.error;
if (check.status !== 0) process.exit(check.status ?? 1);
console.log(`${count} equations agree with Node ${process.version} (${samples.length} sample values).`);
if (report) console.log(`Includes ${report}.`);
