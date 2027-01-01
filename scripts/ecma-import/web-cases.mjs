// Optional engine comparison. Install puppeteer-core under target/ecma/browser.
// Each observation gets a fresh same-origin about:blank document.
import { createRequire } from "node:module";
import { readFileSync } from "node:fs";
import { resolve } from "node:path";

const { default: puppeteer } = createRequire(resolve("target/ecma/browser/package.json"))("puppeteer-core");

function run({ assignments, tests, cases, source, fixture }) {
  function fresh(f) {
    const frame = document.createElement("iframe");
    document.body.append(frame);
    try {
      return f(frame.contentWindow);
    } finally {
      frame.remove();
    }
  }

  if (cases && ["disposal", "declaration", "modules", "namespaces"].includes(fixture)) {
    // A callback can reject or resume after several awaits. Removing
    // the realm after the initial call would lose those continuations.
    return (async () => {
      const observations = [];
      for (const input of cases) {
        const frame = document.createElement("iframe");
        document.body.append(frame);
        try {
          observations.push(await frame.contentWindow.Function(source)()(input));
        } finally {
          frame.remove();
        }
      }
      return { observations };
    })();
  }

  if (cases && fixture === "identifiermodule") {
    // Keep the fresh realm alive for the entire import. Each module is
    // a distinct local blob and has no imports of its own.
    return (async () => {
      const observations = [];
      for (const [kind, text] of cases) {
        if (kind !== "module") throw new Error("expected a module");
        const frame = document.createElement("iframe");
        document.body.append(frame);
        const url = URL.createObjectURL(new Blob([text], {type: "text/javascript"}));
        try {
          observations.push(await frame.contentWindow.Function(source)()(url));
        } finally {
          URL.revokeObjectURL(url);
          frame.remove();
        }
      }
      return { observations };
    })();
  }

  if (cases) {
    const observations = cases.map(input => fresh(realm => realm.Function(source)()(input)));
    return { observations };
  }

  function documentCase(realm, input) {
    const doc = realm.document;
    const all = doc.all;
    const image = doc.createElement("img");
    image.name = "all";
    function tag(x) {
      // An actual HTMLAllCollection would otherwise look like undefined in JSON.
      if (x === undefined) return "undefined";
      if (x === all) return "collection";
      if (x === image) return "image";
      if (x === true) return "true";
      if (x === null) return "null";
      throw new Error("Unknown document.all result");
    }

    if (!input) {
      const proto = Object.getOwnPropertyDescriptor(realm.Document.prototype, "all");
      // Reflect.apply checks IsCallable before getting the arguments' length.
      // A throwing length getter avoids calling the target.
      const token = {};
      let callable;
      try {
        Reflect.apply(all, null, { get length() { throw token; } });
        throw new Error("unexpected normal return from Reflect.apply");
      } catch (e) {
        if (e !== token && !(e instanceof TypeError)) throw e;
        callable = e === token;
      }
      const facts = {
        type: typeof all,
        callable,
        truth: Boolean(all),
        strict: all === undefined,
        nullish: (all ?? true) === true,
        repeated: doc.all === all,
        own: Object.hasOwn(doc, "all"),
        descriptor: [typeof proto.get === "function", proto.set !== undefined, proto.enumerable, proto.configurable],
        bareDirect: tag(proto.get.call(doc)),
        set: Reflect.set(doc, "all", true),
        afterSet: tag(doc.all),
      };
      doc.body.append(image);
      const named = Object.getOwnPropertyDescriptor(doc, "all");
      Object.assign(facts, {
        namedType: typeof doc.all,
        namedOwn: Object.hasOwn(doc, "all"),
        namedDescriptor: [tag(named.value), named.writable, named.enumerable, named.configurable],
        namedGet: tag(doc.all),
        direct: tag(proto.get.call(doc)),
        namedSet: Reflect.set(doc, "all", true),
        afterNamedSet: tag(doc.all),
      });
      image.remove();
      facts.revealed = tag(doc.all);
      return facts;
    }

    const [op, scene, strict, throws] = input;
    if (!["=", "&&=", "||=", "??="].includes(op)) throw new Error("bad operator");
    if (scene === "Image" || scene === "RemoveImage") doc.body.append(image);
    const target = scene === "Box" ? { all } : doc;
    let calls = 0;
    function right() {
      calls++;
      if (scene === "AddImage") doc.body.append(image);
      if (scene === "RemoveImage") image.remove();
      if (throws) throw null;
      return true;
    }
    const assign = realm.Function("target", "right",
      (strict ? '"use strict";' : '') + `return target.all ${op} right();`);
    let result;
    try {
      result = ["ok", tag(assign(target, right))];
    } catch (e) {
      if (e !== null && !(e instanceof realm.TypeError)) throw e;
      result = ["throw", e === null ? "null" : "TypeError"];
    }
    const after = tag(target.all);
    image.remove();
    return [result, calls, after, tag(doc.all)];
  }

  const facts = fresh(realm => documentCase(realm));
  const observations = assignments.map(input => fresh(realm => documentCase(realm, input)));
  const answers = tests.map(source => fresh(realm => {
    let result;
    realm.print = text => { result = text; };
    realm.addEventListener("error", event => { result = event.message; });
    const script = realm.document.createElement("script");
    script.text = source;
    realm.document.body.append(script);
    if (typeof result !== "string") throw new Error("no Test262 result");
    return result;
  }));
  return { facts, observations, answers };
}

const [engine, executable] = process.argv.slice(2);
const browser = await puppeteer.launch({ browser: engine, executablePath: resolve(executable), headless: true });
try {
  const page = await browser.newPage();
  let batch = "";
  for await (const chunk of process.stdin.setEncoding("utf8")) batch += chunk;
  const inputs = JSON.parse(batch);
  const html = "<!DOCTYPE html><title>Heather web comparison</title><body></body>";
  if (["memory", "views", "typedcreate", "reflectid"].includes(inputs.fixture)) {
    // A secure, isolated context for SharedArrayBuffer, still offline.
    // Fulfil the single document request here. No web server is needed.
    const url = "https://heather.invalid/";
    await page.setRequestInterception(true);
    page.on("request", request => request.url() === url && request.isNavigationRequest()
      ? request.respond({
        status: 200, contentType: "text/html", body: html,
        headers: {
          "Cross-Origin-Opener-Policy": "same-origin",
          "Cross-Origin-Embedder-Policy": "require-corp",
        },
      })
      : request.abort());
    // Firefox reports NS_ERROR_OFFLINE before even intercepting a
    // navigation. Enter offline mode once the response is installed.
    await page.goto(url);
    await page.setOfflineMode(true);
    if (!await page.evaluate(() => globalThis.crossOriginIsolated)) {
      throw new Error("SharedArrayBuffer requires a cross-origin isolated context");
    }
  } else {
    await page.setOfflineMode(true);
    await page.setContent(html);
  }
  if (inputs.cases) {
    const name = inputs.fixture;
    if (!["private", "stage", "numeric", "round", "webint", "key", "collection", "unicode", "access", "integer", "bigwidth", "bigentry", "bigdivision", "bigshift", "biglogic", "numberword", "mathround", "radix", "decgap", "wrapper", "encoding", "opaque", "form", "element", "cast", "castsearch", "endian", "wideorder", "memory", "views", "viewcopy", "typedcreate", "typedreceiver", "reflectid", "typedcopy", "typeddefine", "publicdefine", "descriptorpair", "publiclookup", "selfdefine", "keyorder", "clone", "shrink", "ownkey", "ownership", "arguments", "iterator", "generator", "disposal", "declaration", "modules", "namespaces", "literal", "stringiter", "enumeration", "directive", "parameter", "identifier", "identifiermodule", "sweep", "local", "block"].includes(name)) throw new Error("Unknown fixture");
    inputs.source = readFileSync(new URL(name + "-cases.js", import.meta.url), "utf8") + "\nreturn " + name + "Case;";
  }
  const observations = await page.evaluate(run, inputs);
  console.log(JSON.stringify({ version: await browser.version(), ...observations }));
} finally {
  await browser.close();
}
