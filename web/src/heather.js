// The Heather module's exports as a JavaScript API: one instance of
// `crates/web` (its `src/host.rs` is the other side of this protocol).
//
// Strings cross the boundary as UTF-8 in the module's own buffers: a request
// is written to the buffer `heather_input(len)` hands out, an answer (JSON)
// is read from `heather_output()`. The module traps on a panic or a stack
// overflow; after that the instance is unusable, so `HeatherHost` (below)
// keeps the requests that set its state and replays them on a fresh one.

import { ProcExit, importObject } from './wasi.js';

const encoder = new TextEncoder();
const decoder = new TextDecoder();

export class Heather {
  // `module` is a compiled `WebAssembly.Module` (compile once, instantiate
  // as often as a trap needs).
  //
  // `interrupt`, an `Int32Array` over a `SharedArrayBuffer`, lets another
  // thread stop a running check: nonzero in its first element asks every
  // check to stop soon, answering a report with `interrupted: true`. Whoever
  // sets it clears it before the next check. (A function answering a
  // number is asked instead, for tests.)
  static async instantiate(module, { onOutput, interrupt } = {}) {
    let memory = null;
    const asked = typeof interrupt === 'function' ? interrupt : () => Atomics.load(interrupt, 0);
    const own = interrupt ? { interrupted: asked } : {};
    const imports = importObject(module, () => memory, onOutput, own);
    const instance = await WebAssembly.instantiate(module, imports);
    memory = instance.exports.memory;
    // A reactor (a library built for WASI) initializes its runtime once.
    if (instance.exports._initialize) instance.exports._initialize();
    if (interrupt) instance.exports.heather_watch_interrupt(1);
    return new Heather(instance);
  }

  constructor(instance) {
    this.exports = instance.exports;
  }

  #write(...parts) {
    const encoded = parts.map((part) => encoder.encode(part));
    const total = encoded.reduce((n, part) => n + part.length, 0);
    const ptr = this.exports.heather_input(total);
    const target = new Uint8Array(this.exports.memory.buffer, ptr, total);
    let at = 0;
    for (const part of encoded) {
      target.set(part, at);
      at += part.length;
    }
    return encoded[0].length;
  }

  // `name` as UTF-8, then `bytes` as they are; the name's length.
  #writeBytes(name, bytes) {
    const encoded = encoder.encode(name);
    const ptr = this.exports.heather_input(encoded.length + bytes.length);
    const target = new Uint8Array(this.exports.memory.buffer, ptr, encoded.length + bytes.length);
    target.set(encoded, 0);
    target.set(bytes, encoded.length);
    return encoded.length;
  }

  #read(len) {
    const ptr = this.exports.heather_output();
    return JSON.parse(decoder.decode(new Uint8Array(this.exports.memory.buffer, ptr, len)));
  }

  version() {
    return this.#read(this.exports.heather_version());
  }

  setFile(name, src) {
    this.exports.heather_set_file(this.#write(name, src));
  }

  removeFile(name) {
    this.#write(name);
    this.exports.heather_remove_file();
  }

  // A semantic image of module `name` (a `Uint8Array`, as `heather
  // web-bundle` ships it): replayed in place of elaborating the module when
  // it is an image of the source the session holds, and re-checked in the
  // kernel all the same.
  setImage(name, bytes) {
    this.exports.heather_set_image(this.#writeBytes(name, bytes));
  }

  // The modules `name` imports, as the bundle's manifest resolved them.
  setImports(name, imports) {
    this.exports.heather_set_imports(this.#write(name, imports.join('\n')));
  }

  // How the last check loaded each import: `[{ module, replayed, refused }]`.
  loads() {
    return this.#read(this.exports.heather_loads());
  }

  clear() {
    this.exports.heather_clear();
  }

  // Check a module the session holds.
  check(name) {
    this.#write(name);
    return this.#read(this.exports.heather_check());
  }

  // Check `src` as module `name`, its imports from the session.
  checkText(name, src) {
    return this.#read(this.exports.heather_check_text(this.#write(name, src)));
  }

  loadWorld(src) {
    this.#write(src);
    return this.#read(this.exports.heather_load_world());
  }

  checkLevel(index, body) {
    this.#write(body);
    return this.#read(this.exports.heather_check_level(index));
  }

  // The goal at UTF-16 offset `at` of the last text checked (a level's
  // assembled text), or null: read from the check's info tree, no new check.
  goalAt(at) {
    return this.#read(this.exports.heather_goal_at(at));
  }

  // The type of the innermost expression at UTF-16 offset `at`, or null.
  typeAt(at) {
    return this.#read(this.exports.heather_type_at(at));
  }
}

// A `Heather` that survives its module trapping: the state-setting calls
// are remembered and replayed on a fresh instance, and the call that trapped
// answers a report saying so instead of throwing.
export class HeatherHost {
  static async create(module, { onOutput, interrupt } = {}) {
    const host = new HeatherHost(module, onOutput, interrupt);
    await host.#restart();
    return host;
  }

  constructor(module, onOutput, interrupt) {
    this.module = module;
    this.interrupt = interrupt;
    this.onOutput = onOutput ?? (() => {});
    this.files = new Map();
    this.images = new Map();
    this.imports = new Map();
    this.world = null;
    this.stderr = '';
  }

  async #restart() {
    this.heather = await Heather.instantiate(this.module, {
      interrupt: this.interrupt,
      onOutput: (fd, text) => {
        if (fd === 2) this.stderr = (this.stderr + text).slice(-4000);
        this.onOutput(fd, text);
      },
    });
    for (const [name, src] of this.files) this.heather.setFile(name, src);
    for (const [name, imports] of this.imports) this.heather.setImports(name, imports);
    for (const [name, bytes] of this.images) this.heather.setImage(name, bytes);
    if (this.world !== null) this.heather.loadWorld(this.world);
  }

  async #guard(call) {
    this.stderr = '';
    try {
      return call(this.heather);
    } catch (error) {
      const trapped = error instanceof WebAssembly.RuntimeError || error instanceof ProcExit || error instanceof RangeError;
      if (!trapped) throw error;
      await this.#restart();
      const why = this.stderr.trim() || String(error.message ?? error);
      return crashReport(why);
    }
  }

  version() {
    return this.heather.version();
  }

  setFile(name, src) {
    this.files.set(name, src);
    this.heather.setFile(name, src);
  }

  removeFile(name) {
    this.files.delete(name);
    this.heather.removeFile(name);
  }

  setImage(name, bytes) {
    this.images.set(name, bytes);
    this.heather.setImage(name, bytes);
  }

  setImports(name, imports) {
    this.imports.set(name, imports);
    this.heather.setImports(name, imports);
  }

  loads() {
    return this.heather.loads();
  }

  // The library `heather web-bundle` wrote under `base` (a URL or path
  // prefix ending in `/`), read with `read(path, binary)`: its sources,
  // resolved imports and images. Resolves to the module count, or 0 when
  // there is no bundle.
  async loadLibrary(read, base = 'library/') {
    let manifest;
    try {
      manifest = JSON.parse(await read(`${base}library.json`, false));
    } catch {
      return 0;
    }
    await Promise.all(manifest.modules.map(async (m) => {
      const [src, image] = await Promise.all([
        read(base + m.source, false),
        m.image ? read(base + m.image, true) : null,
      ]);
      this.setFile(m.name, src);
      this.setImports(m.name, m.imports ?? []);
      if (image) this.setImage(m.name, image);
    }));
    return manifest.modules.length;
  }

  clear() {
    this.files.clear();
    this.images.clear();
    this.imports.clear();
    this.heather.clear();
  }

  loadWorld(src) {
    this.world = src;
    return this.heather.loadWorld(src);
  }

  check(name) {
    return this.#guard((h) => h.check(name));
  }

  checkText(name, src) {
    return this.#guard((h) => h.checkText(name, src));
  }

  checkLevel(index, body) {
    return this.#guard((h) => h.checkLevel(index, body));
  }

  // Queries of the last check: after a trap there is none, so null.
  async goalAt(at) {
    try {
      return this.heather.goalAt(at);
    } catch {
      return null;
    }
  }

  async typeAt(at) {
    try {
      return this.heather.typeAt(at);
    } catch {
      return null;
    }
  }
}

function crashReport(message) {
  const at = { byte: 0, utf16: 0, line: 1, column: 1 };
  return {
    ok: false,
    crashed: true,
    solved: false,
    modules: [],
    diagnostics: [{
      severity: 'error',
      module: '',
      start: at,
      end: at,
      message: `Heather stopped unexpectedly (an internal error; the session was restarted):\n${message}`,
      lint: null,
      goals: [],
    }],
  };
}
