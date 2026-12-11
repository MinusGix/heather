// The WASI preview-1 imports the Heather module asks for, for a page (or a
// worker, or Node) with no WASI of its own. The module is the elaborator:
// it reads no files, opens no sockets and spawns nothing, so the host owes
// it only a clock, randomness, an empty environment and somewhere to write
// stderr (a panic's message). Every other call answers ENOSYS
// (issues/wasm-build.md; docs/infrastructure/web-build-design.md).

const ESUCCESS = 0;
const EBADF = 8;
const EINVAL = 28;
const ENOSYS = 52;

export class ProcExit extends Error {
  constructor(code) {
    super(`the module exited with code ${code}`);
    this.code = code;
  }
}

// `onOutput(fd, text)` receives what the module writes to stdout (1) and
// stderr (2).
export function wasiImports(getMemory, onOutput = () => {}) {
  const view = () => new DataView(getMemory().buffer);
  const bytes = () => new Uint8Array(getMemory().buffer);
  const decoders = new Map();
  const decode = (fd, chunk) => {
    if (!decoders.has(fd)) decoders.set(fd, new TextDecoder());
    return decoders.get(fd).decode(chunk, { stream: true });
  };
  const started = typeof performance !== 'undefined' ? performance.now() : 0;
  const nowNs = (clock) => {
    // 0: realtime, 1: monotonic (and the CPU-time clocks, which a page
    // cannot read; the monotonic clock is an upper bound for them).
    const ms = clock === 0 ? Date.now() : (typeof performance !== 'undefined' ? performance.now() - started : Date.now());
    return BigInt(Math.round(ms * 1e6));
  };

  const imports = {
    args_sizes_get(argc, argvBufSize) {
      view().setUint32(argc, 0, true);
      view().setUint32(argvBufSize, 0, true);
      return ESUCCESS;
    },
    args_get() {
      return ESUCCESS;
    },
    environ_sizes_get(count, size) {
      view().setUint32(count, 0, true);
      view().setUint32(size, 0, true);
      return ESUCCESS;
    },
    environ_get() {
      return ESUCCESS;
    },
    clock_res_get(_clock, out) {
      view().setBigUint64(out, 1000n, true);
      return ESUCCESS;
    },
    clock_time_get(clock, _precision, out) {
      view().setBigUint64(out, nowNs(clock), true);
      return ESUCCESS;
    },
    random_get(buf, len) {
      const target = bytes().subarray(buf, buf + len);
      // getRandomValues takes at most 64 KiB at a time.
      for (let at = 0; at < len; at += 65536) {
        crypto.getRandomValues(target.subarray(at, Math.min(len, at + 65536)));
      }
      return ESUCCESS;
    },
    fd_write(fd, iovs, iovsLen, written) {
      if (fd !== 1 && fd !== 2) return EBADF;
      const v = view();
      let total = 0;
      let text = '';
      for (let i = 0; i < iovsLen; i++) {
        const ptr = v.getUint32(iovs + i * 8, true);
        const len = v.getUint32(iovs + i * 8 + 4, true);
        text += decode(fd, bytes().slice(ptr, ptr + len));
        total += len;
      }
      v.setUint32(written, total, true);
      if (text) onOutput(fd, text);
      return ESUCCESS;
    },
    fd_fdstat_get(fd, out) {
      if (fd > 2) return EBADF;
      const v = view();
      // A character device with no rights restrictions worth stating.
      v.setUint8(out, 2);
      v.setUint16(out + 2, 0, true);
      v.setBigUint64(out + 8, 0n, true);
      v.setBigUint64(out + 16, 0n, true);
      return ESUCCESS;
    },
    // No preopened directories: the module sees no filesystem.
    fd_prestat_get() {
      return EBADF;
    },
    fd_prestat_dir_name() {
      return EBADF;
    },
    fd_close() {
      return ESUCCESS;
    },
    fd_seek() {
      return EBADF;
    },
    fd_read() {
      return EBADF;
    },
    sched_yield() {
      return ESUCCESS;
    },
    poll_oneoff() {
      return ENOSYS;
    },
    proc_exit(code) {
      throw new ProcExit(code);
    },
    proc_raise() {
      return ENOSYS;
    },
  };
  // Whatever else a build of the module imports answers ENOSYS rather than
  // failing instantiation: `std` links calls it never makes here.
  return new Proxy(imports, {
    get(target, name) {
      if (name in target) return target[name];
      return () => (name === 'path_open' ? EBADF : ENOSYS);
    },
  });
}

// The `wasi_snapshot_preview1` import object for `module`, naming every
// function it imports (a Proxy is not enough for `WebAssembly.instantiate`,
// which reads each import by name from a plain object).
//
// `heather` is the module's own imports (`crates/web/src/exports.rs`):
// `interrupted`, from `own.interrupted` or answering "no".
export function importObject(module, getMemory, onOutput, own = {}) {
  const wasi = wasiImports(getMemory, onOutput);
  const preview1 = {};
  const heather = {};
  for (const imp of WebAssembly.Module.imports(module)) {
    if (imp.module === 'wasi_snapshot_preview1' && imp.kind === 'function') {
      preview1[imp.name] = (...args) => wasi[imp.name](...args);
    } else if (imp.module === 'heather' && imp.kind === 'function') {
      heather[imp.name] = own[imp.name] ?? (() => 0);
    }
  }
  return { wasi_snapshot_preview1: preview1, heather };
}

export { EINVAL };
