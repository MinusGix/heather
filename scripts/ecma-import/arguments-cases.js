// This file is a sloppy script. Each wrapper must capture its own
// arguments object and its own parameter, including the duplicate cases.
function argumentsCase([header, count, key, edits, away]) {
  function run(args, read, write) {
    write(11n);
    const other = {};
    const receiver = away ? other : args;
    function get() { return this === other ? 31n : 30n; }
    function set(_) { write(19n); }
    const changes = {
      empty: {}, value: { value: 23n }, undef: { value: undefined },
      pin: { configurable: false }, reopen: { configurable: true },
      lock: { writable: false }, unlock: { writable: true },
      override: { value: 23n, writable: false }, clear: { value: undefined, writable: false },
      hide: { enumerable: false }, show: { enumerable: true },
      fixed: { value: 23n, writable: false, configurable: false },
      access: { get, set }, getter: { get }, setter: { set }, silent: { get: undefined, set: undefined },
    };
    function value(v) {
      if (v === undefined) return "u";
      if (typeof v !== "bigint") throw new Error("unexpected argument value");
      return String(v);
    }
    function own(object) {
      const d = Reflect.getOwnPropertyDescriptor(object, key);
      if (!d) return null;
      if ("value" in d) return [value(d.value), d.writable, d.enumerable, d.configurable];
      if ((d.get !== undefined && d.get !== get) || (d.set !== undefined && d.set !== set))
        throw new Error("unexpected accessor identity");
      return ["accessor", d.get === get, d.set === set, d.enumerable, d.configurable];
    }
    const before = value(Reflect.get(args, key, receiver));
    const results = edits.map(edit => {
      if (edit === "drop") return Reflect.deleteProperty(args, key);
      if (edit === "put") return Reflect.set(args, key, 17n);
      if (!Object.prototype.hasOwnProperty.call(changes, edit)) throw new Error("unknown edit");
      return Reflect.defineProperty(args, key, changes[edit]);
    });
    const during = value(read());
    const snapshot = own(args);
    write(12n);
    const after = value(Reflect.get(args, key, receiver));
    const written = Reflect.set(args, key, 13n, receiver);
    return [before, results, during, snapshot, after, written, value(read()), own(args), own(other)];
  }
  const callee = {
    Single(x) { return run(arguments, () => x, v => x = v); },
    Twice: function (x, x) { return run(arguments, () => x, v => x = v); },
    Right(y, x) { return run(arguments, () => x, v => x = v); },
    Left(x, y) { return run(arguments, () => x, v => x = v); },
    FirstOfThree(x, y, z) { return run(arguments, () => x, v => x = v); },
    BeforeLast: function (x, x, y) { return run(arguments, () => x, v => x = v); },
    Apart: function (x, y, x) { return run(arguments, () => x, v => x = v); },
    StrictFn(x) { "use strict"; return run(arguments, () => x, v => x = v); },
    Defaulted(x = 1n) { return run(arguments, () => x, v => x = v); },
    RestFn(x, ...y) { return run(arguments, () => x, v => x = v); },
  }[header];
  return callee(...[7n, 8n, 9n].slice(0, count));
}
