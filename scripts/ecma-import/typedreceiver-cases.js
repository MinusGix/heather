// Property key conversion is the identity on a String. The receiver
// starts with no own property even when it is non-extensible.
function typedreceiverCase([type, key, frozen, throws]) {
  const a = new globalThis[type](0);
  const receiver = frozen ? Object.preventExtensions({}) : {};
  let calls = 0;
  const value = {
    valueOf() {
      calls++;
      if (throws) throw null;
      return type === "BigInt64Array" ? 1n : 1;
    },
  };
  let result;
  try {
    result = Reflect.set(a, key, value, receiver);
  } catch (error) {
    if (error !== null) throw error;
    result = "throw null";
  }
  return [result, calls, Object.hasOwn(receiver, key)];
}
