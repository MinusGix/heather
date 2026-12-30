// Convert the BigInt exactly once per input or neighbor. All four
// predicates see the same Number, including infinities on overflow.
function integerCase(decimal) {
  const n = BigInt(decimal);
  const x = Number(n);
  return [
    Number.isFinite(x), Number.isInteger(x), Number.isNaN(x), Number.isSafeInteger(x),
    Number(n - 1n) === x || x === Number(n + 1n),
  ];
}
