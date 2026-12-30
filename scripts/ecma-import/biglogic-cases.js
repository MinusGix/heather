// Keep every bit in transit, including the sign of each operand.
function biglogicCase([left, right]) {
    const x = BigInt(left), y = BigInt(right);
    return [x, y, x & y, x | y, x ^ y].map(value => {
        if (typeof value !== "bigint") throw new Error("expected a BigInt");
        return String(value);
    });
}
