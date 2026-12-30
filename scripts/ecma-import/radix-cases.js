// Cross-check the compact expression and the full decimal input before
// invoking the formatter. Do not use toString to generate either input.
function radixCase([kind, negative, base, a, k, b, integer]) {
    let n = BigInt(a) * BigInt(base) ** BigInt(k) + BigInt(b);
    if (negative) n = -n;
    if (n !== BigInt(integer)) throw new Error("radix input disagrees with decimal");
    return [kind, negative, base, a, k, b, integer, n.toString(base)];
}
