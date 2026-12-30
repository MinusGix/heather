// Echo both operands so parser and rendering issues are visible too.
function bigshiftCase([left, count]) {
    const x = BigInt(left), k = BigInt(count);
    function observe(operation) {
        try {
            const result = operation();
            if (typeof result !== "bigint") return "unexpected result type";
            return String(result);
        } catch (error) {
            if (error instanceof RangeError) return "RangeError";
            if (error instanceof TypeError) return "TypeError";
            throw error;
        }
    }
    return [String(x), String(k), observe(() => x << k), observe(() => x >> -k), observe(() => x >>> k)];
}
