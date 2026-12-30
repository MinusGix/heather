// Use decimal strings for the payloads in both directions. Echo the two
// operands so conversion errors cannot look like arithmetic disagreements.
function bigdivisionCase([left, right]) {
    const x = BigInt(left), y = BigInt(right);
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
    return [String(x), String(y), observe(() => x / y), observe(() => x % y)];
}
