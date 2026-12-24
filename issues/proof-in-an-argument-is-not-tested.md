---
title: A precondition isn't tested any more once it is a field of an argument
status: open
labels: [native,safety]
area: heather-in-heather
milestone: [nc-machine]
created: 2026-12-24
updated: 2026-12-24
---

`matmul_32` in `bench/programs/matmul` took three lists, with `room: 1024 <= len(to)` and the like as parameters. `heather build` tested these at each call from C. Now it takes `Rows<u32, 32, 32>`,
which has the proof inside:

```heather
struct Rows<K, m: ℕ, n: ℕ> {
    items: List<K>,
    full: m * n <= len(items),
}
```

The test is gone, and the command says instead:

    Assumed about the caller:
      matmul_32: … a: Rows<u32, 32, 32>, with a proof in it that isn't passed; …

So the better type makes the function less safe to call. A caller in C who passes 1000 items gets no trap, and the code reads behind them.

`full` is as easy to decide as the parameter was: the length is in a register, and `m * n` is a number that is known. A proof in a field could be tested like one in a parameter, whenever `by read` finds a test for its
type that reads only the other fields. "A proof inside of an argument" is listed as assumed in [who makes sure of a precondition](../docs/native/compiler-design.md#who-makes-sure-of-a-precondition), with
`struct Digit { value: u64, small: value < 10 }` as the example, which could be tested too.

## Done when

`heather build bench/programs/matmul/matmul.hthr --export matmul_32` lists the three lengths under "Tested at each call".
