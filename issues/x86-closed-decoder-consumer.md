---
title: Reuse the result of decoding fixed bytes in an execution proof
status: open
labels: [x86,performance,k1]
area: language
milestone: [hih-foreign-code]
created: 2026-12-31
updated: 2026-12-31
---

[The GCC guard](../examples/c/move/gcc_guard.hthr) is an eight-instruction
path through a block of sixteen instructions, with two branches.
[The decoder](../examples/c/object/decoded_line.hthr) can supply the
instruction term from the bytes alone. Both vendors' decodes check.
Using the result in `Program::run` reaches the elaboration limit in
`test_sysv`. Supplying a concrete instruction and the checked equation
that the same decoder returns it lets exactly the same proof finish.

## Reproduce

From the checkout root, use a fresh scratch directory and the release
CLI on the path. The middle check is the one expected to fail.

```sh
p=target/c-plain-decoder
mkdir -p "$p"
cp examples/c/move/gcc_guard.hthr "$p/"
sed 's/self::start/examples::c::move::start/' examples/c/move/gcc_math.hthr > "$p/gcc_math.hthr"
sed -E 's/hint\((b"[^"]*"), .*\),$/line(\1, Triv),/' examples/c/move/gcc_prefix.hthr > "$p/gcc_prefix.hthr"
heather check --root . "$p/gcc_prefix.hthr"
heather check --root . --profile "$p/plain.json" --watch test_sysv "$p/gcc_guard.hthr"
cp examples/c/move/gcc_prefix.hthr "$p/"
heather check --root . --profile "$p/hints.json" --watch test_sysv "$p/gcc_guard.hthr"
```

At `86f2787a3` the plain module checked 127 example declarations and
16,687 library declarations. The guard failed at line 27.
`scripts/perf`'s breakdown of the watched declaration shows three
attempts, about 9.6 million elaborator steps each and 28.7 million
in total. The hinted version takes 8.1 million steps in one attempt.
The individual queries in the latter include the symbolic comparison
and the stop list. The totals include retries. They don't establish
that a particular cache is missing.

## Acceptance

Both versions should check at the ordinary budget, with no requirement
that a consumer write the normal form of each closed instruction by
hand. The instruction and byte sequence must still agree under
`Code::decoded`. Keep the tests which change a register, an immediate
or a branch in [the original object](../examples/c/move_code.py).
Measure the cost in this proof and the setup or word path as well.
Related work on the older execution relation is in
[[x86-block-normal-execution-proof-fuel]]. The consumer here is part
of [[foreign-binary-contracts]].
