---
title: Keep RSP aligned across a call to a C import
status: closed
labels: [k1,x86,native]
area: heather-in-heather
milestone: [hih-foreign-code]
created: 2026-12-30
updated: 2026-12-30
---

On master `ed0f35c885552dd9f7a4975a6ac0986183bea81e` a
System V AMD64 caller can deliver the correct argument and get
the correct answer back while breaking the callee's stack alignment.

```heather
import std::word;

extern C fn from_c as "compressBound_z"(n: u64) → u64;

fn checked_bound(n: u64) → u64 { from_c(n) }
```

Export `checked_bound` as an object. Its first instruction is CALL,
followed by RET. On entry RSP is eight modulo sixteen. The nested
CALL must run at residue zero. The callee gets the wrong residue,
even when it is a perfectly ordinary C definition obeying the ABI.

Linking an observer with a 16-byte aligned automatic array ahead of
zlib's `compressBound_z` showed a residue of eight on all 139,120
ordinary calls across GCC 14, 15, 16 and Clang 22. Direct C calls
and explicit realignment in C gave zero. Every numerical result was
right. A second import returning `Bool` routes through an extra
postcondition check. All 1,024 calls from Heather gave residue eight
there too. The two C wrappers, four compilers each, made eight failing
alignment tests and zero result failures.

The [register plan](../lib/native/machine/program.hthr) and the
[fallback](../lib/native/machine/routine.hthr) both choose an amount of
stack space. The return word and any incoming stack arguments must
be located using the padded amount. An internal call can reach a C
import through an arbitrary number of further calls. Padding only
the last routine is insufficient.

**Done when** the compiler keeps a System V caller aligned through
both routes, preserves stacked arguments, and tests the residue at
the receiving end of a real call. See [[runtime-extern-c-abi]].

## Log

- 2026-12-30: The [frame size](../lib/native/machine/routine.hthr) includes the
  alignment word in both paths before placing incoming stack arguments.
  The default plan proves an odd frame for word code containing a call.
  The machine frame invariant and entry residue then give an aligned RSP
  in the body. Custom plans still have their own obligations.

  [The test](../crates/k1-cli/tests/extern_c.rs) observes four receiving
  entries in assembly. Master at ed0f35c88555 gave 8, 0, 34359739239
  and 34359738496. With the change the results are 0, 1, 871 and 128.
  The last two include the first, seventh and eighth arguments with and
  without a permutation. Both aligned-array observers also pass on all
  four compilers, with zero numerical mismatches. The stack cost for
  the Fibonacci example is now four words per level.
