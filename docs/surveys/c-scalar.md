# What the compiler may return for an integer expression

Can a function do something that would overflow in C and still be
correct? Both compilers do exactly this in the Linux build of
[libuv 1.52.1](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/unix/core.c#L1518).

```c
int uv_translate_sys_error(int sys_errno) {
  return sys_errno <= 0 ? sys_errno : -sys_errno;
}
```

```text
89 f8        mov    eax,edi
f7 d8        neg    eax
0f 49 c7     cmovns eax,edi
c3           ret
```

C evaluates the negation only for positive inputs. The machine negates
**every** input. On `INT_MIN` the bit pattern stays `0x80000000`, the
overflow flag is set, and the sign flag is also set. `CMOVNS` leaves
EAX alone. The function returns precisely the value promised by the
other arm. It is important to model the selected C operand and the
instruction flags separately.

For a comparison with the [Windows switch](c-libuv-dispatch.md), we
used the same Linux calls. The numeric answers agree exactly on all
nonpositive inputs and 4094.

[Changing one line](c-identical-objects.md) preserved this machine
behavior while losing a defined input. That example separates
replacement of a source function from reuse of a specific executable.

## From expanded input to the caller's result

[Run the example](../../examples/c/README.md#compare-32-bit-expressions).
The checker has three distinct jobs.

1. [Read the expression](../../examples/c/scalar/read.hthr). The
   named parameters, selected typedefs, literals, precedence, unary
   and binary operators, conditionals and full return statement have
   to parse from the emitted bytes. Clang proposes a tree for the
   selected fragments. Heather checks that its own reader gets that
   exact tree. The tree is a short name for the parsed expression.
   Substituting all the parser reductions into the bit-vector proof
   hit the 4,000-level term depth limit even on this example.
2. [Follow the object](../../examples/c/scalar/contract.hthr). Read
   the symbol, section, bounds, relocations and instruction bytes in
   the ELF or COFF file. Check decoding and symbolic execution for
   every allowed argument word, arbitrary high register bits and
   unspecified arithmetic flags. Even on inputs that have no C
   result the certificate proves a return with unchanged memory and
   vectors and the required registers preserved. If C yields a
   value, the low 32 bits of the machine answer must equal it.
   [The machine theorem](../../examples/c/scalar/machine.hthr) uses
   the existing undisturbed-thread hypotheses.
3. [Follow a linked call](../../examples/c/scalar/site.hthr). Check
   the five bytes of a near call, its signed displacement and the
   actual destination bytes. Prove the write of the return word,
   the call, the result and control back at the next instruction,
   with a common load bias. The stack pointer returns to its
   original value. The saved return word can remain below it.

For a first run, the scanner selected all five of the following
definitions without naming any libuv symbol. It examined both release
builds of `src/unix/core.c` from the existing compilation databases
(GCC 14 and Clang 22, `-O3 -std=gnu11`). The first two constants
come from the platform headers.

| Function | Linux result, for both compilers |
| --- | --- |
| `uv__getiovmax` | 1,024 |
| `uv_cpumask_size` | 1,024 |
| `uv_get_osfhandle` | The first argument, through the checked `uv_os_fd_t` typedef |
| `uv_open_osfhandle` | The first argument, with the typedef in the parameter |
| `uv_translate_sys_error` | The input if nonpositive, otherwise its negation |

For each definition either compiler's code can supply the other
compiler's parsed contract on the same ABI. The check includes the
symbol and signedness of the result and parameters. All ten directions
replayed in one file (29,086 entries). In the [client](../../examples/c/scalar/observe.c)
GCC emitted eight direct call sites and Clang emitted five. Across
four links that gave 26 site proofs, replayed with the object
certificates in 29,215 entries. The four executables made 262,200
calls, including descriptor round trips on an open pipe and eight
boundary values per translator. Those runs test the build and the
client. The theorem quantifies over all inputs at each measured site.

## When only one replacement direction works

```c
int has_successor(int x) {
    return x + 1 > x;
}
```

[The same source file](../../examples/c/scalar/edge.c) was compiled at
`-O2` and at `-O2 -fwrapv` for Linux and Windows. GCC 14 and Clang 22
both emitted `b8 01 00 00 00 c3` in ordinary C mode, returning one.
With wrapping addition the answer is zero at `INT_MAX`. Each compiler
now compares the argument to `0x7fffffff` and sets the result byte on
inequality. The C argument register changes from EDI to ECX on Windows.

| Input | Ordinary C | With `-fwrapv` |
| --- | --- | --- |
| `INT_MAX - 1` | 1 | 1 |
| `INT_MAX` | Undefined | 0 |
| `INT_MIN` | 1 | 1 |

[The refinement relation](../../examples/c/scalar/refine.hthr)
requires that every defined original input stay defined and yield the same
result. The wrapped build can replace the ordinary one. The reverse
fails on `2147483647`. Changing only the claim on the original
instructions to wrapping semantics fails at the same input in the
machine proof. The [negative checks](../../examples/c/scalar_checks.py)
also reject claiming totality, swapping the comparison in the proposed
tree, moving the linked target by one byte or changing the first byte
of the linked callee. They require a rejection at the intended theorem.

The other three expressions exercise two signed parameters, unsigned
addition and bitwise XOR, and short-circuiting around a signed
negation. Of 32 bodies in eight objects, 28 are total and four have
both a checked defined and a checked undefined example. All 32
directions from ordinary to wrapping builds passed (two compilers
on each side, two ABIs, four functions). The arena replay checked
29,558 entries. The [second client](../../examples/c/scalar/boundaries.c)
made 4,194,744 calls across 16 executables. It skipped `INT_MAX` for
the ordinary `has_successor`. All 64 direct call sites replayed with
the object proofs in 29,801 entries. The Windows provider builds use
MinGW GCC or Clang targeting the MSVC ABI. Both client toolchains
link with MinGW and run under Wine. All four replays had zero axioms,
unfinished declarations and dependent declarations.

## Working with existing source and binaries

[Compare two imports](../../examples/c/README.md#compare-two-source-expressions)
even if there is no object. The [same rule](../../examples/c/scalar/inclusion.hthr)
serves both source and object proofs. An inclusion carries results from
the original to the replacement. Its use at an actual call requires
the reverse step in the proof, applying the revised machine's
certificate to the original caller's requirement.

When the inclusion fails, the solver may print candidate inputs.
[A separate check](../../examples/c/scalar/counter.hthr) computes the
two source evaluations on the proposed words and derives a contradiction
from the purported refinement. It distinguishes loss of definedness from
two unequal answers. The comparison requires a concrete defined input
to avoid vacuous success. A bad example or failure to prove the stronger
totality claim does not establish a disagreement.

For [a trusted compilation database and a linked image](../../examples/c/README.md#compare-32-bit-expressions)
we used the existing object from each entry. The [transfer rule](../../examples/c/scalar/invoke.hthr)
also handles a direct tail jump. A near CALL pushes a fresh continuation.
A JMP inherits its caller's return slot. The proofs place the measured
code at the indicated addresses, allow independent starting states and
high register bits, and quantify over all input words. For a tail jump
the return address can be any of the low 47-bit addresses. The comparison
checks each direction across every pair of corresponding transfers.

| Existing inputs | Transfers | Directions checked | Arena entries |
| --- | --- | ---: | ---: |
| Linux libuv, GCC and Clang, `uv_translate_sys_error` | Three CALLs | 4 | 29,463 |
| GCC, `has_successor`, ordinary to wrapping | Two CALLs | 1 | 29,451 |
| Windows, MinGW GCC and clang-cl, `lesser` | Two CALLs and two tail JMPs | 8 | 29,483 |
| [Edited libuv](c-identical-objects.md), GCC to Clang, both partial | Three CALLs | 2 | 29,457 |

These four arena replays finished with zero axioms, unfinished or
dependent entries. In the Windows comparison the same caller source
returned `lesser(has_successor(x), x)`. With ordinary calls the five
bytes at the second site were `e8 94 ed ff ff`. With a tail jump they
were `e9 8f ed ff ff`. Both signed displacements go backwards.
The proof starts at that second transfer with its arguments ready.
It does not require the first call to have returned a particular value.

## Boundary

For a **restricted set of calls**, the [caller experiment](c-caller-range.md)
checks a third C function as a predicate. The optional converse
characterizes precisely the pairs of arguments for which both versions
produce a common defined value. It also checks when the surrounding
machine code establishes that predicate.

* [The evaluator](../../examples/c/scalar/word.hthr) covers `int` and
  `unsigned int` on two's-complement x64 with 32-bit `int`. Mixed
  operands use unsigned arithmetic. Returning an unsigned word as
  signed preserves bits on these targets. A signed overflow in an
  evaluated addition, subtraction or negation rules out a result in
  ordinary C. The [GCC flag](https://gcc.gnu.org/onlinedocs/gcc/Code-Gen-Options.html#index-fwrapv)
  selects modular arithmetic for those operations. No other form
  of undefined behavior is licensed. The reader rejects unsupported
  operators, side effects and unbound names.
* Preprocessing, extraction of the definition and its typedefs, and
  their context in the complete translation unit are external. A
  Clang reading of the selected text from GCC does not require Clang
  to accept every GCC header. The expression is checked independently
  against the selected expanded bytes. This concerns one small pure
  fragment of C, with no full translation-unit or ISO conformance claim.
* The executable section and symbol map, extraction of the sites,
  build flags and environment are observations. The linked proof starts
  at the measured instruction with the indicated code and stack
  permissions, processor features, direction flag and valid addresses.
  It does not prove the startup code, the selection of arguments by
  `main`, or completeness of the disassembly. Substitution still
  requires the new code to be installed and its CPU features available.
* The object check requires totality by default. A failed proof, a skipped
  function or equal machine code alone says nothing about compiler
  correctness. The full comparison retains the unproved functions.
