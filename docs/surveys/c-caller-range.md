# Which callers can use a shorter comparison?

[Run the example](../../examples/c/README.md#use-a-caller-precondition)
or [apply the same condition mechanism to libuv](c-identical-objects.md#restrict-the-caller).
The code below is a small experiment written for this study. It uses
the real `<stdint.h>` in each build.

```diff
 int in_range(Index index, Count length) {
-    return index >= 0 && index < length;
+    return index < length;
 }
```

`Index` means `int32_t` and `Count` means `uint32_t`. In these builds
their underlying types are `int` and `unsigned int`. A caller that
limits `length` to **2,147,483,648** can use the edit for every index.
Allowing **2,147,483,649** breaks that guarantee. Both versions are
defined everywhere. At the boundary they return different answers.

## Ask the caller for a condition

In `index < length` the usual arithmetic conversions turn a negative
index into an unsigned number at least 2³¹. The smallest converted
negative index is `INT32_MIN`, which becomes exactly 2³¹.
With a length of 2³¹, even this value fails the strict comparison.

| Signed index | Unsigned length | Converted index | Original | Revision |
| ---: | ---: | ---: | ---: | ---: |
| −2,147,483,648 | 2,147,483,648 | 2,147,483,648 | 0 | 0 |
| −2,147,483,648 | 2,147,483,649 | 2,147,483,648 | 0 | **1** |
| −1 | 4,294,967,295 | 4,294,967,295 | 0 | 0 |
| 0 | 3,221,225,472 | 0 | 1 | 1 |

The last two rows show why the sufficient bound can be too strong.
The exact condition is `index >= 0 || index >= length`, using C's
own conversions in the second comparison. Each of the three candidate
conditions is a [C function](../../examples/c/scalar/limits.c). The
[loader](../../examples/c/read.py) reads them in precisely the same
way as the [original](../../examples/c/scalar/index.c) and
[replacement](../../examples/c/scalar/shorter.c).

The [rule](../../examples/c/scalar/within.hthr) requires a total
predicate with the right parameter types and a concrete admitted
call. For every admitted input, both versions must be defined and
return equal values. With `--exact`, every input yielding a common
defined result must also satisfy the predicate. All proofs cover
the whole input space of 2⁶⁴ pairs.

| Source question | Result | Arena entries |
| --- | --- | ---: |
| Is `length <= 2147483648u` sufficient? | Yes | 5,935 |
| Is it exact? | No. The last row above is a checked witness. | 5,936 |
| Is `length <= 2147483649u` sufficient? | No. The second row above is a checked witness. | 5,937 |
| Is `index >= 0 \|\| index >= length` exact? | Yes | 5,936 |

The two negative results each have a separate theorem and kernel
replay. For the second row the proof refutes only the exactness
claim. The original sufficiency proof remains valid. A type mismatch,
an undefined predicate or an excluded example leaves the comparison
unchecked.

## Follow the actual arguments

[Two callers](../../examples/c/scalar/bounded.c) pass the index
through unchanged. They cap the length at 2³¹ and 2³¹ + 1 respectively.
Each caller object stays fixed across all the links on its ABI. In
the following excerpts from `bounded` both links use the GCC provider.

```text
GCC 14 on Linux                       Clang 22 on Linux
12a0  mov   eax,0x80000000            1250  cmp    esi,0x80000000
12a5  cmp   esi,eax                   1256  mov    eax,0x80000000
12a7  cmova esi,eax                   125b  cmovae esi,eax
12aa  jmp   12c0                      125e  jmp    1290
```

At equality, GCC leaves the length in ESI and Clang writes the same
value there. Clang can use the earlier comparison because MOV leaves
the flags unchanged. Windows uses EDX for the second argument. The
[driver](../../examples/c/range_clients.py) compiles the Windows library
and forwarding code with MinGW-w64 GCC and Clang's freestanding MSVC
target. It compiles the test program and links using the respective
MinGW toolchains. The PE executables run under Wine.

The [source reader](../../examples/c/scalar/forward/source.hthr)
checks the expanded prototype, parameter and result types, call
target and the two argument expressions. The typedefs come from
each individual expansion. The providers need six declarations on
Linux and four on Windows, including the two project aliases. The
[selector](../../examples/c/file_scope.py) skips local declarations,
follows the needed names and supplies them in declaration order.

The [entry proof](../../examples/c/scalar/forward/entry.hthr) checks
the instructions preparing the arguments. The [execution proof](../../examples/c/scalar/forward/run.hthr)
places the prefix and jump together, resolves the signed displacement,
runs the indicated function and follows RET back to the original
continuation. The argument registers can have arbitrary high halves.
The [comparison](../../examples/c/scalar/forward/compare.hthr) takes
two such executions and proves exactly when the low 32 return bits
agree. This is where the predicate on the call becomes a predicate
on the caller's original inputs.

* For `bounded` the two results agree on **every input**.
* For `one_extra` the results differ precisely when
  `index == INT32_MIN && length > 2147483648u`. That describes
  2,147,483,647 input pairs. All those lengths get capped at
  2,147,483,649.

## What was checked

| Check | Coverage | Arena entries |
| --- | --- | ---: |
| Object files | Eight total functions, eight conditional substitutions | 29,711 |
| Transfers through return | 32 jumps, 128 pairs with a premise on the arguments at the jump | 30,041 |
| Callers through return | 32 complete paths, 64 comparisons of the same caller across builds | 30,453 |

There are four links per ABI and provider version, from crossing two
caller and two provider compilers. The transfer proof compares all
eight old sites with all eight new sites on each ABI. The caller
proof compares like with like, so only half of those pairs apply.
Every replay in the tables finished with zero axioms, unfinished
entries and dependent entries. The control checks reject a different
prototype, a different bound in the C text and the other caller's
sequence of instructions.

The [test program](../../examples/c/scalar/observe_range.c) made
2,816 calls across 16 executables. It saw 32 differences between the
two wrappers, all with the revised provider and `INT32_MIN`.
The enumeration uses eight indices and eleven lengths. The two
all-input claims above come from the proof.

The comparison assumes the selected translation units and ABI, a
single undisturbed thread, the stated machine model and an enabled
conditional move instruction. The model constructs a layout with
the measured addresses, a valid stack and an arbitrary low 47-bit
continuation. Selection of the preprocessed fragments and the map
from the linked files to executable bytes remain external. The
proof starts at the named forwarding function. It does not cover
the test program, process startup or arbitrary external callees.
