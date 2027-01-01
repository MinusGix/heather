# Is storing back the same byte a no-op?

All 480 optimized builds here do the same thing within each ABI. They
load an integer through the incoming pointer and return. A C model still
has to decide whether the pointer can be used after writing a byte of
its representation. That decision can change **which calls have a result**.

Take [the full program](../../examples/c/representation/byte.c) with
`CASE=5` and `INDEX=7`. The other cases vary the expression, byte position
or signedness of `x`. The target of `p` remains live throughout.

```c
int probe(int *p) {
    unsigned char *a = (unsigned char *)&p;
    unsigned int x = a[7];
    a[7] = (unsigned char)(x == 0 ? 0 : x);
    return *p;
}
```

A branch taking the first arm replaces a zero byte with a **literal** zero.
The other arm supplies the original byte. To decide whether this matters,
we need separate facts about arithmetic, storage, and interpretation of
the final pointer.

## What Heather proves

1. [Read](../../examples/c/representation/read.hthr) the entire expanded
   function. Check the name of the base, both indices, types, casts,
   expression and final dereference. This reader is specialized to this
   family. It shares the [scalar rules](../../examples/c/tactic/byte.hthr).
2. Prove that the expression is defined and gives the input byte.
   [`by c_identity`](../../examples/c/tactic/normalize.hthr) proves a word
   identity for these cases, using the range of the promoted input.
   [`c_byte`](../../examples/c/tactic/bytes.hthr) can also prove identities
   that hold only after narrowing. Neither accepts an undefined intermediate
   just because the low eight bits would match.
3. Distinguish a [pointer fragment from a fresh integer byte](../../examples/c/pointer/same_byte.hthr).
   In the fragment model, replacing one fragment by a plain byte breaks
   the stored pointer even if all eight numeric bytes are unchanged.
   [The update proof](../../examples/c/representation/write.hthr) also
   preserves the separate pointee.
4. Supply a [policy](../../examples/c/representation/policy.hthr).
   `carry(expr, byte)` decides whether the store keeps that fragment.
   `recover(p)` decides whether the complete representation may instead
   resolve to this live object. Neither is inferred from assembly.
5. [`Checked::exact`](../../examples/c/representation/eval.hthr) gives
   both directions, for **any** such policy and any candidate result `y`.
   The parsed source returns `y` exactly when `y` is the original integer
   and either the expression carries the fragment or recovery is allowed.

The theorem requires a writable eight-byte local, a distinct live
readable four-byte integer, its initial value and type, and distinct
encodings for different live four-byte locations. The concrete
[machine theorem](../../examples/c/representation/code.hthr) also
requires a suitable live layout, alignment, no address wrap, a matching
memory representation, a valid call and installed code. The optimized
function returns the value in EAX. For each policy, a source result
exists and equals that value exactly on the permitted domain. It does
not require the optimized program to materialize the local slot.

The local proof about the source has a 680-entry dependency closure
that replays with both kernels. The combined source and object study
used arena replay. Its checked wire contained 29,793 entries, zero
axioms and no unfinished or dependent results.

## Actual objects

GCC 14 and Clang 22.1.8, x86-64, C11. Each row covers 48 probes at
each optimization level. `-O0` counts distinct symbol intervals only.
The proof covers `-O2` and `-O3`, 96 builds per row.

| Compiler and target | Distinct at `-O0` | Executed bytes at `-O2` and `-O3` | Decoded path |
| --- | ---: | --- | --- |
| GCC, Linux | 16 | `8b 07 c3` | `mov eax, [rdi]` then `ret` |
| Clang, Linux | 40 | `8b 07 c3` | same |
| MinGW-w64 GCC | 16 | `8b 01 c3` | `mov eax, [rcx]` then `ret`, 13 padding bytes follow |
| Clang, Windows GNU | 40 | `8b 01 c3` | `mov eax, [rcx]` then `ret` |
| Clang, Windows MSVC target | 40 | `8b 01 c3` | same |

[The driver](../../examples/c/byte_proof.py) shared a proof only for
identical inputs, including the **complete** object file. In this run
there were 48 distinct expanded definitions, 36 distinct objects and 245
distinct pairs. COFF timestamps can change these counts. All 23 altered
claims were rejected, including changes to the index, source expression,
argument, target ABI, instruction width, return and symbol. The Microsoft
target here is Clang. There is no `cl.exe` run.

## A concrete disagreement

[Cerberus at c36d9da3](https://github.com/rems-project/cerberus/tree/c36d9da3c5a981605f7ae819ea4309ecac65604d)
executed each of the 48 programs with `-DCLIENT`, `--std=c11` and
`--mode=exhaustive` under five settings. These are 240 **specific**
runs. The client calls `probe` with the address of an integer set to 11.
In every column below, 8 means all eight choices of byte returned 11.
The other executions reported `UB043_indirection_invalid_value` at `*p`.

| Type of `x` and expression | Default | PNVI | PNVI-ae | PNVI-ae-udi | `--iso` |
| --- | ---: | ---: | ---: | ---: | ---: |
| unsigned, `x` | 8 | 8 | 8 | 8 | 8 |
| unsigned, `x ^ 0` | 8 | 8 | 8 | 8 | 8 |
| unsigned, `x + 0` | 0 | 8 | 8 | 8 | 8 |
| signed, `x + 0` | 0 | 8 | 8 | 8 | 8 |
| signed, `x - 0` | 8 | 8 | 8 | 8 | 8 |
| unsigned, `x == 0 ? 0 : x` | 6 | 8 | 8 | 8 | 8 |

The default uses the concrete model with provenance through integers.
The [ISO switch group](https://github.com/rems-project/cerberus/blob/c36d9da3c5a981605f7ae819ea4309ecac65604d/ocaml_frontend/switches.ml#L155-L168)
includes PNVI-ae-udi in this revision. Its name is not a ruling by the C
committee.

We then recorded 48 separate single executions with `--trace`. The
[trace reader](../../examples/c/byte_trace.py) checks that the pointer
slot was initialized, one byte read and stored at exactly the selected
offset, and the pointer read from the same slot. All bytes and **all
numeric pointer values** matched their originals. The original target
was `(@69, 0xffffffffedf8)`, giving bytes `f8 ed ff ff ff ff 00 00` in
memory order. In the 18 invalid runs the final pointer was
`(@empty, 0xffffffffedf8)`. The conditional lost identity exactly at
indices 6 and 7, the two cases selecting the literal zero. The other
30 traces retained the target. Allocation numbers describe this run.

## Why did addition and subtraction differ?

The generated Core is useful evidence. In this revision, the
[translation of addition](https://github.com/rems-project/cerberus/blob/c36d9da3c5a981605f7ae819ea4309ecac65604d/frontend/model/translation.lem#L2539)
uses a different integer conversion from subtraction and XOR.

- `__conv_int__` calls [`mk_conv_int`](https://github.com/rems-project/cerberus/blob/c36d9da3c5a981605f7ae819ea4309ecac65604d/frontend/model/core_eval.lem#L79-L91).
  For a representable input it extracts a number and constructs a
  [new integer without provenance](https://github.com/rems-project/cerberus/blob/c36d9da3c5a981605f7ae819ea4309ecac65604d/memory/concrete/impl_mem.ml#L2167-L2168).
- [`conv_int`](https://github.com/rems-project/cerberus/blob/c36d9da3c5a981605f7ae819ea4309ecac65604d/runtime/libcore/std.core#L39-L52)
  returns the original integer when it fits.
- Unsigned addition has a second place that rebuilds the number,
  [`mk_wrapI`](https://github.com/rems-project/cerberus/blob/c36d9da3c5a981605f7ae819ea4309ecac65604d/frontend/model/core_eval.lem#L54-L65).
  The underlying [integer addition and XOR operations](https://github.com/rems-project/cerberus/blob/c36d9da3c5a981605f7ae819ea4309ecac65604d/memory/concrete/impl_mem.ml#L2198-L2240)
  both use `combine_prov`.

To isolate those choices, the driver keeps the emitted `probe` procedure
and gives it a direct Core caller allocating the integer and the pointer
slot. The printed text alone lacks the C front end's function table.
The unchanged procedure must reproduce the corresponding C result for
each input and setting before interpreting any edits to Core.

| Core procedure | Original | Swap operand conversions | Replace wrapping addition by a plain sum only | Change both |
| --- | ---: | ---: | ---: | ---: |
| Signed `x + 0` | 0 | 8 | — | — |
| Signed `x - 0` | 8 | 0 | — | — |
| Unsigned `x ^ 0` | 8 | 0 | — | — |
| Unsigned `x + 0` | 0 | 0 | 0 | 8 |

Entries again count returns of 11 in the default model. Each swap changes
both operands. These sums fit without wrapping because `x` is a byte.
The driver also runs the unmodified copy and conditional. Under PNVI-ae-udi
every variant returned 11. Together these are 96 Core inputs and 192
executions. They isolate an implementation choice in this revision.
A difference here establishes neither a portable C rule nor a compiler
defect.

For the C questions, see [N1570](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf)
sections 6.2.6.1 paragraphs 4–5, 6.3.2.3 paragraph 7, 6.5 paragraph 7 and
6.5.3.2 paragraph 4. Permission to inspect an object's representation
through a character lvalue and the validity of an indirection through
the reconstructed pointer are distinct questions. A general model must
also handle indeterminate values, mixed origins, exposure, reuse, object
lifetime, multiple threads and target-specific pointer representations.
The two switches in the Heather policy are local parameters for this
experiment. They are not complete models of PVI or PNVI.

## Repeat

Use a trusted compiler installation, a release build of Heather, the
above Cerberus revision and fresh output directories under the checkout.
Set `CLANG`, `GCC`, `MINGW_CC` and `CERBERUS` if needed. Omit `--windows`
for Linux alone. To study objects alone, omit `--cerberus` and the last
command.

```sh
python3 examples/c/byte_study.py --windows --cerberus --out target/byte-inputs
python3 examples/c/byte_proof.py target/byte-inputs --controls --out target/byte-proof
python3 examples/c/byte_trace.py target/byte-inputs --core --out target/byte-traces
```

Read `study.json` for the 720 compiler observations, `receipt.json`
for the optimized pairs and their theorem names, and `traces.json` for
the four actions and outcomes. The files under `core/` keep the pretty
print, every procedure with the direct caller and both execution logs.
To compare the cost of proving the arithmetic part in two ways, see
[the proof timings](../../examples/c/tactic/README.md#measure-the-same-statement-two-ways).
