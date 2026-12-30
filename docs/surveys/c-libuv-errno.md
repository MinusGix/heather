# One C body, one or two calls

In [libuv 1.52.1](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/uv-common.c#L84-L90),
`uv__free` saves `errno`, invokes the installed free handler and restores
`errno`. In the [client](../../examples/c/resize/client.c) the handler can
change `EINVAL` to `EDOM`. The zero-size trials observe `EINVAL` again.
How much of that behavior can we justify from the linked instructions?

**The declaration of a function outside the selected body changed what
had to be proved.** The calls stayed out of line. Both compilers changed
the number of calls when we changed that one declaration. All eight
versions of the wrapper satisfy the same conditional source contract.
[Run the comparison](../../examples/c/README.md#follow-allocator-callbacks)
or inspect [the bytes and theorem names](c-libuv-errno.csv).

## Holding the body fixed

[C11 section 7.5](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf)
describes `errno` as a modifiable `int` lvalue with thread storage
duration. In both expansions the macro dereferences a function result.
With line markers and whitespace omitted, the interesting part on Linux is

```c
saved_errno = (*__errno_location());
uv__allocator.local_free(ptr);
(*__errno_location()) = saved_errno;
```

The Windows build calls `_errno`. In the glibc expansion the declaration
of `__errno_location` has `__attribute__ ((__const__))`. GCC documents
[what this permits](https://gcc.gnu.org/onlinedocs/gcc/Common-Function-Attributes.html).
It can reuse a result across a call with observable side effects. Here
the result is an **address**. The pointed-to integer can still change.
MinGW-w64 declares an imported function without this attribute.

The [control](../../examples/c/errno_attributes.py) starts with each
complete `uv-common.i`. Recompile it as preprocessed C with the same
target, dialect and optimization. Replace its member in a private copy
of `libuv.a`, relink the same client and run it. Require the original
wrapper bytes, entry, lookup and callback locations and trial transcript.
Then remove that one attribute on Linux, or add it to the MinGW declaration,
and repeat. The edited file must contain the **same bytes of the selected
function**. The Windows change is a hypothetical extra promise. We have
no evidence that it is valid in general.

| Build, x86-64 at `-O3` | Getter calls, header → edit | Wrapper size in bytes | Call offsets, header → edit |
| --- | ---: | ---: | --- |
| Linux GCC 14 | 1 → 2 | 35 → 39 | 7, 21 → 9, 19, 25 |
| Linux Clang 22 | 1 → 2 | 34 → 36 | 7, 20 → 6, 16, 22 |
| MinGW-w64 GCC 14 | 2 → 1 | 42 → 40 | 17, 24, 30 → 10, 24 |
| MinGW-w64 Clang 22 | 2 → 1 | 42 → 40 | 17, 24, 30 → 10, 24 |

The **second** call in every row invokes the handler. The displacements
are relative to the end of each instruction. For example, the two
relative getter calls in the Linux GCC control return at offsets 14 and
30. Their displacements differ by 16. [The proof](../../examples/c/errno/saved.hthr)
checks that they name the same entry. In the original MinGW builds a
nonvolatile register carries the import value through both calls.

Even the address of the allocator table can change. In the Clang Linux
client it moved from `0x29668` to `0x28668`. The getter's PLT entry stayed
at `0x4090`, while its binding moved from `0x29030` to `0x28030`.
Reusing all of the first executable's symbol locations would be wrong.

All eight relinked clients produced the same 36 trial lines as their
respective originals. That adds 288 executions of the same cases, with
MinGW clients run under Wine. No mismatch was observed. Whether this
optimization is performed is a fact about these builds.

## Two separate claims

[The machine theorem](../../examples/c/errno/choice.hthr) first allows
two potentially different addresses. Let A be the result of the initial
lookup and B the result if there is another. At the end, relative to
memory upon the **last external return**, only a four-byte store of the
saved integer occurs. A cached pointer selects A. Repeating the lookup
selects B. For disjoint slots we prove that the other integer is
unchanged by that store. This is a conditional statement about the code.
A moving address is outside the stable-slot C contract. The interactive
example with 41, 7 and 9 illustrates that distinction.

[The source comparison](../../examples/c/errno/compare.hthr) requires
the same address for both results. The text, getter spelling, linked
bytes and displacements are connected by [a certificate](../../examples/c/errno/certificate.hthr).
The [relation](../../examples/c/errno/meaning.hthr) supplies a valid owned
base or null, its encoding as the argument, the initial thread error,
a layout for the heap including pointer fragments and separation from
the stack and error cell. The result includes a return to the caller,
the original error, agreement on surviving objects and expiration of
a released identity in the source model. The physical bytes of a freed
object need not vanish. The comparison does not prove that a machine
pointer is unusable afterward.

The [callee obligations](../../examples/c/errno/external.hthr) apply
at the actual entries. The getter has to supply the address and keep
the needed memory intact. The free handler must return with the relevant
ABI state, caller frame and surviving object bytes preserved. It can
overwrite the error, use home space, recycle the retired storage and
change volatile registers. In the Windows rules RSI and RDI are saved,
as are the low 128 bits of XMM6 through XMM15. All builds keep their
return link and three stack words. The Linux GCC control reserves one
word as padding. Clang pushes RAX into it. Both skip the padding on
return. This proof treats each provider as a separate obligation. It
does not verify an allocator implementation, its private metadata or
every observable effect a general C client could inspect.

## Following the Linux lookup into libc

We went one step further for all four Linux paths. The resolved
six-byte jump at `0x4090` reads the dynamic binding for
`__errno_location@GLIBC_2.2.5`. The [measurement](../../examples/c/errno_linux.py)
checks that the slot has the corresponding `R_X86_64_JUMP_SLOT` relocation.
For the tested glibc 2.41 image the function at `0x29fd0` was 17 bytes.

```text
48 8b 05 19 ae 1b 00        mov rax, [rip + 0x1bae19]
64 48 03 04 25 00 00 00 00  add rax, fs:[0]
c3                          ret
```

The first read is at libc offset `0x1e4df0`. Its local
`R_X86_64_TPOFF64` relocation has addend `0x28`, matching the four-byte
TLS symbol `errno`. The second read is the **word at** the FS base.
Heather's [usual flat-address rule](../../lib/x86/Thread/Act.hthr)
excludes this access. A [separate instruction proof](../../examples/c/tls/step.hthr)
uses the existing fetch, dispatch and retry semantics. It proves the
[segmented read](../../examples/c/tls/read.hthr), including address
translation, then applies [the arithmetic rule](../../examples/c/tls/alu.hthr)
including flags. No kernel change or axiom for FS was needed.

A [separate native probe](../../examples/c/tls/probe.c) compiled with
each driver kept four worker threads alive together. Each compared
`ARCH_GET_FS` with the word at `FS:0` and checked the getter against
`&errno` and the sum of that word and the relocated offset. The workers
held distinct bases and addresses, and observed 100, 101, 102 and 103
respectively after synchronizing. Both runs measured −96 bytes. That
offset belongs to the probed image configuration. The library SHA-256
was `9792e3cbb541c8f44c7acf5f14f4022ea62998ecc787d326bed4d8b6547dfd92`.

[The connected proof](../../examples/c/tls/certificate.hthr) uses
separate load addresses for the client and libc. It assumes loaded
code, a resolved binding, a relocated TLS offset and a valid thread
block. The [concrete instantiation](../../examples/c/tls/exercise.hthr)
places all three code ranges and the needed data in a single memory.
For arbitrary initial register seeds, pointer bits and error values,
it reaches the installed handler with the actual argument and saved
integer, without a premise about the handler's return.

For a full return with two lookups the handler must also
[preserve three words](../../examples/c/tls/retained.hthr) across
its call, holding the PLT binding, the TLS offset and the thread
pointer. With one lookup this extra condition disappears. The return contract
still preserves the FS base. Neither version requires the handler to
preserve the value of `errno`. Windows `_errno` remains an external
contract. We used no Microsoft SDK or `cl.exe`. The proofs do not
implement a dynamic loader, cover lazy binding or model concurrent
updates, signals or thread switches.

The practical import rule is to save declarations, their attributes
and runtime bindings along with a function's text. Decide which calls
can be omitted from the observable trace. Check the remaining calls at
their actual entries. [Replay counts and instructions](c-libuv-resize.md#replaying-the-evidence)
cover both this comparison and the allocation example.
