# Five flag tests in libuv

Call `uv_udp_init_ex` with `AF_UNSPEC | UV_UDP_RECVMMSG`, then
ask [whether the handle uses recvmmsg](https://docs.libuv.org/en/v1.x/udp.html#c.uv_udp_using_recvmmsg).
In eight clients the handle's `flags` field contained **0x04000008**
after the call. All four Linux clients got **1**. All four Windows
clients got **0**. Both GCC and Clang implemented the C that they saw.

[The common initialization](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/uv-common.c#L345-L367)
sets bit 26 on success for this request. The
[Unix file](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/unix/udp.c#L968-L974)
tests it on Linux. The
[Windows file](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/win/udp.c#L187-L189)
returns zero unconditionally. An unconditional answer has a useful
consequence for the caller. On Windows the compiled query never reads
the handle. On Linux the GCC version requires a byte three positions
into the field. Clang needs all four bytes.

## Which results agree?

Heather proved the following comparisons for **every 32-bit word** in
the measured field. Each column is the answer returned by both compilers.
Bits are numbered from zero. A test returns the C `int` 0 or 1.

| Function | Linux | Windows | GCC and Clang load widths on Linux | On Windows |
| --- | --- | --- | --- | --- |
| `uv_is_active` | bit 2 | bit 2 and bit 0 clear | 1 and 4 | 4 and 4 |
| `uv_has_ref` | bit 3 | bit 3 | 1 and 4 | 1 and 4 |
| `uv_is_readable` | bit 14 | bit 14 | 1 and 4 | 1 and 4 |
| `uv_is_writable` | bit 15 | bit 15 | 1 and 4 | 1 and 4 |
| `uv_udp_using_recvmmsg` | bit 26 | zero | 1 and 4 | neither reads |

The widths are in bytes, excluding RET. All the measured members begin
at offset 88. In the Windows active test GCC uses AND, CMP and SETE.
Clang complements a register and combines it with the shifted value.
Both compute `(flags & 5) == 4`. The
[Linux expression](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/uv-common.h#L274-L275)
can return 1 where the
[Windows expression](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/win/handle.c#L61-L64)
returns 0 exactly when `(flags & 5) == 5`. This describes a difference
in functions. To claim a client can observe it we would need a handle
that is both active and closing at the point of the call.
[The closing macro](https://github.com/libuv/libuv/blob/1cfa32ff59c076ffb6ed735bbc8c18361558661f/src/win/handle-inl.h#L63-L73)
sets the closing bit and clears the active bit. We have no such client.
The UDP case has a public sequence of calls that witnesses its difference.

## From unfamiliar objects to a return value

1. [The frame checker](c-frames.md) considered every global text
   definition. [The source selector](../../examples/c/flags.py) takes
   its report and the build directory. It checks the object digest
   and uses the corresponding compilation command to preprocess the
   source again. It proposes spans for the typedef, member, enum and
   function. It saw five matching definitions per build. The other
   464 per Linux build and 478 per Windows build have no verdict from
   this rule.
2. [Heather reads the spans](../../examples/c/flags/source.hthr),
   including the entire anonymous enum. It looks up the mask names and
   checks the parameter, field and return expression. It also accepts the
   conditional return and the constant body. The enumerators used here
   fit `int`. Combining one with the `unsigned int` field gives
   `unsigned int`. The logical tests yield `int`.
3. A probe in the same expanded unit checks pointer and function type
   compatibility and measures the field. The proof checks that the
   supplied measurements fit the selection. For a test it requires a
   live object, an initialized four-byte member and agreement between
   the source memory and machine bytes. The
   [load proof](../../examples/c/flags/access.hthr) relates the actual
   byte or word to that member, including little-endian byte position.
4. [The certificate](../../examples/c/flags/file.hthr) locates the
   function in the ELF or COFF object, checks its bytes and decoder,
   and follows the instructions through RET. It gives the return
   value and [frame guarantees](c-frames.md#why-trust-the-reports)
   under the entry, loading and permission hypotheses. A constant
   function has a separate certificate with no read of the argument.
5. [The comparison](../../examples/c/flag_compare.py) imports all four
   sets of proofs into separate namespaces. It compares the
   [values guaranteed at return](../../examples/c/flags/result.hthr)
   for the same word, requiring agreement on function names and ABI.
   For each function it proves agreement within each system, then
   proves the Linux result minus the Windows result for every word.
   A common word does not require a common pointer, handle size,
   layout or permission to perform the same load.

The combined run checked 21,944 declarations and replayed 29,334
entries with the arena kernel, with zero axioms or unfinished entries.
Twelve controls changed a mask, the field signedness or a shift, once
each per build. Two more tried to equate different answers at `5` and
`0x04000008`. All fourteen failed at the intended claim.

## What was actually run?

The [client](../../examples/c/flags/observe.c) constructs handles through
public functions. It observes the internal field through the same build's
headers without assigning it. It initializes two UDP handles without
binding or sending data, starts, unreferences, references and stops
a timer, and creates an unopened pipe. The timer words were 8, 12,
4 and 8. The corresponding (active, referenced) pairs were (0, 1),
(1, 1), (1, 0) and (0, 1). Both pipe tests returned 0.

We used the libuv 1.52.1 GNU11 [frame builds](c-frames.md#which-functions-passed).
Linux used GCC 14.2 and Clang 22.1.8 at `-O2`. Windows used MinGW-w64
GCC 14 and Clang 22.1.8 targeting Windows GNU at `-O3`, with the
[warning adjustment](../../examples/c/README.md#repeat-the-libuv-experiment).
The [driver](../../examples/c/flag_clients.py) checks archive member
identity, links each `-O2` caller against each library on its target,
checks twelve direct call destinations and the function bytes in each
image with binutils and Python, and runs it on Linux or under Wine.

The 96 calls and the archive and image checks are empirical. The K1
theorems are about the supplied expanded fragments and object bytes.
They assume preprocessing, scope and enclosing record selection, probe
results and the entry conditions above. They do not verify initialization
by the rest of libuv, the linker, the handle casts in the caller, or
an OS. The [linked zlib experiment](c-zlib-migration.md) goes further
for two calls.

[Run the comparison](../../examples/c/README.md#compare-flag-tests)
