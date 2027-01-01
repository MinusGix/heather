# Check small x86-64 decoding proofs in both kernels

A one-byte `ret` costs surprisingly much to check directly. The
[decoder](../../../lib/x86/Decode/Decoder.hthr) filters the instruction
table first by byte, then by escape, then by encoding. It must read the
right operands, respect the prefix bits, and take every input byte.
`Code::decoded` checks the whole computation by reduction in the
[usual proof](../object/decoded_line.hthr). The arena kernel does this
quickly. Replaying the last line of an optimized record update in the
reference kernel exhausted 320 million steps just for `c3`.

[The return proof](ret.hthr) concludes `AsmLine::Right` for those
actual bytes. This includes a positive length and `Decodes` on every
modeled processor in long mode, for either APX setting. The reference
kernel replayed the selected proof in 0.55 seconds with 16 million
steps available per declaration, including its dependencies. The
arena replay took 56 ms. These are single runs on the investigation
checkout. Neither kernel nor the imported decoder was changed.

## Why it works

* [Bounds](bounds.hthr) joins the byte and escape tests using a single
  interval on the full opcode key. This avoids dividing every candidate
  by 256. It also checks that the start of the line is in the requested
  map. It works even for a proposed line that crosses a map boundary.
* [Lookup](lines.hthr) uses the existing `Select::getD_range` lemma.
  [Combining the filters](lookup.hthr) keeps the full ordered list,
  including duplicate or overlapping forms. [A proposal](table.hthr)
  has to equal that list. Guessing a form that decodes successfully
  would leave earlier forms unchecked.
* [Selection](strict.hthr) uses the decoder's own `firstFit`, both
  vendor-specific alternatives and the reserved-field check. It requires
  proof that checking high registers leaves the state alone and choosing
  the AMD rule takes no extra byte and yields the plain choice.
* [Consumption](accept.hthr) checks the actual prefix parse and remaining
  operand bytes. It uses the existing `Parser::feed` proofs to return to
  `Encodable::decodeBytes` and checks the 15-byte limit.
* [`Return::width`](ret.hthr) proves a 64-bit operand for the near
  return in long mode without a `66` prefix. That restriction matters
  because AMD can honor `66` here. The final proof checks the prefix
  condition on the actual input.

The proof is about decoding. [Execution](../writes/leaf.hthr) still needs
the location, bytes in memory, CPU features, permissions and a proof of
the instruction path.

## Prove a line from its bytes

Import `examples::c::decode::rules`. This [example](demo.hthr) is the
second store in Clang's System V build of the libuv queue initializer.

```hthr
theorem sys8:
    AsmLine::Right(AsmLine::mk(b"\x48\x89\x7f\x08", Asm::store(Size::b64, Asm::after(Gpr::rdi, 8), Gpr::rdi)))
{
    by c_decode
}
```

The [rules](rules.hthr) work from the bytes. They infer the instruction,
then require it to equal the one in the goal. For `48 89`, the source
comes from bits 3–5 of the ModRM byte and the base from bits 0–2.
Bits 6–7 select either no displacement or a sign-extended byte. These
rules handle ordinary data-segment addresses. Stack addresses, SIB
bytes, RIP-relative addressing, register destinations and four-byte
displacements need other rules.

* [Reads](reads.hthr) distinguish loading the ModRM byte from reusing
  the cached value. A [base](base.hthr) proof builds the address,
  including the segment, and returns the unread suffix.
* [Operands](operands.hthr) picks the 64-bit width and checks the source
  register against the extended-register limit. [The store](store.hthr)
  uses the actual two-opcode `88–89` line. [The last step](finish.hthr)
  proves no unused prefix fields or extra bytes survive and checks
  both vendor alternatives.
* [Seven proofs](demo.hthr) cover `ret`, both queue fields on System V
  and Win64, and stores with distinct registers at +16 and −8.
  [Negative tests](../decoder_checks.py) change the width, direction,
  registers, length, REX prefix and displacement. They also exercise
  valid addressing modes outside the rules. Run them together with
  the other C tactics via `python3 examples/c/tactic_checks.py`.

Two changes mattered for reference replay. Selecting a concrete store
reader by reduction exhausted 32 million steps. Proving the same
selection once for an arbitrary reader keeps its body out of that
calculation. Similarly, a short displacement goes through multiplication
by the tuple scale. Proving `x * 1 = x` lets readers share that work.
The seven proofs together took about 1.15 seconds in the reference
kernel and 80 ms in the arena kernel in one local run (3,475 reachable
slots, 16 million steps available per declaration). These times exclude
elaboration, slicing and execution of the instructions.
