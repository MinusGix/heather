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
