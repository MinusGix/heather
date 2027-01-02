# Follow a pointer through a compiled caller

Consider a caller that runs `describe(kind, length, p, data)` and then
`advance(p)`. Why can the second function increment the length the first
just stored? A [pair of C proofs](../record/chain.md) connects the two
heaps. We still have to show that the machine actually gets to that
second call with the right pointer and bytes.

[`Chain::drive`](drive.hthr) takes one [initial setup](setup.hthr) and
two checked machine implementations. Its conclusion is `Eventually`
from the outer entry to `Completed`. That includes the outer return PC
and stack pointer, nonvolatile state, both C results, both machine access
lists, the retained fields and a representation of the final heap.
The first call can clobber the incoming argument register.

| Caller form | Incoming third argument | Kept across `call` | Outgoing first argument | Bytes reserved below the saved register |
|---|---|---|---|---:|
| System V | RDX | RBX | RDI | 0 |
| Windows x64 | R8 | RBX | RCX | 32 |
| Windows x64 | R8 | RSI | RCX | 32 |

1. [Prepare](prepare.hthr) and [enter](enter.hthr) execute the spill, register transfer and direct `call`. The first function sees the incoming argument list. Its return slot holds the address of the next instruction.
2. [Access](access.hthr) derives separation for each written field from a proof about [live C bytes](../record/mapped.hthr). The first function returns with the saved register and outer return address intact in memory. Only bytes in the two exact field footprints need C data write permission.
3. [Restore](restore.hthr) uses `c_resident` for registers kept in place and reads the spilled word back. The [tail jump](tail.hthr) preserves the first result in memory. [`c_forward_record`](../tactic/forward_record.hthr) checks the source argument against the first signature and constructs the second function's entire argument list.
4. [Resume](../record/handoff.hthr) passes the actual first output heap into the second function. Its `ret` returns to the original caller. There is no second return-address push.

### Load the three functions together

[`Driver::load`](library.hthr) turns this into a theorem about one
executable text region at an arbitrary load bias. A static
[`Placed`](placed.hthr) proof checks the bytes of the caller and both
object slices, the decoded instructions, the return offset and both
destinations. At run time `Start` supplies the presence of that region,
the entry PC, the ABI, stack and code permissions, CPU features, valid
inputs and the C memory map. The two callee addresses and the saved
return address then follow from the placement proof.

The proof uses the particular instruction forms in [program.hthr](program.hthr).
It makes no claim about exception unwinding, a generic calling convention
or all possible compiler schedules.

## Replay cost

The direct [call-site rule](../object/call_step.hthr) uses `Mirrors::push`
to evaluate the stack write once. On the same reference kernel the
original declaration exhausted 250,000,000 steps. The replacement took
926,840. These are declaration checks, excluding imported dependencies.
The target and postcondition stayed the same.

Both kernels replayed the 13,581-entry dependency closure of `Chain::drive`,
`Joined::source` and `c_forward_record` with no gaps or axioms at a
40,000,000-step reference limit per declaration. The arena also checked
all 30,757 entries of that aggregate. [Regression tests](../record_chain_checks.py)
reject seven incorrect register claims and seven broken connections between
callees.

With the placement lemma and `Driver::load`, both kernels checked
13,641 entries at the same limit. The arena checked all 30,795 entries.
