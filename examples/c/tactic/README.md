# Fast proofs about C

Start with the shape of the claim. A store to a neighbor should be routine.
Calling two arbitrary pointers neighbors needs a proof. The same distinction
matters when the compiler uses two registers whose values might be equal.

For example, this client in [objects.hthr](objects.hthr) copies a pointer's
eight fragments and then overwrites half the **old** slot.

```hthr
theorem owner(p, q: Address, m: Pointers::Heap,
    prior: Pointers::Holds(m, p, Some(q)), flag: u32):
    Pointers::Holds(Pointers::scalar(Bulk::snapshot(m, offset(p, 16), p, 8), p, 4, flag),
        offset(p, 16), Some(q))
{
    by c_follow(prior)
}
```

The proof uses the value **before** the copy. Overwriting part of the new
slot instead breaks this argument, even if the concrete bits happen to
agree. This is a fact about a heap update. Live regions, write permission
and which C operation performs the copy are distinct obligations.

## Pick a rule

These are ordinary Heather theorems. Instance search builds a proof for
the given goal. You can inspect its premises, use the rule as a term or
supply a missing fact explicitly. No generated assertion is trusted.

| Goal | Proof | Worked examples and boundary |
| --- | --- | --- |
| Calculate a typed expression | `c_calculate(args, env, e)` | [High bit](calculate_tests.hthr) checks the shift count against both its type and the width of the left operand. |
| Advance through a local assignment | `c_assign(f, args, env, pc)` | [Two reads](#prove-an-accumulator-update) can use the same fact. A different array or index needs its own evidence. |
| Evaluate a guard | `c_condition(args, env, t)` | A [short circuit](#take-a-branch-without-an-array-read) can skip an invalid read. |
| Take a branch or return | `c_branch(f, args, env, pc)` and `c_ret(f, args, env, pc)` | [The empty search](condition_tests.hthr) proves three steps using the same arguments. |
| A field or nested field is live and in bounds | `by c_region(g)` | [Read and write](objects.hthr) from a containing grant `g`. Cannot upgrade a read grant to write. |
| The allocation map gives the live block and its size | `by c_block(size, live)` | [Examples](block_tests.hthr) check the u64 bound, offset, extent and write flag. [Worker request](../threadpool/README.md#construct-a-request-from-its-initial-bytes) avoids expanding the concrete size in the reference kernel. |
| Check decimal byte codes | `by c_scan_codes(pieces, leading)` | [Use each byte as a number](#check-each-byte-as-a-number) while checking the same parser and exact file bytes. |
| Check token boundaries and gaps | `by c_scan(pieces, leading)` | [Scanner examples](../source/scan_tests.hthr) check a proposed split against the ordinary reader and the exact input. |
| Parse a complete field-clearing callback | `by c_clear_handler(b"p", b"s", b"size", tokens)` | [Reset](../writes/README.md#reuse-a-parse-when-editing-a-proof) resolves a typed write with one token theorem. |
| Parse and prove a straight-line block from C text | `by c_init(by c_writes(g), ⟨by c_reload(old), Triv⟩)` | [Four statements](../writes/README.md) use a typed field table. Each unsigned update needs the old value where the read occurs. |
| Prove the effects of already resolved assignments | `by c_trace(by c_both(g, h), reads)` | [Mixed writes](../writes/sequence.hthr) on two bases. Supply just the scalar reads in order. |
| Project a trace to ordinary machine stores | `by c_lower` | [Nested fields](../writes/projection.hthr) need the right displacement, width, order and encoded value. [Both ABIs](../submit/project.hthr) use the same rule. |
| Reorder fields and project a read-modify-write | `by c_schedule(order)` | [Check the proposed order](#move-an-increment-before-a-store) for any successful run. Use `by c_emit` for the projection alone. |
| Decode an instruction from bytes | `by c_decode` | [Checked readers](../decode/README.md#prove-a-line-from-its-bytes) for `ret`, field stores and [counter updates](../decode/README.md#check-a-change-to-a-field), including signed offsets and immediates. |
| Decode a whole block under CPU feature assumptions | `by c_decode_with`, `by c_decode_block` | [GCC's four instructions](../decode/README.md#check-a-function-with-a-vector-store), including its fused store and return. |
| Return after a sequence of updates | `by c_issue(access)` | [Win64 example](issue_tests.hthr) with an eight-byte pointer, a four-byte increment and `ret`. |
| Check an ordered list of x86 data accesses | `λ us => by c_requests(us)` | [A real vector store and a counter](../record/README.md#check-every-data-access). Check each direction, address and width, including the final stack read. |
| Match request bytes to fields | `by c_inspect(old_file, contract, observed.requests(v))` | [Inspection](../record/README.md#match-the-machine-requests-to-the-c-fields) proves both byte inclusions for reads and writes, separately from the stack read. |
| Keep the C heap and the protected stack in sync | `frames.traced(trace)` | [Frame proof](../writes/stack.hthr) handles all live C bytes, spills and nested return slots. The current map must keep them separate. |
| Infer how far a block writes | `by c_span`, `by c_writes(g)` | [Exact prefix](../writes/tests.hthr) for one base or a sufficient writable region. |
| Check destinations across several objects | `by c_both(g, h)`, `by c_grants(rooms)` | [Access checks](grants.hthr) allow aliasing. Disjointness is a separate obligation. |
| Check a list of machine stores | `by c_output(g)`, `by c_outputs(g, h)`, `by c_may_write(rooms)` | [Store permissions](rights.hthr) try every suitable grant. One grant must cover the entire store. Two short grants cannot license a wide store by accident. |
| Cover a request with several grants | `by c_cover_bytes(p)` | [Find the missing offset](#find-the-missing-byte) or prove inclusion of byte sets. |
| Prove that coverage is impossible | `by c_gap(p, 4)` | A [counterexample](gap_tests.hthr) needs the first missing byte and a proof that different offsets cannot wrap onto the same byte. |
| Check a proposed store against C fields | `by c_field_cover(sig)` or `by c_field_gap(sig, 4)` | [One source, two ABIs](../record/README.md#prove-that-a-wider-store-would-cross-padding). |
| Check a symbolic partition | `by c_partition` | [Split and join](#split-a-buffer-of-unknown-length) even if the sizes are unknown. |
| Authorize a store across adjacent fields | `by c_store_bytes` | [Grant two fields](#grant-two-fields-to-one-instruction). Each byte needs coverage. |
| Reuse the ranges for a call and its frame | `by c_footprint` | [Containment](../transfer/footprint.hthr) justifies [access and preservation](../writes/confined.hthr) for the same issued writes. |
| Check a machine subrange, load or store | `by c_inside`, `by c_read(g)`, `by c_write(g)` | [Field examples](outputs.hthr) include two nested offsets and a 16-byte store. These prove access, independently of the value read or written. |
| Restrict a separation fact to two fields | `by c_within(apart)` | [Two subranges](../writes/touch.hthr) must each stay within their own side of the original fact. |
| Keep a range or scalar across an object's writes | `by c_beyond(apart)`, `by c_across(old, apart)` | [Write footprint](across.hthr) computes the furthest byte affected, including nested offsets. Distinct allocation identities are optional. |
| Carry values through a call | `by c_carry(frame, pointer)`, `by c_retain(frame, scalar)` | [Preservation](carry.hthr) uses the range protected by the call's contract. Check the new allocation map separately. |
| Keep a smaller part of a protected range | `by c_subrange(kept)` | [Narrow two 24-byte regions to two 8-byte slots](../threadpool/protected.hthr). Derive both endpoints from nested offsets in the same object. |
| Prove a field is separate from all admitted queue nodes | `by c_subprotected(private)` | [Completion fields](../threadpool/deposit.hthr). Use the enclosing private region's separation proof. |
| Two object ranges are separate | `by c_disjoint` | [Both orders](objects.hthr) from relative offsets, a supplied `Clear` witness or [known allocation IDs and offsets](blocks_tests.hthr). Symbolic names alone do not imply separation. |
| Follow the last store to a typed slot | `by c_pointer`, `by c_value` | [Mixed stores](objects.hthr) distinguish pointer fragments and integer bytes. |
| Recover an older pointer through intervening writes and snapshot copies | `by c_follow(prior)` | [Owner example](objects.hthr) starts from a proof of the old slot. |
| Read the pointer value at a live address | `by c_deref(access, stored)` | [Copy](callbacks.hthr) permits overwriting the old slot after a snapshot. All eight destination fragments must survive. |
| Resolve a saved callback in native memory | `by c_target(image, stored, live, entry)` | [The rule](target.hthr) restricts a record grant to the bytes of the callback field and reads the stored pointer in that layout. [Two handlers](../job/words.hthr) use it on the view after a nested call. |
| Test and call a nullable function pointer | `by c_optional(access, stored)` | [Request completion](../notify/eval.hthr) checks both reads after a counter update. A readable null produces no event. An unreadable pointer fails. The target's effects need their own proof. |
| Compare two edits of a block | `by c_equivalent(checked, after)` | [Four writes](../writes/README.md#replace-a-block-and-compare-every-cell) preserve the success domain and every typed cell. |
| Check a whole file | `by c_record_header(h := decls)`, `by c_record(checked, scanned)`, `by c_record_body(w)` | [Compare two C files](../record/README.md#compare-two-files) using their declarations, parameter types and bodies on LP64 and LLP64. |
| Reorder resolved actions | `by c_reorder` | [Repeated increments](reorder_tests.hthr) require separation only for the fields that actually cross. |
| Prove a loaded function implements a specification | `by c_implements(loads(a).left)` | [Queue initialization](../queue/initialize.hthr) proves the same empty-ring postcondition for both store orders. |
| Infer a complete contract from C names | `by c_named(old.signature_of(declared), loads(a).left)` | [One writable record](../record/README.md#write-a-contract-with-no-offsets) and initialized fields for the updates that read before writing. |
| Get one field from an inferred contract | `by c_result(h)` in a source heap, `by c_observed(h)` in a returned state, or `by c_read_return(back)` through the call | [Counter example](../record/README.md#ask-whether-the-counter-increased) checks the selector, type and expected value. The caller may keep the complete frame proof. |
| Check a value against an entry argument, constant or old counter | `by c_predict(sig)` followed by `prediction.source(cert)` or `prediction.run(dispatch)` | [Ask several questions](../record/ask.md) without reopening the imports. The counter case gives a typed read on each heap. |
| Carry a read across a call | `by c_untouched(old.signature_of(declared))` followed by `gap.source(prior, result)` or `by c_keep_return(gap, prior, live, back)` | [`--keep 'p->data'`](../record/README.md#prove-that-a-field-survives-a-call) checks the field lies inside this record and avoids all its writes. |
| Transfer a named contract to a replacement | `revision.certified(activate_before(a, x))` | [Reuse](../record/transfer.hthr) requires both a shared interface and equivalent effects. [Try every order](../record/README.md#time-the-named-contracts). |
| Locate a record pointer argument | `by c_parameter(args)` | [Parameter names and ABI order](position.hthr) distinguish two pointers with the same type. Requires a register argument and a record root in the checked interface. |
| Pass a record to a unary function | `by c_forward_record(args, same, moved)` | [Forward](forward_record.hthr) checks the incoming parameter, the shared address and the outgoing interface. The register equation can come from a complete [caller](../two_calls/drive.hthr). |
| Find a two-call routine and both callees in one text region | `by c_placed(decoded)` | [Placement](placed.hthr) compares the three byte strings at the claimed addresses and checks both destinations and the resume offset. |
| Read two calls from C | `by c_route(first, second, scanned)` | [Route](route.hthr) checks the prototypes and both argument lists against the complete file. |
| Reuse a parameter list | `by c_relabel(label, table, declared)` | [Reuse the resolved parameter types](../record/rename.hthr) when checking the caller’s name. Pass this as the seventh argument to `c_calls`. |
| Construct the second argument environment | `by c_calls(route, chain, f, g, declared, other)` | [Calls](calls.hthr) uses the caller's signature and the two callee definitions. [Example](../two_calls/README.md#read-the-caller-too) |
| Prove the outer return from one loaded region | `by c_linked(placed, chain, left, right)` | [Link](placed.hthr) combines a source chain, the two object proofs and the caller. [Start and postcondition](../two_calls/README.md#load-the-three-functions-together) spell out the assumptions and results. |
| Check the return and the exact data accesses together | `by c_dispatch(old_file, contract, observed.requests(v))` | [Dispatch](../record/dispatch.hthr) locates the object by the parameter name, [checks both byte sets](coverage.hthr), and carries the caller's frame through the return. |
| Prove a return with the same named contract | `by c_named_call(…)` | [Machine caller](../record/README.md#check-the-same-contract-on-a-compiled-object) grants the named bytes and protects the return slot. |
| Describe the final fields in any independent order | `by c_contract(loads(a).left)` | [Caller proof](#state-what-a-caller-can-read) relates two stores, one callback assignment and a counter to the loaded file. |
| Share a selector across files and targets | `by c_selector(…)` and `by c_located(…)` | [Parse once, check each layout](../record/README.md#resolve-a-field-once). The importer supplies these proofs for client contracts. |
| Read a field by its C name | `by c_member(declared, h)` | [A single query](member.hthr) checks the complete selector, scalar kind and value against the file and final source heap. |
| Select a list of fields once for every build | `by c_fields(old.signature_of(declared))` | [Named readback](../record/README.md#ask-for-fields-by-their-c-names) checks individual claims against the contract and carries them to any verified return. |
| Observe those fields after return | `by c_fulfill(…)` | [Machine call](fulfill.hthr) uses a source region, initial values, ABI arguments and machine permissions. |
| Protect a byte range in either heap | `by c_misses`, `by c_avoid` | [Padding](../record/request.hthr) lies outside the source fields and the machine write grants. |
| Reorder machine writes | `by c_stores` | [Mixed widths, repeated stores and address wrap](store_tests.hthr). Compare every byte after two lists of fixed writes. |
| Resolve all statements once | `by c_resolve(scanned)` or `by c_assignments(lines, scanned)` | [Two ways to check a block](../writes/README.md#check-the-four-writes-many-times) derive or check the typed instructions. |
| Reuse that result on any heap | `by c_compiled(checked, by c_writes(g), ⟨by c_reload(old), Triv⟩)` | [Inferred plan](../writes/inferred.hthr) checks the resulting writes without running the parser during instance search. |
| Read a scalar from a concrete byte map | `by c_initialized` | [Initial counters](../metrics/preserve.hthr) checks every byte, including its kind. A missing byte or a pointer fragment fails. |
| Retain an integer across disjoint writes or copies | `by c_reload(old)` | [Metrics](../metrics/eval.hthr) reads the timeout after incrementing a nearby 64-bit field. Any overlap needs a new proof of the value. |
| Load a field through a pointer slot | `by c_field_load(access, root, data)` | [Compound operations](compound.hthr) needs current permissions for both objects, the pointer fragments, and initialized field bytes. |
| Perform an unsigned read-modify-write | `by c_rmw(access, root, data)` | [Counter update](../metrics/eval.hthr) evaluates the destination once. The operator comes from the goal. Prove the C promotions and any signed bounds separately. |
| Preserve an untouched region | `by c_preserve` | [Frame](objects.hthr) accounts for the entire width. |
| Keep a neighbor across a pointer store | `by c_adjacent` | [A symbolic base offset](adjacent_tests.hthr). Only the two positions relative to the immediate container need to compute. |
| Keep a job field through any number of link updates | `by c_keep_field(c.prefix, eff, c.done)` | [Callback](../queue/job.hthr) needs a prefix disjoint from all admitted link records. |
| Realize a link effect with reordered machine-word stores | `by c_link_schedule(proof.effect, rep, compiled)` | [Two or six stores](../detach/schedule.hthr), newest first. Checks both inclusions of final field assignments. The machine loads and access rights need separate proofs. |
| Keep the caller's stack across a link effect | `by c_link_frames(a.links.effect, frame, writes)` | [Frame rule](link_frames.hthr) reuses the field locations to protect saved registers and the return address. [Four stores](../post/words.hthr). |
| Split a 128-bit store | `c_store_pair(m, loc, lo, hi, a)` | [Empty queue](../detach/packed.hthr) proves the values of the two 64-bit lanes. The output at any byte `a` is the same as for two scalar stores. |
| Check a concrete size quotient | `by c_quotient(0)` | [Vector lanes](../detach/packed.hthr). Supply the remainder as the argument. For `131 / 64 = 2` use `by c_quotient(3)`. These are natural number sizes. |
| Alignment and no wrap | `by c_aligned(h)`, `by c_extent(h)` | [Linux and Windows offsets](fields.hthr). The alignment must divide the word modulus. The extent needs a bound on the containing object. |
| Transfer disjointness in **both** directions | `l.separated(r, w)` | [Live layout](layout.hthr) requires both regions, and the map is injective only on live bytes. |
| Fold offsets around one machine base | `by c_address` | [Concrete displacements](containers.hthr). This equality is between machine words. |
| Sign-extend a nonnegative value | `by c_sign_extend(small)` | [Promotion and widening](widen.hthr). The input must fit strictly below the sign bit. Keep the power of two symbolic for fast reference replay. |
| Prove a source-level `container_of` step | `by c_enclosing(range)` | [Nested offsets and one-past case](enclosing_tests.hthr). Check the origin, both bounds and the exact member displacement under the supplied pointer policy. |
| Relate the machine displacement to that step | `by c_container(allowed)` | [Job recovery](../dequeue/job.hthr) uses the byte range allowed by the source model. |
| Find an earlier field from an embedded pointer | `by c_sibling(allowed)` | [Job callback](../dequeue/job.hthr) at byte 8 from a node at byte 24. A load still needs its live region and contents. |
| Two machine ranges are apart | `by c_apart` | [Offsets and stack](tests.hthr) use modular 64-bit addresses. |
| A machine update preserves a range, or a load recovers a value | `by c_frame`, `by c_load` | [Write chains](tests.hthr) and [batches](batches.hthr). An unknown destination requires evidence. |
| A list of effects misses a range | `by c_away` | [Queue insertion](batches.hthr) with an explicit premise for the link through another pointer. |
| Interpret an x86 test of a word against itself | `c_sign`, `c_zero`, `c_nonzero` | [Flag rules](test.hthr) apply to the word tested, e.g. EAX even if the upper half of RAX is unknown. |
| Defined expression returns the same byte | `by c_identity` | [Structural proof](normalize.hthr) establishes a stronger word result for a variable, neutral operations and repeated comparisons. |
| The identity holds only after narrowing | `λ i => by c_byte(i)` | [Bit-vector proof](bytes.hthr) also checks definedness. Handles `x + 256` on a promoted byte. |
| Select all the code at a symbol | `by c_whole(checked)` | [Selection](routes.hthr) checks the start and the entire decoded interval, including any trailing padding. |
| Call an imported symbol | `by c_call(b"abort")` | [Call](routes.hthr) checks the instruction, name, symbol index, relocation and resolved destination. |
| Follow concrete replies through a C block | `by c_interact` | [Interaction trees](../control/README.md) check the exact command, argument, answer and continuation up to a pending call or a return. |
| Discharge a short-circuit test | `by c_short([false, false], ⟨left, middle, Refl()⟩)` | [Supply only evaluated operands](short_tests.hthr). The last equality checks the final result and that no answers remain. |
| Change state between operands | `by c_short_steps([(false, u), (true, v), (flag, z)], ⟨left, middle, right, Refl()⟩)` | [The next proof](short.hthr) must start in the state the previous proof produced. Each evaluated atom returns directly. Use `c_interact` for a visible call. |
| Reach a suffix after loads, stores and guards | `by c_steps([t, u, v], ⟨done, write, out, Refl()⟩)` | [Loop exit, action, untaken branch](steps_tests.hthr). Check the post-state of each statement and the remaining tree. [Worker selection](../threadpool/choose.hthr) uses seven steps. |
| Follow replies across loop iterations | `by c_iterate(2)` | [Choose enough depth](../control/README.md#check-a-loop) to cover this observation. The program has no fixed bound. A cut cannot prove a return or a pending call. |
| Compose two proven paths | `by c_then(first, Refl(), second)` | [Join the traces](../control/README.md#join-two-proofs) only if the first falls through at the exact state from which the second starts. |
| Prove safety under a service contract | `by c_safe([inv], proof)` | [Generate obligations](../control/README.md#prove-a-property-for-every-allowed-reply) for every allowed reply. Supply one invariant per loop, in source order. Use `[]` for a straight-line block. |
| Check a finite protocol for every path | `by c_protocol(law, free, [global, global])` | [Worker example](../threadpool/locks.hthr). Prove how the primitive calls and tests affect the state, give the initial fact and one proposed state per loop. The [checker](../control/certify.hthr) covers both arms and all exits. |
| Continue an induction through calls and replies | `by c_prepend(tail)` | [Worker histories](../threadpool/paths.hthr). Prove a prefix that reaches both the exact continuation tree and the exact trace of the supplied suffix. |
| Run up to an already proved statement | `by c_start(h)` | [Startup](../threadpool/boot.hthr) and [tests](start_tests.hthr). Follow calls, replies and silent work within one layer, then reuse the suffix at a sufficient recursive depth. |
| Go around a loop again | `by c_again(h)` | The [induction step](again.hthr) consumes the proposed trace up to another invocation at the same state. `h` supplies the remaining execution. |
| Wait inside an outer loop | `by c_nested(h)` | [The wait proof](../threadpool/schedule.hthr) retains both continuations, including the outer step. The inner loop must lead the body of an unguarded outer loop. |
| Split an iteration at shared code | `by c_again_at(h, code, state, trace)` | Supply the remaining statement, state and trace at a [join point](again.hthr). Both sides are checked. |
| Recover a value held across a returning call | `by c_callee(call, stable, held, back, more)` | [Callee](callee.hthr) uses the ABI and a proof that the value depends only on preserved registers. [Example](../submit/service.hthr). |
| Recover a particular register after a call | `by c_resident(kept)` | [Projection](resident.hthr) follows the same list index on both sides of a nonvolatile-state equality. [Three epilogues](../two_calls/restore.hthr) use it to restore the caller. |
| Call a function taking one pointer | `λ us => by c_unary(up, room)` | [Call](unary.hthr) checks a path with one return-address write, one direct call, the argument, a live pointer and the caller's preserved state. [Resolve](argument.hthr) distinguishes a retained pointer from a fresh symbol reference. |
| Return zero with `xor eax, eax` | `c_xor_int(z.gpr.rax)` | The [status proof](status.hthr) checks a 32-bit result after zero extension. The caller also needs the final ABI and memory proof. |
| Resume at a known instruction offset | `c_resume(program, stops, Q, k, v, here, proof)` | [Resume](resume.hthr) substitutes the proved PC before the first symbolic step, including a RIP-relative address calculation. |
| Address a local function or static variable | `by c_text(b"init_once")`, `by c_bss(b"once")` | [Static addresses](static.hthr) handle references to a named object or to its section plus an addend. |
| Read a function pointer from a constant slot | `by c_constant(b"uv__queue_work")` | [Two object relocations](../object/pool_slot.hthr) and a [linked fixup](../object/rebase.hthr) for ELF or PE. The actual word must still be present at the read. |
| Identify the address of a local function | `by c_local(b"uv__cancelled")` | [Local reference](local.hthr) checks either the function symbol or a section symbol at the same address. The section placement remains a link input. |
| Connect a parsed request completion to its whole local symbol | `by c_completion(parsed, decoded, path, exact)` | [Completion](completion.hthr) checks the ABI, static binding, entry and the equality of the proposed and decoded instruction lists. [The client](../notify/checked.hthr) also needs the actual PC, loaded code, memory and permissions. |
| Prove an indirect tail call from an embedded member | `λ us => by c_jump(a)` | [Jump](jump.hthr) checks the load, target, enclosing argument, stack, preserved state and memory in the symbolic execution. Works with a separate load or a memory operand. |
| Follow the active-count decrement and optional tail call | `λ us => by c_notify(a)` | [Both exits](../notify/README.md#check-both-machine-exits-after-a-counter-write) use the word read after the write. The [rule](notify.hthr) checks the request, status, stack and frame. |
| Bind that proof to a local symbol | `by c_indirect(decoded, path, exact)` | [Binding](../relay/local.hthr) checks ABI, entry, features, static binding and the instruction list. [Worker](../submit/machine.hthr) connects this to the source call through a live pointer slot. |
| Pass the original argument by a tail jump | `by c_tail(program, disp)` | [Transfer](routes.hthr) checks a direct jump or an indirect jump via a Windows import slot, including the C definition. |
| Call a provider and check its status | `by c_guard(program, Cold::program, by c_call(definition.call), by c_call(b"abort"))` | [Guard](guard.hthr) checks both exits. Use `program` twice when the handler is in the same symbol. |
| Connect a work callback to its actual lock wrapper | `by c_mutex(transfer)` | [Binding](mutex.hthr) checks the provider, type name, calling convention, linked address and presence of a return site. |
| Connect the next call to its unlock wrapper | `by c_release(transfer, wrapper)` | [Release](release.hthr) checks the callback edge, selected wrapper body, argument type, platform provider, ABI and destination. |
| Follow a chain such as `x->next->prev` | `by c_links_value(fact, [0, 1])` | [Read](links.hthr) uses a table of live objects, fields and initial links. The list assigns the two arguments. |
| Decide a pointer comparison | `by c_links_test(fact, [0, 1])` | [Test](links.hthr) needs equality or separation for the names it compares. |
| Compute a sequence of link updates | `by c_links(fact, [0, 1])` | [Execute](links.hthr) returns the exact heap with the latest write first. |
| Remove redundant writes or exchange stores | `by c_links_same(fact, [0, 1])` | [Compare](links.hthr) checks both runs and every location either run changes. |
| Describe the effects independently of store order | `by c_links_post(fact)` | [Postcondition](link_post.hthr) proves the final fields and preserves every other byte. |
| Keep an existing pointer across a link effect | `c_links_keep(step, record, field, old, facts)` | [Keep](link_keep.hthr) chooses a different field or finds a record inequality in the supplied facts. [Queue insertion](../queue/README.md#append-to-an-arbitrary-ring) needs two inequalities per direction. |
| Place two symbols in one text section | `by c_same_section` | [Shared section](same_section.hthr) checks the actual object and placement. A matching name is insufficient. |
| Protect a caller during nested calls | `by c_stack` | [All spills](stack.hthr) and the caller’s return slot must be disjoint from the new call. |
| Check a frame for repeated calls | `by c_activation(v)` | [Linux and Windows](frames.hthr) prove stack alignment modulo 16, room for the home area and separation of both the next return slot and home area from all saved words. The stores still need permissions. |
| Check a whole frame and recover all its saved words | `by c_stack_layout(v)` then `layout.restore(h, sp)` | [One induction](unwind.hthr) supplies the loads in reverse push order, the final stack pointer and the original return address. [Eight-register example](frames.hthr). Requires a frame at most as large as the address space and a proof that its protected words are intact. |
| Identify a direct call or tail jump inside a function | `by c_external(inside)` | [Check](transfers.hthr) the unlinked instruction, its symbol and relocation, the decoded linked instruction and destination for any load bias. |
| Prove a PC-relative argument with a large displacement | `by c_unary(up, room, arg := by c_argument)` | [Address calculation](address_arg.hthr) uses the x86 addition theorem. The same `arg` works in `c_tail_call`. |
| Check the result of `mov $imm32, %eax` | `by c_eax(x)`, `by c_negative_int(22)` | [Immediate](immediate.hthr) proves the low 32 bits of the zero-extended register. [Tests](immediate_tests.hthr) include -22 on Linux, -4071 on Windows and the minimum signed 32-bit value. |
| Preserve a second value across a call | `by c_keep_call(by c_unary(up, room))` | [Prepare a tail call](sibling.hthr) using a different nonvolatile register from the first argument. The returning callee must satisfy its ABI contract. |
| Stop at a direct call | `by c_offer(by c_keep_call(by c_unary(up, room)))` | Check the argument setup up to the exact call site. The [transfer proof](handover.hthr) then uses the relocation to execute the call. |
| Compose two calls and return to the original caller | `paired.run(setup, first, last)` then `result.back` | [Two services](paired.hthr) can change memory and have different preconditions. A [static argument](static_arg.hthr) loaded earlier needs a live register premise. The proof checks any fresh address calculation against its own relocation. |
| Resume after a service | `by c_service_return(stack, reply, safe)` | [The stack at service entry](preserved.hthr) accounts for the call's own push and identifies the Windows home area. The provider owes preservation of the protected words across its own execution. [Worker example](../threadpool/offered.hthr). |
| Verify a tail call after restoring registers | `by c_tail_call(up, sp, back, saved, extra, control)` | [Tail transfer](handover.hthr) checks the destination, argument, memory and direction flag. The jump must leave the original caller’s return address in place. |
| Restore from the actual frame | `by c_pop(home)`, `by c_return(home)` | [Positions](restore.hthr) are computed from the push history and current stack address. |
| Request an ABI postcondition | `by c_abi(back.reply, back.extra)` | [Caller](../queue_metrics_clients.py) projects PC, stack, flags and nonvolatile registers. No rule for a volatile result. |
| Check a reading against a concrete batch | `by c_readback(done, read, entry, parsed, fits, known, length)` | [Readback](readback.hthr) checks both 64-bit values and the timeout, including wrapping, singleton and empty cases. The old values must be known. |

Try [the five examples](link_tests.hthr). The two names may stand for
one object. Two stores to **different fields** still commute. A read
through a possibly different name at the same offset can stop the proof.
In particular, a known old value does not justify ignoring an intervening
write through an unknown alias.

An equality of bits does not settle whether a pointer assembled from
those bits is usable. The [pointer representation example](../representation/eval.hthr)
makes that extra step explicit.

**Writing a tactic.** When the entire result is evidence, declare its
type as a [`prop struct`](../../../docs/language/proofs-from-scope-design.md).
[`SameSection`](../object/same_section.hthr) is a small example. Its four
fields are equalities. With this declaration `by c_same_section` gets
both bodies from the goal and each default proof checks a different
equality. Ordinary records, including data such as the chosen instruction
sequence, still require an explicit term.

### Reuse an ordering proof at two levels

The [search](permutation.hthr) takes the first requested write, finds it
in the original sequence and asks for a proof at each crossing. Equal
prefixes pass through untouched. A repeated write to the very same
address can remain in both sequences without any disjointness proof.
The search needs a reflexive and transitive relation preserved by
prepending a write. At each crossing it must also preserve an arbitrary
common suffix.

* [`c_reorder`](reorder.hthr) works with allocation identities, offsets,
  typed pointer fragments, increments and failure. [Its exchange
  theorem](../writes/exchange.hthr) checks the reads as well as the writes.
* [`c_stores`](stores.hthr) works with concrete widths and symbolic
  64-bit addresses. A store already has its address and value. Its
  [exchange theorem](../transfer/shuffle.hthr) checks every byte after
  the common suffix. To use it on a machine program, first show what
  the instructions load, which writes execute and what permits them.

A one-byte overlap suffices to break the second rule. In
[`wrapped`](store_tests.hthr), storing `256` in two bytes starting at
address `−1` writes `1` at address zero. A second store clears that byte.
Reverse the order and the final byte changes from `0` to `1`. This is a
counterexample in the total machine memory model. It requires no
assumption that the processor would grant access to that interval.

### Prove a useful postcondition for both files

Use [`c_implements`](effect.hthr) to start from the actual load equation
in a [file comparison](../record/README.md#compare-two-files). For
example, `uv__queue_init` should leave two self-pointers. Write this
specification once, independently of the order of the stores.

```heather
theorem original: Links::Queue::Initializer(model, Old::Expanded::file) {
    λ a => by c_implements(loads(a).left)
}

theorem edited: Links::Queue::Initializer(model, New::Expanded::file) {
    λ a => by c_implements(loads(a).right)
}
```

[`Initializer`](../queue/initialize.hthr) specifies two typed pointer
assignments. [`Assigns::writes`](../record/effect.hthr) turns a grant for
the writes into a successful run from any heap with the specified result
at **every** address. `Initializer::run` then proves an empty ring and
preservation of every separate region. The old cells need no initial
values. For an increment, specify a list of actions with `Implements`
and give `Implements::effect` a trace that checks the reads as well.

The [compiler-free tests](../record_checks.py) use a second function
with a pointer and a four-byte count. They also try to omit a write,
duplicate a write, substitute a different pointer and widen the count.

### State what a caller can read

[`Contract`](../record/contract.hthr) joins the source proof to an
independence proof. Describe each final field by one `FieldChange`.
A `store` needs no initial value. A `counter` needs its old value.
`by c_contract(loads(a).left)` checks all pairs for overlap and
matches the changes to the parsed actions in any provably equivalent
order. The [source client](../record/contract.inc) changes `left` to
`right` to check the replacement. `Contract::establish` gives a run,
a heap equality and all final reads.

[`c_fulfill`](fulfill.hthr) connects that contract to a verified
object. Here is the [caller](../record/request.inc) for the old file.

```heather
theorem before: Request::Returns(target, Old::Expanded::file, selected) {
    λ own v s a m map x start live init p done =>
        Request::deliver(p, done, by c_fulfill(old_file, by c_contract(loads(a).left), start, live, ⟨init, Triv⟩,
            ⟨p, Option::some_inj(done), Triv⟩))
}
```

* `start` includes the actual code, write ranges, call and memory
  relation. `live` supplies one source region. The tactic checks the
  span of the fields and containment of **every machine store**.
* `init` gives the old counter. `p` and `done` bind the registers.
  [`deliver`](../record/request.hthr) reads the updated words from
  the postcondition while hiding the machine schedule.
* The two heaps have different frame rules. `h.source.keeps(by
  c_misses)` uses the final source fields. `h.preserved(_, by c_avoid)`
  uses the machine grants. [`padding`](../record/request.hthr) does
  both for the four-byte hole after the LP64 enum. The [controls](../record_checks.py)
  try the same claim on LLP64, violate each boundary by one byte,
  and repeat the very same destination in the parsed and claimed
  lists. Even a perfect match of lists needs disjointness.

[Run the two clients](../record/README.md#state-a-callers-contract-once)
on both C files and all ten objects.

### Move an increment before a store

GCC at `-O2` moved the increment of `active.count` before the store of
`BUSY` in [activate](../record/before.c). The LP64 counter is at offset 8.
In [this example](emit_tests.hthr), `typed` is the source order, `order`
is the order proposed by the compiler and `body` gives the updates at
64-bit machine addresses.

```heather
theorem moved: map.Models(typed(p, q), body(map.at(p), map.encode(q))) {
    by c_schedule(order(p, q))
}
```

[`c_schedule`](emit.hthr) checks each crossing on the typed heap, then
matches each operation to its machine address, width and value.
[`issue`](../writes/dynamic.hthr) gets the old value of a counter from
the bytes at that step. The [simulation](../writes/simulation.hthr)
works for any successful source execution and any representation of
the initial heap. The resulting bytes represent the original final
heap, including fields outside the update. No caller needs to supply
the old counter or prove a separate invariant for each intermediate heap.

`repeated` in the same file first stores a value, then decrements and
increments it. Overlap in program order is fine. [The rejection
tests](../record_checks.py) try to move an update across a store to
the same field or a possible alias. Other tests change just an offset,
width or direction. Decoding, machine permissions and the return path
are separate obligations.

### Check a straight-line return

[This test](issue_tests.hthr) checks the bytes for `mov [rcx+8], rdx`,
`inc dword ptr [rcx+4]` and `ret`. [`c_issue`](issue.hthr) matches the
needs of the decoded x86 path in execution order. The [access
proof](../writes/access.hthr) supplies read permission for each arithmetic
update from its write permission. It checks that no store touches the
return word. The tactic checks the final memory, stack pointer, direction
flag, calling context and nonvolatile registers. On Win64 these include
RDI, RSI and the low halves of YMM6 through YMM15.

```heather
theorem path: Path(Target::windows, code, body) {
    λ own pc v a us => by c_issue(a)
}
```

Use `Act::moved(base, bv(offset, 64))` for machine addresses in `body`.
The decoder's execution rules use this expression even at displacement
zero. [`c_emit`](emit.hthr) proves it denotes the sum. Keeping the same
form through the path proof makes the reference kernel much faster.
For GCC's five-instruction Linux `activate` path, writing out the sums
exhausted 750 million steps for one declaration. With `Act::moved` the
path replay finished with a limit of 125 million per declaration.

### Keep the return slot and other memory intact

The [Win64 example](issue_tests.hthr) writes a pointer and increments
an unsigned field. Neither store needs to touch the return address.

```heather
theorem covered(v: View): Confined(Range::mk(v.gpr.rcx, 16), v, body(v)) {
    by c_footprint
}
```

`(covered(v)).access(call, room, stack)` needs the normal call conditions,
permission to write that range and evidence it misses the return slot.
After the call, `(covered(v)).frame(end)` gives equality of the old and
new bytes on **every** range disjoint from that object. The address
proof is shared with `c_output`. It works for arbitrary lists of
ranges, including overlapping grants. It proves containment alone.
Separation from other memory remains a caller obligation.

### Grant two fields to one instruction

The [range tactic](store_bytes.hthr) can prove that a machine store
stays in the union of the granted bytes. The order of the grants does
not matter for this [example](store_bytes_tests.hthr).

```heather
theorem links(p: Linear):
    CoveredBytes([Range::mk(p + bv(8, 64), 8), Range::mk(p + bv(0, 64), 8)],
        [Range::mk(Act::moved(p, bv(0, 64)), 16)])
{
    by c_store_bytes
}
```

[`Across::join`](../transfer/across.hthr) works for any two adjacent
pieces, including a range that wraps at the end of the address space.
It splits at an offset inside the store. Every byte in either piece
must be backed by a grant. The proof transfers any property of granted
bytes, including write permission and separation from the return word.
Adding up the grant sizes would accept two copies of the same field.

The search tries a single range, two four-byte halves of an eight-byte
store, or two eight-byte halves of a sixteen-byte store. Other partitions
can use the general lemma. For the stronger claim that each whole store
lies in one grant, use `c_footprint`.

### Find the missing byte

Use [`c_cover_bytes(p)`](cover_bytes.hthr) to check the union of
several ranges relative to a common address. They need no particular
order or alignment and they can overlap. In this [example](cover_bytes_tests.hthr)
two four-byte grants and an eight-byte grant cover the same store.

```heather
theorem split(p: Linear):
    Object::Effect::CoveredBytes(
        [Range::mk(p + bv(12, 64), 4), Range::mk(p + bv(8, 64), 4), Range::mk(p, 8)],
        [Range::mk(p, 16)])
{
    by c_cover_bytes(p)
}
```

[The algorithm](../interval/gap.hthr) subtracts a grant and checks the
two intervals that remain. It visits the left one first. When coverage
fails, [`hole`](../interval/hole.hthr) proves the reported offset is
missing and that every earlier offset of the request was covered.
For multiple requests the first failure in the list wins. For example,
grants for bytes 0–7 and 7–14 have total length 16. A 16-byte write
still fails at byte 15. The [negative tests](../tactic_checks.py)
check the byte number as well as the failure.

An inclusion of natural offsets [implies](../interval/linear.hthr)
an inclusion of machine bytes for any 64-bit base, even when addition
wraps. Offsets separated by a whole address space can refer to the same
byte. [`c_gap`](gap.hthr) checks that each interval ends at or below
2⁶⁴ before proving the requested inclusion impossible. Under this bound
[`Intervals::exact`](../interval/counterexample.hthr) proves equivalence.
The [wrapping example](gap_tests.hthr) gives a counterexample without
that bound. Offsets 1 and 2⁶⁴ + 1 lead to the same address.

### Split a buffer of unknown length

[`c_partition`](partition.hthr) checks a list in address order without
computing the lengths. The [result](../transfer/partition.hthr) works
both ways. `joined` covers the whole range with the grants. `split`
authorizes each part using the whole. Both permit empty parts.

```heather
theorem two(p: Linear, n, m: ℕ):
    Object::Effect::Partition(p, n + m, [Range::mk(p, n), Range::mk(p + bv(n, 64), m)])
{
    by c_partition
}
```

The [same tests](cover_bytes_tests.hthr) show how to swap the two
grants and instantiate a symbolic result at a large size. In one K1
reference run, direct reduction of the interval comparison for
1,000,000 bytes and a final byte used 197,012,814 steps. The structural
proof of `two` used 1,025. With the total stated as 1,000,001, even
comparing `1000000 + 1` inside a concrete goal was expensive. Proving
`n + 1 = Succ(n)` once and applying it to the numeral kept every
declaration below the standard four-million-step budget. The final
application used 966 steps. These are declaration costs, excluding
imports and the proof of the reusable rules.

### Check two stores fused into one

GCC often implements `p->a = x` and `p->b = x` with `movq`,
`punpcklqdq` and `movups`. It can do this when the two pointers lie
side by side. The caller has two permissions, each for eight bytes.
The machine asks to write sixteen bytes in one instruction.

* [`c_fuse_at`](fuse.hthr) checks the widths, addresses and both
  values. `together` supplies all sixteen permissions, including
  when the first field lies partway into the object.
* [`c_wide`](wide.hthr) checks the proposed instruction effect.
  The [lane proof](../install/packed.hthr) accounts for every byte of
  both pointers. The [plan](../writes/plan.hthr) also proves equality
  everywhere else and recovers the saved return address.
* [`Cut::execute`](../writes/checkpoint.hthr) joins two local proofs
  for the actual code. The first reaches the byte before `ret` with
  the specified memory and registers. The second checks the return
  from any state satisfying that claim.
* For an [ordered access trace](../record/README.md#check-every-data-access),
  the generator saves the entire [prefix](../object/straight_prefix.hthr)
  through the store. [`Straight::finish`](../writes/report_ret.hthr)
  proves the final stack read and jump once for an arbitrary intermediate
  state. This keeps the vector computation out of the return proof.

Here is the [test with two different input registers](fuse_tests.hthr).
This one starts the pair at offset eight. The generator also uses
the rule when both inputs are the same register.

```heather
theorem issued(own: Rights, v: View, a: Access(own, v, body(v))):
    store(v).Issued(Target::sysv, own, v, body(v))
{
    by c_wide(a, by c_fuse_at(a, v.gpr.rdi, 8, v.gpr.rsi, v.gpr.rdx))
}
```

Separating the return avoids reducing the vector expression inside
the load of the return address. The single proof for a 13-byte GCC
path exceeded 525 million steps in the reference kernel. Both pieces
of the same path checked at 130 million per declaration. The machine
still needs a CPU and thread context that support the instructions.
The result compares final bytes and grants no atomicity to the store.

### Recover one word from a stack frame

Suppose the caller pushes R14, RBX and a padding word. Its epilogue
skips the padding, restores RBX and R14, then returns. The proof knows
the current stack pointer `sp` and has a `Home` proof `h` that the
return address and saved words have survived the calls.

```heather
have pop_rbx: Work::Pop(own, z.mem, z.gpr.rsp + bv(8, 64), v.gpr.rbx) :=
    by c_restore_word(frame, h, sp);
have caller: Work::CallerWord(own, z.mem, v, z.gpr.rsp + bv(24, 64)) :=
    by c_caller(frame, h, sp);
```

Each `Pop` gives read permission and an equality for the loaded word.
`caller.top` identifies the stack pointer just before `ret` and
`caller.target` gives the return-address load. The
[proof](stack_word.hthr) adds offsets as natural numbers until the
point where they are used as addresses. The word laws and the bound
on the size of the saved area justify this even if an address wraps.
The return instruction must still execute.

Use this when only some words need to be loaded, or the epilogue
skips a padding push. [Unwind](unwind.hthr) gives all the loads in
reverse order in a single induction. For more general addresses and
stores use [`c_pop` and `c_return`](restore.hthr).

[Seven examples](stack_word_tests.hthr) include shadow space and
a Windows frame with eight saved registers. Their 709 entries checked
in 42 ms in arena and 114 ms in the reference kernel in one run.
The [negative checks](../tactic_checks.py) try the wrong register,
a skipped word, a one-byte error and an early return, among others.
The [return generator](../return_assembly.py) uses the same two rules
for the public submitter and the completion loop.

### Check relative jumps without evaluating the adder

The [displacement rules](displacement.hthr) start from the byte
offset immediately **after** the decoded instruction. The result is
a 64-bit offset from the start of the symbol, written as a natural
number. It can point outside the body.

| From | Displacement | Proposed target | Proof |
| ---: | ---: | ---: | --- |
| 161 | +89,679 | 89,840 | `by c_forward` |
| 147 | −39 | 108 | `by c_backward` |
| 12 | −2,068 | `2^64 - 2056` | `by c_earlier(2056)` |

For a destination before byte zero, the argument to `c_earlier` is
the distance **before the symbol**. In the last row 2,056 + 12
must be 2,068. [Tests](displacement_tests.hthr) include a jump to
byte zero and a call one byte before it. `Displacement::before(1)`
names the latter offset. Keeping the subtraction under that definition
made the reference check much cheaper than spelling out the largest
64-bit integer.

The three rules use word addition and subtraction lemmas. They check
only the target computation. The caller still needs the instruction,
the right to land there and any claim about a named function. In a
reference replay the direct reduction of `Path::target(161, bv(88223, 64))`
ran out at 220 million steps. All seven examples replayed together in
both kernels at 20 million steps per declaration, 321 entries and zero
axioms.

### Supply a branch destination once

For `Program::Paths`, give [c_via](via.hthr) the byte offset, its
proof and the rest of the path. This [branch](via_tests.hthr)
jumps to byte four or continues to a jump back to byte zero.
The postcondition distinguishes the two program counters.

```heather
λ _ => by c_via(4, by c_forward,
    (λ _ => Inl(Refl()), λ _ => by c_via(0, by c_backward, Inr(Refl()))))
```

[Path::checked_step](../../../lib/x86/Thread/Asks.hthr) substitutes
the proved destination into the ordinary instruction rule. Both
branches still need proofs. Calls still need a writable return slot,
the actual return PC and a right to land when the target is outside
the code. `Program::follow(Path::Targets::supply, …)` runs this
form with the same placement, feature and decoding requirements
as [Program::run](../../../lib/x86/Thread/Program.hthr).

When a block stops immediately **before** a direct call, use
`by c_site(bv(4, 64), by c_forward)` for a displacement of four.
The corresponding [tail-jump proof](tail_site.hthr) is
`by c_tail_site(bv(4, 64), by c_forward)`. The two rules check
different control transfers even with identical displacement bytes.
[The rule](site.hthr) checks the instruction at the claimed offset,
its length and its destination. Linking the call to a named symbol
and proving a response are separate obligations.

### Carry a branch condition across a block boundary

The [six-byte example](flag_tests.hthr) tests EDI, then branches to
one of two returns. We want to know **which input** makes the branch
jump. The high half of RDI is immaterial. Split the proof at byte two,
where TEST has set the flags and JNE has yet to read them.

```heather
theorem test: Routine::Segment(code, [], 0, [2], start, Routine::Checkpoint(2, flag)) {
    λ _ _ z _ _ => Routine::Checkpoint::mk(Refl(), c_test_zero(input(z)))
}

theorem branch: Routine::Next(code, [], 2, [4, 5], start, flag, exit) {
    λ _ _ _ _ _ h _ => by c_via(5, by c_forward,
        (λ jump => Inl(⟨h.taken(jump), Refl()⟩), λ stay => Inr(⟨h.skipped(stay), Refl()⟩)))
}
```

[ZeroFlag](zero_flag.hthr) names the word and the actual bit. Its
`zero` and `nonzero` proofs handle JE. Use `taken` and `skipped` for
JNE. Use `c_compare_zero(n)` for a comparison against zero, or
`c_test_eax(n)` after a 32-bit load clears the upper half.

[Routine::across](../object/checkpoint.hthr) composes the two blocks
with `Eventually::then`. The first must establish both the PC and
the intermediate facts. The second must work for **every** state
satisfying those facts under the original entry conditions. It
cannot assume unmentioned registers kept their values. The same
rule can carry a [packed vector](../submit/packed.hthr) into a store
or [an idle count](../post/gate.hthr) into the wake-up decision.

### Read a negative integer in EAX

The five bytes `b8 ea ff ff ff` set EAX to `0xffffffea`. When
the C caller reads a 32-bit result, use the following goal.

```heather
theorem linux: Act::low(Size::b32, Bits::zext(64, bv(2^32 - 22, 32))) = bv(0, 32) - bv(22, 32) {
    by c_negative_int(22)
}
```

This uses the same 32 bits as the immediate 4294967274. Keeping
the subtraction visible lets [the proof](immediate.hthr) add back
the magnitude and cancel it in the word ring. The bound is for
natural subtraction. The rule proves a bit pattern and makes no
claim that negating an arbitrary C `int` is defined.

### Combine the rules

In [dequeue/links.hthr](../dequeue/links.hthr), `c_frame` proves a
reloaded link still points to the sentinel. `c_link_schedule` then
accounts for both stores, including the singleton case. In
[dequeue/job.hthr](../dequeue/job.hthr), write the displacement as
`bv(16, 64).neg()`. The field tactic proves the small equation
`24 = 8 + 16`. This keeps the reference checker from having to evaluate
arithmetic on a natural number near 2⁶⁴. The C rule separately needs
permission to go back 24 bytes. Reaching the same integer address
alone gives no such permission.

The [wrapper experiment](../README.md#prove-the-wrapper-called-by-the-callback)
uses the same two calls for ten Linux functions. GCC places the failing
call in a separate cold section. Clang puts it after the normal return.
The two `c_call` terms check the calls at their respective sites. The
`c_guard` term also checks which condition takes which exit. Swapping
the branch sense keeps both calls intact and breaks that proof.

On Windows, `c_tail` checks the instruction that reads an import slot.
The destination depends on what the loader put in memory. To continue
past either kind of transfer, supply a contract for that actual provider.
The code can reach the provider even when the provider never returns.

### Check each byte as a number

A proposal for [`c_scan_codes`](scan_codes.hthr) consists of one
pair per token. The first list gives the byte values. The second
gives the following whitespace. The final argument supplies the
leading whitespace.

```text
theorem field: stream.whole(b" p->x;\n") = Ok([b"p", b"->", b"x", b";"]) {
    by c_scan_codes([([112], []), ([45, 62], []), ([120], []), ([59], [10])], b" ")
}
```

The parser still takes a list of bytes. Its predicates convert
`u8` to natural numbers repeatedly. A boundary check can ask whether
the same byte is a letter, a digit, punctuation and whitespace.
[`Codes::roundtrip`](../source/codes.hthr) justifies keeping the
numbers for all these tests. [Lookahead](../source/code_look.hthr)
covers newlines and `#`. [Token checks](../source/code_word.hthr)
cover the two special cases `--` and `'\0'` as well as ordinary
tokens. [`Codes::tests`](../source/code_scan.hthr) proves equality to
the previous checker for every bounded proposal. An out-of-range
value like 353 cannot be used to spell `a` (97).

On the [packet caller](../record/packet/deliver.c) the reference
kernel used 179,215,650 steps for the old `scanned` declaration.
In a separate measurement the boundary and gap test alone used
172,149,574. With the same source bytes and tokens, the numeric
test took 4,898,231 and the bounds check took 960,211. The generated
caller proof with `c_scan_codes` took **12,170,451** steps for the
whole `scanned` declaration. Counts are per declaration and exclude
the one-time proofs of the generic rules. The reference limit for the
generic rules and five scanner examples was 40,000,000 per declaration.

## Check the tactics

From the checkout root, run the positive examples and deliberate
mistakes. The two-client test uses `proof_slice` to check that
selections come from the supplied client modules, even when an
imported theorem with a valid proof is also present.

```sh
cargo build --release -p heather-k1-cli
cargo build --release -p heather-k1-modules --example proof_slice
python3 examples/c/tactic_checks.py
```

## Edit a proof

From the repository root, build once and open a non-exporting client.

```sh
cargo build --release -p heather-k1-cli
cargo build --release -p heather-k1-modules --example proof_edit --example proof_slice
target/release/examples/proof_edit examples/c/tactic/objects.hthr
```

After `ready`, enter a file path such as `examples/c/tactic/objects.hthr`
on each line. Edit the file and enter its path again. Each reply gives the
request number, number of new slots and microseconds for the whole edit.
An error rejects that request and the session continues. End input to
finish. A session with any rejected requests exits unsuccessfully.
Use `--out NEW_DIRECTORY` after the template to also export a complete
standalone `.k1` file for each accepted request. With
`--out NEW_DIRECTORY --only PATH` the editor still checks every request,
but only saves accepted submissions of that exact path. Request numbers
include rejected and unsaved edits. For example, an editor can send two
drafts and a final buffer using one set of imports.

```sh
target/release/examples/proof_edit examples/c/tactic/objects.hthr \
    --out target/saved --only final.hthr draft1.hthr draft2.hthr final.hthr
```

If the last check succeeds this writes `target/saved/3.k1`, even if
one of the drafts failed. The exit status still records the failure.

The [edit session](../../../crates/k1-modules/src/lazy/edits.rs) pins the
imports and checks their linked proof in the arena kernel once. Each
replacement goes through elaboration, linking and kernel checking.
The session rolls back on success and failure. No edit becomes a premise
of the next. An axiom or a changed import list is rejected. **Restart if
an imported file changes.** The template determines the module and imports,
including resolution of relative paths. Use a separate process to replay
the export if you want a fresh check.

## Measure the same statement two ways

```sh
python3 examples/c/rapid.py --out target/c-times --rounds 15
```

[The driver](../rapid.py) holds the seven word goals fixed and changes
only the proof terms. It alternates order, excludes one warm-up per
variant, and times whole edits with export off. For each repeated client
it separately exports a standalone proof, compares every byte with an
ordinary check, replays the full file in the arena, then extracts the exact
dependency closure of the named theorems for replay in both kernels.
`report.json` contains all samples, digests and unfinished slot names.

| Complete buffer | Theorems | Import slots | Open once | Median edit | Slice slots | Arena / reference replay of slice |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Structural byte identities | 7 | 5,821 | 3.61 s | 16.1 ms | 413 | 50 / 175 ms |
| Same identities with bit vectors | 7 | same | same session | 86.0 ms | 820 | 73 ms / 7 unfinished |
| Source regions, copies and stores | 13 | 5,459 | 1.96 s | 32.8 ms | 281 | 12 / 207 ms |
| Layout and alignment | 4 | 12,232 | 5.52 s | 34.6 ms | 451 | 75 / 615 ms |
| Machine ranges, stores and loads | 7 | 11,656 | 2.60 s | 93.3 ms | 500 | 56 / 630 ms |
| A batch of three writes | 3 | 11,679 | 3.50 s | 114.0 ms | 507 | 35 / 364 ms |

This run used release binaries in a shared Linux workspace with other
checks running. The word medians differed by a factor of 5.4. Individual
structural edits ranged from 12 to 153 ms, bit-vector edits from 47 to
639 ms. The reference run at 200 million fuel left precisely the seven
bit-vector proofs unfinished. All arena runs finished with zero axioms.
The timings exclude editor I/O, compiler invocation and certificate export.

The layout row is a follow-up measurement. The original version also
imported the compiled copy routines and their instruction semantics.
Opening 23,670 slots took 26.70 s with a 38.3 ms median edit. Moving the
[live address map](../transfer/locations.hthr) into its own file removed
11,438 slots from setup. The extracted 451-slot proof is byte-identical
in both runs, as is the full proof for [word stores](../transfer/assign.hthr)
that still import the copy contract.

To avoid measuring the same input repeatedly, add `--byte-study DIRECTORY`
pointing at a run of [byte_study.py](../byte_study.py). One five-target
run had 480 optimized builds, with 245 different pairs of expanded text
and complete object bytes. The driver submitted a fresh proof for each
distinct pair. Opening 28,960 imports took 42.66 s once. All 245 edits
checked in a total of 33.58 s, with a 105 ms median and a 93–135 ms
interquartile range. The [aggregate proof](../byte_proof.py) is the
separate, exportable check of those pairs.

For a sequence of different source edits, see the [queue study](../../../docs/surveys/c-libuv-queue.md#reuse-the-parsed-library).
Saving the library as checked data moved the median for a complete edit
from 1,167 to 104 ms. All 120 edits still went through the C reader.
The [reproduction commands](../queue/README.md) include both variants.

### Repeat a four-store proof

```sh
python3 examples/c/rapid.py --assignments-only --out target/c-assignment-times --rounds 21
```

This compares three proofs of the [same heap equation](../writes/README.md#check-the-four-writes-many-times).
All open the same 6,616 imported entries, once in 2.09 s. The theorem
name, hypotheses, source bytes and postcondition stay fixed. The driver
rotates the order, discards one warm-up per proof and checks the **whole
edited theorem** each time. The first column excludes proof export.

| Proof | Median edit (range) | Selected entries | Arena replay | Reference replay |
| --- | ---: | ---: | ---: | ---: |
| [Direct](../writes/client.hthr) `c_init` | 75.4 ms (69.3–81.8) | 678 | 133 ms | 263.54 s |
| [Checked plan](../writes/reuse.hthr) `c_assignments` | 15.4 ms (13.6–18.2) | 810 | 72 ms | 3.77 s |
| [Inferred plan](../writes/inferred.hthr) `c_resolve` | 20.2 ms (17.9–23.2) | 813 | 85 ms | 3.75 s |

After the timing pass, each export matched a fresh check byte for
byte. Both kernels replayed the selected proof from scratch, including
its parser dependencies. Reference replay allowed 4.5 billion steps
per declaration. The direct proof can take several minutes.

The two shorter edits share a checked parse of the fixed source. They
still prove permissions, the intervening read and the exact heap
effect for arbitrary bindings. Editing the C itself needs a fresh
parse. Replay columns are single samples on a shared machine. Another
run gave 46, 81 and 72 ms in arena and 335.34, 4.42 and 4.05 s in the
reference kernel. The order of the arena results varied. The large
reference cost comes from reducing the parser in the direct proof.

## What a call needs

In [the two small entry proofs](entries.hthr), `c_unary` sees the
caller's view and the proposed callee view. It checks the destination,
the eight-byte push and its contents, direction flag, argument, saved
pointer and remaining preserved state. Changing `rdi` alone gives
`wrong pointer argument`. Changing `rbx` alone loses the pointer
that the caller still needs.

With `lea` the machine model has a fast path for zero displacement.
Reducing the branch for a large constant in an open proof can be
expensive. `c_argument` checks the instruction's actual expression
and uses `Follows::moved_sum` to reach the specified argument.
The theorem covers zero, nonzero and symbolic displacements.
The [Windows example](../../../issues/small-kernel-c-loops.md#effective-addresses)
keeps the two linked displacements intact.

`c_target` reads a pointer in the callee's memory. A slot at offset
16 fits in a 24-byte record. Giving write permission to just the first
23 bytes still leaves its last byte uncovered. The [job proof](../job/README.md)
uses this rule twice, once for each pointer in a packed store.

## Read the condition of a loop

To try one expression, run this from the checkout root after building
Heather and the `proof_slice` example. Give the driver a preprocessed
expression without a trailing semicolon. It writes the proposed tree,
the checkable Heather file, the wire files and a receipt under `--out`.

```sh
cargo build --release -p heather-k1-cli
cargo build --release -p heather-k1-modules --example proof_slice
printf '%s\n' 'i < n && xs[i] != c' > target/guard.inc
printf '%s\n' '(i<n) && (xs[i] != c)' > target/grouped.inc
python3 examples/c/expressions.py target/guard.inc --out target/guard-parse
python3 examples/c/expressions.py target/guard.inc \
  --same-tree target/grouped.inc --out target/guard-edit
```

The [driver](../expressions.py) proposes a tree and a proof of each
subexpression. The proof checks the original reader on the exact input.
With `--same-tree`, [the edit rule](same_tree.hthr) requires two
successful parses to the same tree. It also gives equal elaboration
results under **any** common name, member and array resolution.
Those results can both be failure. This is a sufficient check for a
parenthesis edit. It refuses changes that require arithmetic reasoning,
including `i + n` to `n + i`, and catches reassociation of subtraction.

The input language is [the expression grammar](../source/expressions.hthr).
It covers subscripts, member paths through `->`, the listed binary
operators, integer literals, an optional unsigned cast, parentheses
and `__builtin_popcountll`. It has no general function calls, side
effects, logical negation, signed casts or literal suffixes. This
reader's `standard` assumes 64-bit `size_t` and `z_size_t`. Pass extra
unsigned typedefs explicitly, e.g. `--typedef uLong=32` for the
Windows zlib wrapper. The checker validates the spelling, but the
choice of width is an input assumption. Check it against the header.
The driver requires both kernels to finish. Large literals can still
exhaust the reference budget.

The [byte search](../expr/examples.hthr) uses `i < n && xs[i] != c`.
The grammar has to read `xs[i]` as one operand, bind `!=` tighter than
`&&`, and leave the guard on the left. Getting any of these wrong
would change what a later proof of bounds or evaluation order means.

* `c_tokens` rechecks each byte in a proposed tokenization against
  [Source::tokens](../source/token.hthr), including every gap. This
  reader takes `--` as two tokens. The record reader's `c_scan_codes`
  checks one token there. Their byte and boundary proofs are shared.
* `c_name` checks the keyword list and the current typedefs once per name.
  `c_infix` proves a step of the parser's left fold at a specified level.
  The rule checks which operators belong there and that a tighter level
  has stopped. For `n - i - c << n`, extend the same prefix twice for
  subtraction, close it, then begin the shift.
* `c_expression` yields the original reader's exact result. `c_parsed`
  joins that to the scan. The [prefix rules](../expr/level.hthr) also
  work before a delimiter in a longer input. Their recursion bound
  depends only on the tokens consumed.

With 40 million steps per declaration, direct `Refl()` for
`expression(standard).whole(words) = Ok(predicate)` ran out in the
reference kernel. The same claim took 1,945,168 steps with the rule.
Each of the four name proofs cost 1.24–1.58 million, the scan 602,267
and the final join 2,176. Both kernels replayed all 571 selected entries
including the shared rules and the subtraction example. The
[rejection checks](../expression_checks.py) change a token, a token
boundary, the operator level and the bracketing. This proves parsing.
The validity of the load is a separate obligation.

## Is `(T)-1` subtraction or a cast?

The [two proofs](../expr/ambiguity.hthr) share a byte string and a
tokenization. They use the same `expression` parser.

| Environment | Parser branch | Result |
| --- | --- | --- |
| `T` is an ordinary identifier | `c_group` and `c_infix` | subtract the signed literal `1` from `T` |
| `T` names a 32-bit unsigned type | `c_typedef` and `minus_one` | unsigned 32-bit maximum |

`interpreted` continues through the real expression elaborator and
gets four `0xff` bytes, for any surrounding references. The reader
accepts the specific negative form `(T)-1`. This rule does not give
it C's general unary minus. See [other examples](../expr/examples.hthr)
for the cast of a population count and a path through two fields.
The field names have a separate namespace.

Writing `2 ^ 32 - 1` in the goal produced the numeral `4294967295`
in the proof file. The width-polymorphic rule had a subtraction there.
Comparing those by reduction exhausted 250 million reference steps.
[Limit::maximum](../expr/bounds.hthr) keeps the bound as a function of
the width on both sides. `Limit::all` proves the bit pattern at every
width. With that representation the parser proof took 291,318 steps.
The combined selection including the typed example, the byte search
and the field path passed both kernels at 40 million per declaration
(691 entries, no axioms).

## Which if takes the else?

Compare these statements from [the branch proofs](../syntax/branches.hthr).

```c
if (i < n) if (i != k) return i; else return n;
if (i < n) { if (i != k) return i; } else return n;
```

In the first line the second return requires `i < n` and `i == k`.
In the second line it requires `i >= n`. The two parse proofs use
the same tests and returns. Only the placement of braces differs.

[Stmt](../syntax/statement.hthr) records whether a final `if`
can still accept an `else`. A loop passes this property through
from its body. A [block](../syntax/block.hthr) consumes a closing
brace. The [c_else rule](statement.hthr) demands that the proposed
first arm can finish before `else`. Asking it to associate the first
line with the outer `if` gives `an inner if would consume this else`.
`c_statement` checks a full input against `Source::command`, including
the semicolon of a return. These examples establish syntax before any
facts about values or reachable states are used.

## Read a loop with two initializers

In [the loop example](../syntax/bodies.hthr), the two initializers
have the same type. One calls a function and the other reads a name.

```c
for (size_t i = start(), j = n; i < n; i++) out[i] = j;
```

[c_declare](update.hthr) checks the type once. The [comma rule](../syntax/arguments.hthr)
works for both `i = start(), j = n` and `fold(i, n)`. It leaves the
terminator to the surrounding parser. Even `start()` requires a proof
that the [expression parser refuses the closing parenthesis](../syntax/empty.hthr)
without consuming it.

`c_rhs` uses a completed expression on a right hand side. For a
name such as `n` the call parser consumes the name, fails to find
`(` and [retries](../syntax/right.hthr) from the original position.
For the call use `Right::invoke` with the argument list instead.

The last two lines of the proof use the names and the test `first`
defined for the branch examples.

```heather
have write := Update::store(out, left, j.variable.direct(j.paren).raise(9));
by c_statement(Stmt::counted(setup, first, Update::increment(i), c_update(write)))
```

`c_update` adds the semicolon to the store. The step `i++` ends at
`)`. [Stmt::counted](../syntax/counted.hthr) checks that the parser
places the step after the store and scopes the declaration over the
loop. It makes no claim about array bounds or termination. The
[negative checks](../syntax_checks.py) add a semicolon to the step,
change the declaration type, swap the arguments of a call and reverse
the arms of a conditional return.

## Compare two complete definitions

Try [a branch](../syntax/branch.c) and [a conditional return](../syntax/conditional.c).
These files also change the order of `static inline` and spell the
result type `unsigned` and `unsigned int`. Run from the checkout root
with the release CLI and `proof_slice` built.

```sh
python3 examples/c/definitions.py examples/c/syntax/branch.c \
  --same-tree examples/c/syntax/conditional.c --out target/smaller
```

Open `target/smaller/client.hthr` at the last two theorems.
[c_same_definition](same_definition.hthr) requires both files to parse.
It checks the name, storage, inline marker, visibility, parameter names
and types, result width and command tree. The grammar represents both
return forms as one `choose` with two returns. The final theorem says
the [graph reader](../syntax/parsed.hthr) gives the same answer for
every common list of imported prototypes. That includes errors. The
proof of matching syntax alone cannot establish that the function
loads successfully, terminates or computes the minimum.

Use just one input to check its parser result. Each file must contain
one definition in the [expanded grammar](../source/grammar.hthr).
Remove includes, line markers and comments in preprocessing. In
addition to the [standard type assumptions](../source/expressions.hthr),
`--typedef T=32` declares an unsigned type of that width. The receipt
in `report.json` records the source digests, extra assumptions, parsed
trees and the two replays. The Python [statement](../statements.py) and
[function](../definitions.py) readers propose proofs. The kernels check
the source bytes, token boundaries and parser results.

Try changing `<` to `<=`. For these two unsigned arguments both
versions still compute the minimum, but the command trees differ.
Proving this change requires reasoning about values.

## Prove the same result with a different test

This time compare `if (x < y) return x; else return y;` with
[`return right >= left ? left : right;`](../select/inclusive.c).
When the arguments agree the two functions choose *different*
arguments. A comparison of syntax or branch traces would miss why
the replacement works.

```sh
python3 examples/c/definitions.py examples/c/syntax/branch.c \
  --prove-as minimum --same-result examples/c/select/inclusive.c \
  --out target/prove-smaller
```

| Option | What the checked theorem gives you |
| --- | --- |
| `--typed` on one definition | A successful read into a closed graph. The reader needs no imported functions. |
| `--prove-as minimum` or `--prove-as maximum` | The typed graph plus the exact result on **all** pairs of unsigned words. |
| Add `--same-result FILE` | Both functions have exactly the same successful result on each input pair. |

[The theorem](../select/extremum.hthr) keeps each file's type environment,
linkage and name separate. A successful read supplies an actual statement
tree in [`Subject::Only`](../syntax/subject.hthr). A run of those statements
exists for the given return value and every run returns that value. The
proof uses [agreement with the graph](../flow/agreement.hthr) and uniqueness
of execution. This is a result about the two function bodies. Linking,
preprocessing and binary code are separate questions.

[`c_in_scope`](translate.hthr) infers the statement under the proposed
parameter and local table, then `c_statements` checks it against the whole
definition. There is no Clang graph in this command. For shorter proofs
`c_translate(d)` also infers the table. The selection rules recognize a
branch and two returns, including a guard with an early return. They cover
`<`, `>`, `<=`, `>=`, swapped operands and switched return arms. The two
parameters and return must have the same word width. The underlying
[`c_choose`](choose.hthr) accepts more general expressions given proofs
of their values.

Try asking for `maximum` on the first file. The tactic fails at
`c_extremum`. This is a refusal to certify, not a proof of the opposite
property. [The controls](../definition_checks.py) also change one return,
shift a comparison operand and flip a relation.

## Where does the conversion happen?

Give `a` type `uint32_t` and `b` type `uint64_t`. Return a `uint64_t`.
The [three type proofs](../typing/widths.hthr) check the width of the
operation as well as the width of each operand.

| Return expression | Operation | Conversion of the left operand or result |
| --- | --- | --- |
| `a + b` | 64-bit addition | Widen `a` before adding |
| `a >> b` | 32-bit shift with a 64-bit count | Widen the result |
| `(uint64_t)a >> b` | 64-bit shift with a 64-bit count | Widen `a` first |

For a count of 32 the second expression has undefined behavior. The
third is defined and gives zero. A result type check alone would
miss the difference. [The negative tests](../syntax_checks.py) try
to exchange the two shift trees and to prove the sum for subtraction.

```heather
theorem shift: f(Raw::binary(b">>", a, b)).statements() = Some(late) {
    by c_statements(f(Raw::binary(b">>", a, b)), late)
}
```

[c_statements](statements.hthr) proves the equation with the source
reader. It checks the names, resolves each [expression](../typing/inferred.hthr)
in its lexical scope and applies the [conversion rules](../typing/join.hthr)
at the operators, assignments and returns. The [command rules](../typing/command.hthr)
pass the names exposed on the left of a sequence to the right.
The [assignment rules](../typing/assign.hthr) distinguish finding a
local slot from being allowed to read it in this scope.

For a larger body, give `c_typed` the parameters, local slots in
declaration order, return width and imports as a `Bindings` value.
The outer check still matches the supplied bindings to those found in
the actual definition. This saves the prover from expanding the
entire function while looking up a local. [The final rule](../syntax/finished.hthr)
requires a closed statement and recovers its actual emitted graph.

## Prove an accumulator update

[Try the update or a replacement C file in a live session](../contract/ask.md).
The [whole loop](../contract/folding.hthr) still needs initialization, a
test, a stride and a return. Within those proofs, `c_expect("increment the
index by one and repeat the test")` uses the equation in the current goal.
The checker must be able to compute both sides to the same value. On a
failure the message identifies the missing property at that step.

[The C dot product](../../../bench/programs/dot/dot.c) adds a product to
`total`. A useful test is passing the same array twice. At index `i` we
already know `xs[i] = x`. [One lookup fact](calculate_tests.hthr)
supplies both reads, including when the accumulator wraps.

```hthr
theorem square(xs: List<u32>, n, i, t: u64, x: u32, inst here: Tactic::Query::Found(xs.get(i.to_nat()), x)):
    Imported::dot.Step((xs, xs, n, ()), State::running(3, (Some(t), Some(i), ())),
        State::running(4, (Some(t + x.resize(64) * x.resize(64)), Some(i), ())))
{
    c_assign(Imported::dot, (xs, xs, n, ()), (Some(t), Some(i), ()), 3)
}
```

[The assignment rule](calculate.hthr) looks up the instruction in
`f.code`. It gets the destination, expression and next program counter
from that instruction. The [read rule](fetch.hthr) needs a successful
lookup in the corresponding input list at the evaluated index. These
read-only arrays may coincide. In the [whole loop](../dot.hthr) the
induction step uses bounds in each list. The explicit cast on `xs[i]`
also makes C widen `ys[i]` **before** multiplication.

To go back to the definition and its typedefs, run the following command
after [building the tools](../README.md#replay-the-imported-function-in-both-kernels).

```sh
python3 examples/c/read.py bench/programs/dot/dot.c dot \
    --prove-as dot --both --load target/dot
```

This checks a [source result](../contract/folds.hthr) for every pair
of lists at least `n` words long. The result equals the Heather loop
that processes several products together. The C graph uses lists of
words as inputs. A separate machine proof must still establish how
those words are read from byte addresses.

In one run the five [accumulator contracts](../contract/folds.hthr)
with their shared dependencies took 1,339 entries. Both kernels finished
at 40 million steps per entry with zero axioms. [The shared library
rule](../../../lib/std/data/lanes/word.hthr) takes 39,282 reference steps
and the two-array case takes another 85,109. [Negative tests](../calculation_checks.py)
try a missing local, a shift by the full width, the wrong operand or
index, a test where an assignment was expected and a sum in place of
the product.

### Recognize an equivalent calculation

To ask for a different expression, use `c_assign_as`. It first proves the
right-hand side with the same symbolic evaluator as `c_assign`. The last
argument proves equality with the expression you want. For example, in
the [score proof](../fold_proof.py), `combine` may say `32 * acc + (x + acc)`
even though the [C source](../syntax/score.c) says `value * 33 + bytes[j]`.

```heather
c_assign_as(Imported::score, (xs, n, ()), (Some(acc), Some(i), ()), 3,
    combine(acc, x), { rw(combine); by ring })
```

The proof uses the ring of 32-bit words after zero-extending the byte.
The proposed formula cannot supply a missing array read or justify an
out-of-range shift. The [command-line example](../README.md#prove-a-fold-over-an-array)
checks the rest of the loop too.

## When the small kernel spends its budget on a size

Splitting a 128-bit vector into two pointers made a useful test case.
The interpreter needs `128 / 128 = 1` for the vector block and
`128 / 64 = 2` for its lanes. The reference kernel exhausted 200
million steps on **each** when checking them directly by reduction.
To check the second claim, [c_quotient](quotient.hthr) proves that
`2 * 64 + 0 = 128` and `0 < 64`. Quotient uniqueness supplies the
answer. The same trick works with a nonzero remainder.

With the [width kept general](../detach/packed.hthr) during the
vector argument and these two size proofs, the reference kernel
replayed all 738 selected entries in 224 ms. The arena took 35 ms.
The selection includes `Input::packed` and `Input::full`. These
numbers exclude loading and executing the actual programs. The
comparison isolates a checking cost, with no change in the machine
instruction or the C representation.

## Prove the return of a conditional move

[The examples](pick_tests.hthr) apply the same rule to two very different
instruction lists. The System V one reads the low 32 bits of RDI and
RSI. The Windows one reads all 64 bits of RCX and RDX.

```heather
theorem linux: Executes(Object::Target::sysv, Size32Up::b32, Order::minimum, Decode::Choice::least) {
    by c_pick
}
```

[The tactic](pick.hthr) recognizes CMP and MOV in either order, followed
by a register CMOV and RET. The CMOV source identifies the candidate.
The other argument must be the fallback copied into RAX. The comparison,
move, condition, registers and widths must all agree. The [flag
proof](../select/flags.hthr) handles both tie policies using the unsigned
borrow and zero flags. A tie can select a different operand with exactly
the same value.

[Executes](../select/effect.hthr) quantifies over all inputs, permitted
calls and choices of undefined values. Its [machine calculation](../select/run.hthr)
reads the return address once, performs no other data access and returns
the extremum in RAX. Writing EAX clears the high half. All other general
registers except RSP, all vector registers and all memory are unchanged.
The byte strings remain parameters of this rule. Use
[`c_decode_block`](../decode/README.md#decode-conditional-moves) for
the separate decode proof, including the processor's CMOV feature.

The two examples replayed 3,719 entries in both kernels at 40 million
steps per declaration. [Eleven negative tests](../pick_checks.py)
include reversed comparison operands, a signed comparison, a copy to
the wrong register, entry under the other ABI and a missing RET.

## Take a branch without an array read

The [search loop](../loaded.hthr) tests `i < n && xs[i] != c`.
Given a proof that the bound test is false, prove the exit step
without supplying an element at index `i`. This works for arbitrary
arrays, including an empty array at index zero.

```hthr
theorem stop(xs: List<u8>, n: u64, c: u8, i: u64,
    inst high: Calculation::Fixed(i.unsigned_lt_bit(n), false),
): Imported::find_byte.Step(args(xs, n, c), pc(1, i), pc(3, i)) {
    by c_branch(Imported::find_byte, args(xs, n, c), locals(i), 1, bit := false)
}
```

[The instruction rule](condition.hthr) looks up the branch and both
destinations in the function. The `bit` argument specifies the path to
prove. Omit it to get a symbolic destination. The [expression rule](fetch.hthr)
requires evidence for each read that actually occurs. It also proves that
comparing two bytes after widening them to 32 bits gives the same answer
as comparing the bytes directly. This requires the width inequality.

See [the whole search proof](../search.hthr) and [both sides of a
short circuit](condition_tests.hthr). The latter proves that an expression
which faults alone is harmless when skipped by `||`. Putting the fault
first, or making the left operand false, requires the read again.
[Negative tests](../calculation_checks.py) also try a nonempty bound
on an empty array and a return from an uninitialized slot.
