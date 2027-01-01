# What Heather can check about real C

**The useful unit today is a function in a particular build, with a caller contract.**
You can keep the original source and objects, import one definition,
prove a property of its execution and ask whether a different implementation
can replace it. The branch includes both reusable machinery and specialized
proofs about particular programs. An arbitrary C project will still have many
functions with no verdict.

[Run a first proof](../../examples/c/README.md) · [Choose a profile](c-source-survey.md#which-c-to-target) · [Full investigation](c-source-survey.md) · [Implementation wishlist](#what-to-build-next)

| Question | First place to look |
| --- | --- |
| What can I feed it? | [Inputs and parsing](#inputs-and-parsing) |
| What does it mean? | [Integers and expressions](#integers-and-expressions) · [Statements and execution](#statements-and-execution) · [Objects and memory](#objects-and-memory) |
| How can I replace one piece? | [Calls and replacement](#calls-and-replacement) |
| How far can I follow one real call? | [Submission through return](../../examples/c/post/README.md#what-a-caller-can-rely-on) · [completion loop](c-libuv-return.md) · [application contract](../../examples/c/notify/README.md) |
| Can it check what GCC and Clang actually emitted? | [Binaries and calling conventions](#binaries-and-calling-conventions) · [Checks on real programs](#checks-on-real-programs) |
| How much works automatically? | [Coverage](#coverage) · [Tools and trust](#tools-and-trust) |
| How do I prove recurring obligations quickly? | [Tactic guide](../../examples/c/tactic/README.md) · [shared imports](../../examples/c/tactic/README.md#edit-a-proof) · [measurements](../../examples/c/tactic/README.md#measure-the-same-statement-two-ways) |
| What can I reuse from other projects? | [External semantics](#external-semantics) |

## Reading the tables

- **Reader** means a path from bytes to data. For selected inputs K1
  checks that Heather's independent reader produces the claimed data.
  A grammar accepting a spelling is only the first step.
- **Model** means executable definitions in Heather, including their
  failure cases. **Proof** means a theorem checked in K1 for the stated
  fragment and hypotheses. A proof about a specific function can cover
  every permitted input without supporting arbitrary functions of its type.
- **Driver** means external code for finding inputs, proposing certificates,
  compiling or running experiments. **Test** means finite observations.
  **Open** means the general rule, proof or integration remains to be done.

See [the trusted inputs](c-source-survey.md#what-was-checked-and-what-is-still-trusted).
All CPU examples here are x86-64. Linux means System V. The hosted Windows
runs use MinGW-w64 GCC and Clang's GNU Windows target under Wine. The
separate `clang-cl` cases use an MSVC target and LLD. We have no run with
Microsoft's `cl.exe` and full SDK.

## Coverage

Each row counts its own population. A body proof checks the specified
behavior. A frame proof checks return, preserved state and permitted
data accesses, leaving the return value open. A decode establishes a
program at a stated address if those bytes are loaded. **Never add the rows.**

| Population | Observed result | What that buys |
| --- | ---: | --- |
| [Benchmark entry points](c-source-survey.md#a-native-heather-experiment) | 11 / 42 read-only, 12 / 42 including copy | Eight distinct bodies after renaming, with proofs. Also a separate copy-and-search caller. |
| [zlib 1.3.2, one Linux source build](c-source-survey.md#a-native-heather-experiment) | 3 / 159 general read-only, 7 with specialized readers | Two size calculations, an integer limit, three record functions and a version string. |
| [zlib, twelve builds](c-zlib-functions.md) | 84 / 1,910 | 80 body checks and four resolved jumps. The remaining 1,826 have no verdict in this run. |
| [libuv 1.52.1, four builds](c-libuv-coverage.csv) | 144 / 2,794 body proofs | 44 more have only a frame proof. 2,606 have no verdict in this inventory. Later case studies are separate. |
| [Automatic frame checks, six builds](c-frames.md) | 182 / 2,120 global text definitions | 64 need just the return word, 98 also read data and 20 write. [Every outcome](c-frames.csv). |
| [Initial unrelocated object reader, twelve common libuv files](c-libuv-decoded.md) | 204 / 571 | 94 had no earlier frame or result proof. [Per-symbol details](c-libuv-decoded.csv). The linked reader handles additional relocations. |
| [Linked libuv, all 144 objects](c-libuv-linked.md) | 2,323 / 2,323 selected ranges | 145,306 instructions. [1,071 C definitions](c-libuv-linked.csv) have matching ranges from both compilers. All 571 earlier names now decode. The behavior verdict is separate. |
| [Search path generator](c-source-survey.md#can-the-checker-handle-other-compiler-versions) | 112 / 112 function builds | Two correct searches under varied optimization, compiler and target settings. This is a deliberately narrow family. |
| [Preserving a pointer byte](c-pointer-bytes.md) | 480 optimized builds from 720 | 48 source definitions and two ABIs. All optimized paths return the original integer. The source result depends on the representation policy. |
| [Calls and error checks](../../examples/c/README.md#prove-the-wrapper-called-by-the-callback) | 28 / 28 selected wrapper builds | Twenty guarded Linux bodies, six Windows tail calls and two edited Linux tails. Includes an exact source replacement test. |
| [Queue helpers](c-libuv-queue.md) | 10 inline functions and three callers | Independent reader on shared expanded bytes. [All 120 orders](c-queue-edits.csv) of a replacement classified with positive or negative proofs. |
| [Work loop through return](c-libuv-return.md) | 8 pairs, 16 linked paths | Both versions through the epilogue, including both metric branches. A conditional proof for a registered callback with returning services. |

## Inputs and parsing

| Feature | Implemented path | Strongest check | Boundary |
| --- | --- | --- | --- |
| Language version | [Profile driver](../../examples/c/profiles.py) | Test C17, GNU11, GNU23 and Windows choices on 42 benchmarks and 15 zlib units. | Acceptance varies with headers and defaults. No whole-edition conformance claim. |
| Build selection | [Compilation database](../../examples/c/README.md#load-a-function) | Driver selects a command and records expansion, target, input and replay evidence. | Use trusted projects. Build commands can execute code. |
| Macros, includes, conditionals | [Preprocess and save](../../examples/c/read.py) | Keep the actual expanded bytes, including platform-specific definitions. | Compiler supplies translation phases through preprocessing. |
| Typed extraction | [Clang reader](../../examples/c/read.py) | Follow declarations, implicit casts, access positions and evaluation guards. Refuse unsupported AST nodes with locations. | Clang is a proposal source. Independent text checks cover named subsets. |
| GCC-only source path | [GCC input](../../examples/c/README.md#load-with-gcc-alone) | Selected paths can use GCC information and the original expansion even when Clang rejects an unrelated header. | No general GCC front end in Heather. |
| Tokenization | [Heather reader](../../examples/c/source/token.hthr) | ASCII names, integer spellings, two-byte operators, whitespace and restricted line markers. Require complete consumption. | Preprocessed fragments. No full source encoding or directive semantics. |
| Constants | [Expressions](../../examples/c/source/expressions.hthr) · [byte tokens](../../examples/c/source/byte_tokens.hthr) | Decimal and hexadecimal, selected cast idioms, NUL character and decrement. | Suffixes and literal classes vary between grammars. |
| Names, parameters, locals | [Bindings](../../examples/c/source/bindings.hthr) · [typed positions](../../lib/std/data/list/hlist.hthr) | Check identity and slot position even among repeated types. | Independent core reader declines shadowing. Clang knows more scopes. |
| Typedefs | [Resolver](../../examples/c/source/typedef.hthr) · [tests](../../examples/c/source/typedef_tests.hthr) | Resolve selected aliases against explicit integer data models and declarations. | Some imports still take a type environment as input. |
| Prototypes | [Reader](../../examples/c/source/prototype.hthr) · [relink](../../examples/c/source/relink.hthr) | Check call name, argument and result correspondence for supported declarations. | Equal storage widths alone cannot establish C compatibility. |
| Self-referential records | [Reader](../../examples/c/links/parser.hthr) · [queue API](../../examples/c/queue/interface.hthr) | Resolve pointer fields, qualifiers, parameter slots and calls to earlier definitions directly from C. | Homogeneous pointer members. External extraction and layout. |
| Attributes | [Visibility grammar](../../examples/c/source/grammar.hthr) · [getter experiment](c-libuv-errno.md) | Keep the selected visibility and test how a declaration changes generated calls. | No blanket erasure of annotations and no general optimizer model. |
| Function and field selection | [Records](../../examples/c/record/declaration.hthr) · [callback selectors](../../examples/c/owner_inputs.py) | Check selected declarations and statements, field probes and saved offsets. | Choosing a range and establishing its wider context remain external. |
| Preprocessor idioms | [Expanded macros](../../examples/c/source/macros.hthr) · [metric plans](../../examples/c/metrics/read.hthr) | Check the entire selected expansion, including a constant-false loop, a null test, casts and `__builtin_offsetof`. | External preprocessing. The reader only accepts the modeled forms. |
| Anonymous union and nested members | [Request header](../../examples/c/notify/layout.hthr) · [measurement](../../examples/c/notify_inputs.py) | Identify the active-count member, the embedded job and Windows-specific fields. Cross-check sizes, alignment and offsets. | Active member and compatible callback type are assumptions of the client. |
| Import consistency | [Negative examples](../../examples/c/source/rejections.hthr) · [driver](../../examples/c/check.py) | Reject mismatches between the proposed graph, selected spelling and supported types. | A failed or unsupported import supplies no theorem. |

## Integers and expressions

| Feature | Implemented path | Strongest check | Boundary |
| --- | --- | --- | --- |
| LP64 versus LLP64 | [Data model](../../examples/c/source/model.hthr) · [zlib](../../examples/c/zlib_llp64.hthr) | Vary `long` from 64 to 32 bits while pointer width stays 64. Check the wrapper's conversion. | These are named x86-64 profiles. |
| Unsigned words | [Machine](../../examples/c/machine.hthr) | Width-indexed addition, subtraction, multiplication, division and bit operations. Explicit division-by-zero fault. | No general signed division and remainder semantics. |
| Integer promotion | [Byte search](../../examples/c/search.hthr) · [dot product](../../examples/c/dot.hthr) | Byte equality survives promotion. Widen before multiplying words. | Reachable cases of the usual arithmetic conversions. |
| Signed and unsigned 32-bit operands | [Scalar model](../../examples/c/scalar/word.hthr) | Choose the common type, compare in the right order and preserve definedness. | `int` rank, target-specific bit-preserving conversion back to signed. |
| Unary operators | [Scalar reader](../../examples/c/scalar/read.hthr) | Unary plus, negation, complement and logical negation, including the signed minimum. | Pure scalar expressions. |
| Signed overflow | [Two policies](c-identical-objects.md) · [signed addition](../../examples/c/position/arithmetic.hthr) | Strict versus wrapping operations, including an edit that loses exactly `INT_MIN`. | The policy covers the modeled operators. It cannot legalize bad memory accesses. |
| Shift operators | [Shift proofs](../../examples/c/shift.hthr) | Check count bounds, signed left-shift representability and unsigned modular behavior. | Negative signed right shift needs an implementation choice. |
| Boolean conditions | [Tests](../../examples/c/machine.hthr) · [domain](../../examples/c/first/domain.hthr) | Short-circuit logical AND and OR can suppress a fault. A search need only read up to the first hit. | No arbitrary effects in operands. |
| Conditional expressions | [Selected arm](../../examples/c/scalar/word.hthr) · [real example](c-scalar.md) | Only the selected C operand needs to be defined. Compare it with a branchless machine result. | The supported expression grammar determines the result type. |
| Compound assignment through a pointer | [Unsigned update](../../examples/c/pointer/compound.hthr) · [counter cases](../../examples/c/metrics/eval.hthr) | Follow the pointer, evaluate the destination once, read initialized bytes and wrap at destination width. | Unsigned operation at a specified width. No general treatment of arithmetic conversions. |
| Bit masks and flag tests | [libuv flags](c-libuv-flags.md) | Five queries, four builds, universal word-level results within each profile. | Reachability of a particular flag word is a separate question. |
| Signed, unsigned and enum results | [Conversions](../../examples/c/convert/source.hthr) · [enum clients](c-enum-clients.csv) | Check result conversions, promotions and changed caller behavior under different Windows enum choices. | Must record the compiler's choice of compatible type. |
| Builtins | [Population count](../../examples/c/count/source.hthr) | Check `__builtin_popcountll`, its `int` result range and widening, plus four `POPCNT` objects. | One specified builtin. Other intrinsics require semantics. |
| Constant expressions | [Version macros](c-source-survey.md#a-calculation-behind-a-version-macro) | Connect a selected expanded version calculation to its constant return. | No general constant evaluator or preprocessor proof. |
| Neutral arithmetic after promotion | [Word identities](../../examples/c/tactic/normalize.hthr) · [bit-level fallback](../../examples/c/tactic/byte.hthr) | Prove definedness and the value of a promoted byte or just its narrowed result. | A wrapping instruction cannot by itself justify signed overflow in C. |
| Floating point and vectors | [Open profile questions](c-source-survey.md#where-heather-needs-work) | Some instruction streams containing vector operations decode. | No corresponding general C semantics for rounding, excess precision, fusion, exceptions or fast math. |

## Statements and execution

| Feature | Implemented path | Strongest check | Boundary |
| --- | --- | --- | --- |
| Blocks with open calls | [Interaction trees](../../examples/c/control/README.md) · [trace tactic](../../examples/c/tactic/interact.hthr) | Nested `if`, `else` and early return with calls that can change state in a condition. Check the exact argument to the next call or the final result. | Supply the expression grammar and semantics. A trace alone cannot justify the replies. |
| Deep embedding | [Imported data](../../examples/c/loaded.hthr) · [machine](../../examples/c/machine.hthr) | Expressions carry widths and variable positions in a signature. A definition can be evaluated and reasoned about as data. | Separate languages cover effects and specialized fragments. |
| Scope and updates | [Grammar](../../examples/c/source/grammar.hthr) · [bindings](../../examples/c/source/bindings.hthr) | Blocks, initialized declarations, sequential assignments, selected postfix increments and `+=`. | No general expression-level side effects. |
| Mixed field assignments and postfix updates | [From source text](../../examples/c/writes/README.md) · [execution](../../examples/c/writes/actions.hthr) | Read a complete block of `p->a.b` assignments and unsigned increments or decrements. Check every read in its current heap. | Caller supplies the typed interface. No signed updates, intervening calls or implicit casts. |
| Branches and returns | [Statements](../../examples/c/statements.hthr) | Compile conditionals and early exits. Every closed statement tree produces nonempty code with in-range targets. | No general `goto`, `break` or `continue` in this reader. |
| `for` and `while` | [Structured control](../../examples/c/source/structured.hthr) | Lower supported loops and prove results by induction on reachable states. | Restricted initialization and update shapes. Invariants still require guidance. |
| Nested `for`, `while`, `do`, `break` and `continue` | [Reader and execution](../../examples/c/control/README.md#check-a-loop) · [`c_iterate`](../../examples/c/tactic/iterate.hthr) | Effectful guards, optional header expressions, nearest loop, nested early return and failure. [Induction](../../examples/c/control/forever.hthr) covers any number of replies and proves a silent loop cannot return. | Supply action and test semantics. No declarations in `for` headers or `switch` in this reader. A path proof alone says nothing about scheduling. |
| `switch` | [Error codes](c-libuv-dispatch.md) · [error strings](c-libuv-errname.md) | Compare explicit C cases and defaults with branches, bit tests and jump tables. | Dedicated readers for these switch families. |
| Termination and faults | [Steps](../../examples/c/execution.hthr) · [outcomes](../../examples/c/machine.hthr) | Separate a running prefix, an explicit fault and a finite return. A final result from entry is unique. | A limited run ending mid-loop does not establish divergence. |
| Exact input domain | [First match](../../examples/c/first/domain.hthr) | A readable prefix covering the bound or containing an earlier match suffices. Outside it the model identifies the failed access. | This domain belongs to these loops and their specified memory view. |
| Loop substitution | [Search](../../examples/c/search.hthr) · [replacement](../../examples/c/replacement.hthr) | First-match property and agreement with a 64-byte search implementation. | A value proof leaves the machine's reads and stack budget to check. |
| Joining and replacing blocks with loops | [`c_then`](../../examples/c/control/README.md#join-two-proofs) · [refinement](../../examples/c/control/sequence.hthr) | Prove two arbitrary wait histories compose. A replacement for the suffix only needs to cover states reached by normal fallthrough. | Trace inclusion leaves the validity of environmental replies to the service contracts. |
| Loop invariants and contracts | [`c_safe`](../../examples/c/control/README.md#prove-a-property-for-every-allowed-reply) · [examples](../../examples/c/control/universal.hthr) | Generate obligations on the syntax. Check every call, exclude faults and prove exit properties for all valid reply histories. Replace an unreachable suffix after any number of iterations. | The caller provides invariants and service contracts. No termination or fairness guarantee. |
| Lock order and nested loops | [Worker](../../examples/c/threadpool/README.md) · [`c_protocol`](../../examples/c/tactic/protocol.hthr) · [`c_prepend`](../../examples/c/tactic/prepend.hthr) | Prove a finite protocol for every valid reply history. Induct over repeated jobs. Show three concrete violations by tracing edited bodies up to a pending call. | Per-worker monitor. Each primitive has its own contract. The wakeup policy, heap and global progress need other proofs. |
| Reductions | [Fold rule](../../examples/c/reductions.hthr) | Prove a wrapping checksum, a widening sum and a sequential byte mixer. | Reordering requires an appropriate algebraic law. |
| Two input arrays | [Dot product](../../examples/c/dot.hthr) | Widen before the product. Agreement with an eight-lane implementation includes a shared input. | Read-only views. |
| Binary search | [Lower bound](../../examples/c/binary.hthr) | Agreement on valid prefixes and an exact partition at the returned index on sorted input. | Sortedness is needed for the partition claim. |
| Unspecified order | [Csyntax and Clight](c-source-survey.md#a-proof-about-todays-file-in-an-existing-semantics) | Distinguish a chosen strategy from all legal source evaluations. | Open for general unsequenced accesses and arbitrary effectful operands. |

## Objects and memory

| Feature | Implemented path | Strongest check | Boundary |
| --- | --- | --- | --- |
| Storage, identity and permissions | [Block model](../../examples/c/store/space.hthr) | Separate allocation identity, offset, live size, writability, bytes and null. A write updates cells. | Ordinary calls keep the live block map fixed. Lifetime change has separate rules. |
| Uninitialized and expired inputs | [Faults](../../examples/c/machine.hthr) · [controls](../../examples/c/store/controls.hthr) | Missing bytes, empty local slots, dead storage and read-only writes can fail separately. | No universal account of indeterminate values or trap representations. |
| Byte arrays and subranges | [Copy](../../examples/c/store/copy.hthr) · [neighbors](../../examples/c/store/neighbors.hthr) | Exact copied bytes and preservation of neighbors, including disjoint slices of the same allocation. | The copy rule needs its separation premise. |
| Read and write bounds | [Views](../../examples/c/store/view.hthr) · [frame](../../examples/c/store/frame.hthr) | Relate local views to the shared store. State what a call may change. | Access obligations depend on the individual procedure. |
| Overlap | [Bulk operations](../../examples/c/store/memmove.hthr) · [IPv6 proof](c-libuv-shift.md) | Compare snapshot copying with backward iteration and clearing, including the zero-count path. | Does not justify overlapping `memcpy`. |
| NUL-terminated strings | [Copy and scanning](c-libuv-strscpy.md) | Exact conditions for replacing an interleaved copy by a scan and `memmove`. Includes truncation, return use and byte equality. | Source and destination may share a block. Forward overlap can overwrite an unread terminator. |
| Byte order and word stores | [Four bytes](../../examples/c/store/put32.hthr) · [SQLite](c-sqlite-frames.md) | Relate big-endian output to a swap and host store. Two writes compose for every pair of words. | Selected frame prefix only. |
| Struct declarations | [Record reader](../../examples/c/record/declaration.hthr) · [layout](../../lib/native/c_abi/layout.hthr) | Check selected member names, sizes, offsets, alignment and consistent widths. | Full production layouts still rely on probes, headers and selected declarations. |
| Nested fields | [Position](../../examples/c/position/source.hthr) · [timer](c-libuv-due.md) | Check conditional member accesses and a pointer followed into a different live object. | Reading only on a branch affects which bytes must exist. |
| Exact footprint of field stores | [Span](../../examples/c/tactic/span.hthr) · [multiple objects](../../examples/c/tactic/grants.hthr) | Derive the shortest writable prefix for one base. Check mixed pointer and scalar writes to several bases in order and [project all live bytes](../../examples/c/writes/traced.hthr). | Permissions allow aliases. Reordering needs a proof. |
| Values carried through calls | [Subranges](../../examples/c/tactic/carry.hthr) · [write footprint](../../examples/c/tactic/across.hthr) | Keep a typed pointer or scalar whose entire field survives according to a call contract or an actual sequence of writes. | Check new permissions before dereferencing. |
| Field updates | [zlib buffer](../../examples/c/buffer/heap.hthr) · [libuv timer](c-libuv-updates.md) | Prove the stored value and frame, then read it through a separately compiled getter. | Caller must grant the relevant write permission. |
| Struct return by value | [`uv_buf_init`](c-libuv-buffer.md) | One C constructor, two register results on Linux and a hidden result pointer on Windows. | Field order and widths differ. No universal aggregate classifier for arbitrary C types here. |
| Pointer-valued storage | [Heap](../../examples/c/pointer/heap.hthr) · [bytes](../../examples/c/pointer/bytes.hthr) | Preserve identity across eight byte fragments and prove readback under a representation relation. | Arbitrary pointer reconstruction, partial copies and fabrication remain open. |
| Partial pointer writes | [Heap updates](../../examples/c/pointer/update.hthr) · [policy test](c-pointer-bytes.md) | Preserve unrelated locations. Show why matching bytes alone can leave a pointer unusable. | A fragment rule and permission to recover from a complete representation are separate choices. |
| Loading a stored pointer | [Readback](../../examples/c/pointer/fetch.hthr) · [store overlap](../../examples/c/pointer/overlap.hthr) | Characterize successful loads, including stored null, and exactly when two pointer writes commute. | A reconstructed pointer can still be stale. |
| Pointer paths and possible aliases | [Simulation](../../examples/c/links/simulation.hthr) · [proof rules](../../examples/c/tactic/link_tests.hthr) | Compute reads, tests and writes under explicit facts. Distinct names may denote the same object. | Missing alias information can block symbolic execution. |
| Intrusive circular lists | [Move](../../examples/c/queue/movement.hthr) · [removal](../../examples/c/queue/take.hthr) | Transfer every element in order and preserve the rest of the heap. The fresh head may start uninitialized. | Live, disjoint records under exclusive access. |
| Append to a circular list | [Ordered insertion](../../examples/c/queue/README.md#append-to-an-arbitrary-ring) · [field preservation](../../examples/c/tactic/link_keep.hthr) | Prove the exact order `xs ++ [n]`, even if the old tail is the sentinel. Both links of the new node may start uninitialized. | The new record is live, writable and outside the old ring. |
| Pointer effects and reordered writes | [Store rule](../../examples/c/tactic/link_schedule.hthr) · [application](../../examples/c/detach/bridge.hthr) | Transport a final field assignment through an object layout. Prove two or six word stores realize the move and justify the load order. | Exclusive access. Separate check for the actual instructions. |
| Fields outside the links | [Field rule](../../examples/c/tactic/keep_field.hthr) · [work item](../../examples/c/queue/job.hthr) | Preserve the two callback pointers across every permitted link update. | Requires disjointness between protected bytes and the writable records. |
| Enclosing request and lifetime | [Recovery](../../examples/c/notify/eval.hthr) · [pending reads](../../examples/c/notify/rest.hthr) | Show why the embedded range alone is insufficient. Preserve pending links and job fields when the current allocation is released. | The source must permit stepping back to the enclosing record. |
| Automatic storage on return | [Retire](../../examples/c/transfer/retire.hthr) · [machine postcondition](../../examples/c/metrics/returning.hthr) | Revoke every offset of the sentinel while retaining the representation of live allocations. | Does not imply erasure of the underlying stack bytes. |
| Object representations | [Source theorem](../../examples/c/representation/eval.hthr) · [optimized code](../../examples/c/representation/code.hthr) | Relate the exact domain of a source dereference to an actual integer load, including when the compiler eliminates a local variable. | Eight-byte pointers and a distinct live four-byte target. No general exposure semantics. |
| Nested field permissions | [Regions](../../examples/c/tactic/objects.hthr) · [layout](../../examples/c/tactic/layout.hthr) | Derive bounds, disjointness, frame facts, and equivalence of separation before and after mapping to live addresses. | Unknown aliasing requires a premise. Machine address differences are modular. |
| Mixed writes and snapshot copies | [Cell rules](../../examples/c/tactic/cells.hthr) · [clients](../../examples/c/tactic/objects.hthr) | Trace a field through a copy and later overwrites of the old slot. | This proves the heap effect once the copy is licensed. |
| Pointer lifetime | [Reuse](../../examples/c/pointer/layout.hthr) | Reusing a numeric address for a new allocation does not validate an old stored pointer. | The lifetime and allocation identity history must be supplied. |
| Subobject arithmetic | [Character range](../../examples/c/pointer/subobject.hthr) | A precise range condition determines whether subtraction reaches the owner. Starting at the member excludes every positive backward offset. | Whether an implementation grants that range is a policy input. |
| Stored owner versus `container_of` | [Owner rule](../../examples/c/pointer/owner.hthr) · [two executions](../../examples/c/owner/versions.hthr) | On defined calls in one data layout, equal mutex arguments exactly require the pointer to the same owner. | Liveness, permitted common-handle access and field preservation are explicit. |
| Dynamic allocation | [Two-bank allocator](c-libuv-pool.md) | Check an actual installed callback with a storage invariant and a real null failure. | Single thread, two 256-byte backing blocks, at most one live allocation. |
| Resize and release | [Resize rules](c-libuv-resize.md) · [copy through a callback](c-libuv-pool.md) | Distinguish failure with the old bytes still live from failure that releases them. Follow a successful change of ownership. | Specific wrappers and allocator contracts. |
| Aliasing and type rules | [Registration](../../examples/c/owner/install.hthr) · [provenance discussion](c-source-survey.md#an-address-a-pointer-and-a-number) | State which typed views and disjointness facts a proof requires. | Effective type, union punning, `restrict`, bit-fields, padding and arbitrary character access need general rules. |

## Calls and replacement

| Feature | Implemented path | Strongest check | Boundary |
| --- | --- | --- | --- |
| Direct calls | [Call semantics](../../examples/c/calls.hthr) · [source calls](../../examples/c/source/invoke.hthr) | Resolve typed callee slots, determine results and preserve a caller under relinking. | The caller and callee must meet the stated agreement. |
| Procedures with effects | [Copy and search](../../examples/c/copy_find.c) · [proof](../../examples/c/caller/compare.hthr) | Same caller result and live memory after changing a callee. | Requires the provided footprint and lifetime conditions. |
| Directional refinement | [Inclusion](../../examples/c/scalar/inclusion.hthr) · [counterexamples](../../examples/c/scalar/counter.hthr) | Preserve every defined observation of the old program. A reverse substitution can fail on one input. | Reporting a common value alone misses lost definedness. |
| Caller preconditions | [`--when` and `--exact`](c-caller-range.md) | Read a third C definition, prove sufficiency or characterize the full agreement set, then check two linked callers. | Current automatic rules are for bounded scalar signatures. |
| Source edits with identical bytes | [Integer edit](c-identical-objects.md) | Refute an invalid C edit while reusing the same machine result theorem. | The C undefinedness policy remains relevant even if code generation is unchanged. |
| Observations weaker than full equality | [String copy](c-libuv-strscpy.md) · [public caller](c-libuv-errname.md) | Discarding a return value can enlarge the safe domain. Read-only error literals suffice at an actual caller. | The caller's observation must be specified. |
| Submitting work and recovering its completion | [Four definitions](../../examples/c/submit/README.md) · [arrival](../../examples/c/submit/arrival.hthr) | Derive the request and embedded job stores on both sides of initialization. Recover the job and its stored target from the node at a compiled removal. | Requires a returning initialization service, delivery and three surviving pointer slots. No scheduler or worker race proof. |
| Callback installation | [Mutable table](../../examples/c/install/finish.hthr) · [machine path](c-libuv-resize.md) | Check installed or unchanged slots and which code runs on the next request. | Imported services have explicit behavior assumptions. |
| Function pointer equality | [Windows DLLs](c-windows-identity.md) | Two correct functions can become one address. Check both direct and separately compiled comparisons. | Depends on the final link and escaping addresses. |
| `errno` and thread-local state | [Free wrapper](c-libuv-errno.md) | Follow one versus two getter calls, Linux PLT and glibc's TLS read. Check restoration around a callback. | Windows getter and handler behavior still need contracts. |
| Inlining | [SQLite WAL](c-sqlite-frames.md) | Check the enclosing code when the helper symbol disappears. Either of two writes can be replaced. | The surrounding database algorithm remains outside this theorem. |
| Register then invoke a callback | [Install](../../examples/c/owner/handoff.hthr) · [notification](../../examples/c/owner/notification.hthr) | Derive the stored callback and owner from the actual writes. Later use both slots under a precise preservation condition. | The caller supplies the lifetime argument, scheduler and other intervening code. |
| Initialization with external services | [Platform paths](../../examples/c/owner/platform.hthr) · [observers](../../examples/c/owner_watch.py) | Split the existing watcher path from first use, descriptor failure and I/O setup on Linux. Follow Windows initialization separately. | Service contracts and any code after the selected endpoints are obligations. |
| A provider returns to its caller | [Completion](../../examples/c/owner/complete.hthr) · [composition](../../examples/c/owner/finished.hthr) | Carry a concrete service reply through the actual saved continuation in each linked image. | A returning service contract is an explicit hypothesis. |
| Traversal with state-changing callbacks | [Loop](../../examples/c/queue/drain.hthr) · [theorem](../../examples/c/queue/order.hthr) | Visit each element once and in order. With returning callbacks, a run from count zero can finish exactly for lengths up to `INT_MAX`. | Callbacks must preserve the remaining list and client invariant. The [full return theorem](c-libuv-return.md) adds the counters and epilogue. |
| End of allocation lifetime | [Space](../../examples/c/store/lifetime.hthr) · [release](../../examples/c/queue/dispose.hthr) | Remove all permissions for the called jobs and preserve every other allocation. | One allocation per job in this instance. No allocator reuse. |
| Observable completion sequence | [Reader](../../examples/c/queue/callback.hthr) · [order and existence](../../examples/c/queue/result.hthr) | Recover the callee, argument and status of each indirect call. [Two live jobs](../../examples/c/queue/sample_test.hthr) exercise cancellation, a null worker and freeing the current job. | Explicit contract for lock, unlock and application behavior. |
| Optional application callback | [Read after write](../../examples/c/notify/eval.hthr) · [caller service](../../examples/c/notify/service.hthr) | Decrement the active count before testing the handler. The null path returns directly. The other path enters the application with the request and status. | Homogeneous `uv_queue_work` jobs. The application supplies a contract. |
| Caller-visible counters | [Observation](../../examples/c/metrics/observe.hthr) · [readback](../../examples/c/metrics/readback.hthr) | Predict updated words from the state left by all handlers. With both words initialized, predict the entire pair and timeout even for zero or one job. | Predicting an untouched word requires knowing its old bytes. |
| Replacement through synchronization | [Equivalence](../../examples/c/queue/replace.hthr) | The two ways of finding the owner admit exactly the same locked states, final states and event traces. | Registration, enclosing range and common service relations. |
| Wrappers forwarding a pointer | [Reader](../../examples/c/relay/read.hthr) · [transfer](../../examples/c/relay/forward.hthr) | Connect a complete C definition to an imported jump and propagate a returning service contract. | Selected one-argument wrappers. Resolving a loader slot to the right implementation is external. |
| Replacing a checked call by an unchecked call | [Service semantics](../../examples/c/relay/eval.hthr) · [exact test](../../examples/c/relay/equivalent.hthr) | For integer replies the outcome sets coincide exactly if every returned status is zero. Includes the service state and a possible handler call. | The service may have multiple outcomes or block. Its specification matters. |
| Native Heather caller | [zlib migration](c-zlib-migration.md) | Replace a wrapper, then its provider. Check both calls and returns through linked bytes. | A typed `extern C fn` declaration alone introduces an axiom. The independent proof covers the measured links. |
| Varargs and formatting | [Unknown error path](c-libuv-errname.md) | Follow the actual fallback to its formatting destination with the intended arguments. | Return requires a formatter contract. General varargs and runtime semantics remain open. |
| Concurrency | [Work-queue client](../../examples/c/owner/client.c) | Test actual queues and callbacks on two loops. Prove a local sequential call under a stable registration. | No scheduler proof, C11 atomics, data-race semantics, `volatile` model or Linux kernel memory model. |

## Binaries and calling conventions

| Feature | Implemented path | Strongest check | Boundary |
| --- | --- | --- | --- |
| Actual compiler output | [Object importer](../../examples/c/lift.py) · [checked program](../../examples/c/object/lift.hthr) | Find a named interval in the supplied file, recover instruction bytes and check the proposed decode. | Disassembler text helps propose the proof. A decode does not prove behavior. |
| ELF and COFF | [Sections](../../examples/c/object/section.hthr) · [COFF index](../../examples/c/object/coff_index.hthr) | Check selected section and symbol table records, including auxiliary entries. | COFF bounds can use the next symbol and include padding. |
| Relative relocations | [Reconstruction](../../examples/c/object/relocated.hthr) · [matching](../../examples/c/object/placed.hthr) | Verify relocation fields, rewritten bytes and unchanged regions against the proposed placement. | Section addresses and symbol resolution still enter as data. |
| Large bodies | [Joined decoder](../../examples/c/object/joined.hthr) · [generator](../../examples/c/lift_parts.py) | Split long code into consecutive checked pieces. Combine instruction and relative target information. | Indirect branches need more reasoning. |
| Call identity | [Reference](../../examples/c/object/reference.hthr) · [destination](../../examples/c/object/route.hthr) | Match an undefined symbol, index, relocation, direct call and displacement at an instruction boundary, under an arbitrary bias. | The named provider at the resolved address needs a separate check. |
| Binding through a relink | [Continuation](../../examples/c/object/continuation.hthr) · [lock provider](../../examples/c/owner/provider.hthr) | Check that the selected callee is at the call's destination and a return site exists. Continue through its prologue or tail jump. | The provider need not return. The helper checks a site within the installed symbol, without executing that continuation. |
| Guarded calls and cold code | [Guard](../../examples/c/tactic/guard.hthr) · [return or abort](../../examples/c/relay/status.hthr) | Follow a real EAX test through the right branch, including a second symbol for the failure code and a return that overwrites RAX. | Needs a service return and preservation of the outer return word. The handler proof reaches its entry. |
| Condition flags and write chains | [Flags](../../examples/c/tactic/test.hthr) · [effects](../../examples/c/tactic/batches.hthr) | Recover sign or zero from a self-test, preserve ranges across machine writes and recover the last value. | Applies to the tested width. Unknown writes need explicit separation. |
| Linker relaxation | [libuv GOT load](c-libuv-relaxation.md) | Check all five changed bytes and exactly when a load and a direct address produce the same state. | The loader must initialize the retained slot correctly. |
| Position-independent code | [zlib client](c-zlib-migration.md) · [TLS](c-libuv-errno.md) | Follow selected linked calls, jumps and resolution through a PLT slot. | Dynamic loader and interposition are separate obligations. |
| Switch dispatch | [Windows objects](c-libuv-dispatch.md) | Check all 828 relocated jump-table entries, branch guards, destinations and returns across two compilers. | Specialized dispatcher and target tables. |
| PE exports and folding | [DLL exports](../../examples/c/identity/exports.hthr) · [experiment](c-windows-identity.md) | Connect two names to their actual comparison paths under three linker options. | Restricted PE32+ images, no general Windows loader or unwinding. |
| Register conventions | [ABI results](c-libuv-buffer.md) · [frame contracts](../../examples/c/frame/contract.hthr) | Relate arguments, meaningful result bits, saved registers, returns and permitted writes under System V and Windows x64. | No complete calling convention for every aggregate or vararg signature. |
| Saved registers across nested calls | [Stack](../../examples/c/tactic/stack.hthr) · [restore](../../examples/c/tactic/restore.hthr) · [ABI](../../examples/c/tactic/abi.hthr) | Track the actual push sequence. Check pops, the caller’s return slot, nonvolatile registers and direction flag. | Services must preserve the protected words and obey the selected ABI. |
| Local symbols after linking | [Section identity](../../examples/c/object/same_section.hthr) · [binding](../../examples/c/notify/binding.hthr) | Match object bytes, ABI, section index and placement. Derive the handler entry from its symbol offset. | A shared-section argument needs both symbols in that same section. |
| Tail transfer to an indirect target | [Path](../../examples/c/notify/route.hthr) · [response](../../examples/c/notify/reply.hthr) | Derive the callee, arguments and back address from the register state. Carry the callee’s return directly to the caller. | Callable target and a proof of application behavior are required. |
| Stack slots and budgets | [Spills](../../examples/c/spill/area.hthr) · [admissibility](../../examples/c/validation/allowance.hthr) | Account for the red zone, home space and return address separately. Prove a replacement fits a promised budget or reject it. | More bytes above the return word cannot cover extra space below it. |
| Alignment | [Nested calls](c-zlib-migration.md#what-if-the-callee-needs-stack-alignment) · [callback](../../examples/c/owner/alignment.hthr) | Check a real local address, repair caller padding and prove alignment preservation through the callback's spills and call. | Numeric answers alone cannot detect this regression. |
| Per-function contracts | [Automatic checks](c-frames.md) · [body proof](../../examples/c/validation/certificate.hthr) | Distinguish a return and access proof from a functional theorem over an actual source definition and object. | Unsupported code gets no verdict. |
| Composed instructions | [Timer chain](c-libuv-updates.md) · [callbacks](../../examples/c/owner/linked.hthr) | Follow wrappers, stores, field arguments, transfers and exact saved memory. | Every theorem specifies its own endpoint. [A further step](../../examples/c/README.md#continue-from-registration-to-the-lock-provider) reaches the lock provider. |

## Checks on real programs

These are examples of what the machinery distinguishes. Runtime counts are
tests. The proof column describes the separate universal or conditional claim.

| Case | What the theorem or checker distinguishes | Test or measurement |
| --- | --- | --- |
| [A mistaken early return](c-source-survey.md#did-the-compiler-preserve-the-edit) | Each object implements its own source. An edit breaks the original requirement exactly on inputs with a match. | 24 function builds, eight violate the old requirement. |
| [zlib wrapper migration](c-zlib-migration.md) | Correct values can conceal a call to the wrong provider. Check both calls and both returns. | 16 executables, 556,480 pairs. Four controls bypassed the replacement. |
| [Nested C call](c-zlib-migration.md#what-if-the-callee-needs-stack-alignment) | Check a stack address passed to another function as well as the numeric result. | 139,120 misaligned out of 834,720 before the repair, zero out of 834,720 after. |
| [Same executable, different C](c-identical-objects.md) | The edited expression can negate `INT_MIN` in strict C. The original avoids it. GCC and Clang still emit the same eight bytes in the measured Linux builds. | Four pairs of byte-identical linked executables. Cerberus exposes the invalid intermediate. |
| [Shorter range test](c-caller-range.md) | Removing `index >= 0` is safe for every signed index when the unsigned length is at most 2³¹. | At 2³¹ + 1, `INT32_MIN` changes the answer. Two actual forwarders checked. |
| [Error translation](c-libuv-dispatch.md) | Linux and Windows agree for nonpositive inputs and exactly one positive input, 4094. | 36 paired call sites. Windows has 100 explicit positive cases. |
| [Overlapping IPv6 move](c-libuv-shift.md) | Clearing the moved byte count can erase newly moved data. For example `::1:2:3:4:5:6:7` becomes `::7`. | 32 links, 2,744,064 calls. The wrong edit changed 138,816 outputs despite successful returns. |
| [Bounded string copy](c-libuv-strscpy.md) | Writing one byte ahead can erase a future terminator. The safe domain depends on whether the caller keeps the result. | 602,288 pairs, 24,048 differences, 2,462 still visible if the return is discarded. |
| [Public error names](c-libuv-errname.md) | The caller's 85 literal cases make the copy substitution safe. Check the default separately. | 344 calls to the copy in eight original images. 2,171,216 runtime calls across both versions, 70 altered claims rejected. |
| [Timer updates](c-libuv-updates.md) | A writer and a reader built by different compilers agree on the live field. Check the rest of memory too. | 16 linked executables varying caller, setter and getter. |
| [Time remaining](c-libuv-due.md) | Different comparisons compute the same remaining time while the clock lives at offset 544 or 64. | Eight original or edited objects and 16 linked clients. |
| [Record loads](c-source-survey.md#when-the-machine-reads-half-the-member) | Reading eight versus four bytes can yield the same signed return under the right memory contract. | A real compiler pair. A four-byte allowance alone would be insufficient for the wider load. |
| [Flags](c-libuv-flags.md) | The same flag word can lead to a different platform result. | Eight linked clients exercise a public sequence producing a difference for `uv_udp_using_recvmmsg`. |
| [Enums](c-source-survey.md#can-a-correct-getter-give-a-different-answer) | A changed Windows target changes the comparison for every negative limit even with the same getter object. | The caller's instruction differs by a byte. |
| [Function identity](c-windows-identity.md) | With folding, the direct comparison gives false, the separately compiled comparison true. | Held source, objects and compiler flags fixed. Compared `/opt:icf`, `/opt:noicf` and `/opt:safeicf`. |
| [SQLite log frames](c-sqlite-frames.md) | Recover the helper's effect in its callers and independently substitute the two writes. | No standalone helper in eight builds. The inspected prefixes range from 5 to 31 instructions. |
| [Allocator and error state](c-libuv-resize.md) | Equal return and `errno` can still leave different ownership. | [Changing a header](c-libuv-errno.md) changes the getter count without changing the expanded free body. |
| [Work-queue callback](../../examples/c/README.md#replace-the-enclosing-loop-calculation-in-a-callback) | From entry through the named lock, both methods reach the same field under registration. The two methods disagree when a live handle points to the other loop. | 16 ordinary links, 8,192 completions. Separate wrapped controls choose `0011` versus `0101`. 192 altered machine claims, 64 registration changes and 18 source or layout changes rejected. |
| [Pointer byte round trip](c-pointer-bytes.md) | All numeric bytes and pointer values agree. The source domain can still depend on how the input byte reached the store. | 240 Cerberus C runs and 48 inspected traces. The default lost identity in 18 traces. All four other settings returned 11 in every case. |
| [Creating a watcher](../../examples/c/README.md#start-at-the-call-that-registers-the-callback) | The first registration can need services the next skips. A failure can divert before the callback is installed. | Eight Linux links exercised both successful reuse and a forced descriptor-limit failure. |
| [Removing a lock check](../../examples/c/README.md#prove-the-wrapper-called-by-the-callback) | Losing an error check can be invisible in ordinary locking and change the outcome for an error-checking mutex. | Real Linux relock reported `EDEADLK`. The original aborted, the edited wrapper returned. 28 altered proof claims rejected. |
| [Calling the right wrapper](../../examples/c/README.md#continue-from-registration-to-the-lock-provider) | A valid proof of another link's identically named wrapper can miss the actual destination. | The callback edit moved the wrapper in three of four Windows pairs, by 64, 16 and 16 bytes. |
| [Moving the work queue](c-libuv-queue.md) | The proposed edit preserves all bytes on every ring. A different emptiness test works exactly when the length differs from one. | 28 disagreements on 54,800 inputs, exactly the singleton choices. |
| [Enqueuing from a callback](c-libuv-queue.md#work-arriving-during-a-callback) | The traversal contract protects the remaining detached list. The application can free the current job and change the shared queue. | 7,168 callbacks across 16 new links, including 4,096 cancellations. A new job waited for its own batch every time. |
| [Submission and its two callback pairs](../../examples/c/submit/README.md) | A null worker fails before any access. The internal completion remains mandatory when the application's completion is null. | Four source profiles, both builds per profile, 212 rejected source, enum and layout changes. |
| [Public entry through `uv_once`](../../examples/c/submit/README.md#check-the-public-entry-in-the-binary) | The error path can spill before the check. On success the actual count word is `n + 1` and both initialization arguments identify the intended symbols. | 16 links, 340 distinct instruction positions across the two paths, 232 rejected changes. All four Windows pairs moved by 16 bytes. |
| [Initializer return through `uv_mutex_lock` entry](../../examples/c/submit/README.md#follow-the-initializer-return-to-the-mutex) | Both GCC builds load the worker from a constant slot and store a pair of pointers together. Only the Linux build writes the loop address before that load. | The same 16 links, 136 additional instruction positions, 184 rejected changes. The initializer has an explicit contract. |
| [Publishing a CPU job](../../examples/c/post/README.md) | The lock reply supplies the old list and idle count. The C code appends in order and requests a signal exactly when the unsigned count is nonzero. | Four source profiles, two versions each. 128 rejected changes to the source, helpers and layout. External calls have explicit replies. |
| [Compiled insertion and idle test](../../examples/c/post/README.md#from-public-entry-to-the-idle-test) | GCC reads the idle count before the fourth store. Clang reads it after. Field separation justifies both orders and the two branch destinations. | 16 links, 136 more instruction positions and 216 rejected changes. Swapping the final store's relocation into the read fails even when both objects share a section symbol. |
| [Submission through both returns](../../examples/c/post/README.md#follow-the-decision-to-return) | [One source trace](../../examples/c/post/result.hthr) matches the return code, heap and ABI state. Successful submissions use three or four replies. A null worker uses none. | 16 links, 772 of 788 instruction positions with 16 padding NOPs. 260 rejected changes to the final calls and returns. Requires provider executions. |
| [One job and both local handlers](../../examples/c/job/README.md) | Read both installed addresses. From the snapshot before unlock, two preserved pointer fields suffice for work and three for completion. Each proof requires the corresponding dispatch and current access rights. | 48 symbol intervals in the same 16 links. All 96 changed object, section and slot claims rejected. In two Windows pairs the new worker occupies the old completion address. |
| [Which mutexes are held inside `worker`?](../../examples/c/threadpool/README.md#what-changes-the-result) | Whole preprocessed function under four profiles. All 56 edits parse and compile. Twelve pass the lock check, 44 fail it, and twelve of the failures have explicit counterexample traces. [Relinked edits](../../examples/c/threadpool/README.md#compare-the-linked-worker) expose a Clang change invisible in raw function bytes. |
| [Changing the counters in the last handler](c-libuv-return.md#a-caller-visible-test) | A queued seventh job stays outside the initial six. Changes made by the sixth handler determine both counters on return. | 12,288 direct returns checked, including both timeout branches, wrapping counters, one job and an empty list. |
| [Reordering the edit](c-libuv-queue.md#all-120-orders) | 16 correct orders, 90 with premature reads, 14 with incorrect links. | 1,644,000 comparisons across four builds. The 90 orders with premature reads were never executed. |

## Tools and trust

| What you want to do | Implementation | What to inspect |
| --- | --- | --- |
| Prove assignments from C text in one line | [`c_init`](../../examples/c/writes/client.hthr) · [proof rules](../../examples/c/tactic/README.md) | Read text once and use `c_trace` for larger clients. On a concrete parser test both kernels accepted 684 entries. Arena replay took 72 ms. Reference replay took 675 seconds with a raised reduction budget. |
| Reuse a parsed library | [Clang proposal](../../examples/c/link_proposal.py) · [changed clients](../../examples/c/queue_schedules.py) | Check the proposal against Heather's reader once. Parse and prove each replacement against that value. [Measurement](c-libuv-queue.md#reuse-the-parsed-library). |
| Change a postcondition interactively | [Check, reject and repair](../../examples/c/checked_edits.py) · [timings](c-libuv-return.md#what-repeated-proof-edits-cost) | 320 edits, 35.2 ms median after a 66.8 s median open. Rejected 200 errors. Every final export equaled a fresh replayed proof. Changing imports needs another session. |
| Check measured numbers against the linked proof | [Caller proofs](../../examples/c/notify_clients.py) · [results](c-libuv-return.md#check-observed-readings-against-the-linked-proof) | 432 accepted edits, 40.4 ms median after a 53.5 s median open. Rejected 288 incorrect readings. All eight final exports matched fresh ones. |
| Load or list functions | [`read.py`](../../examples/c/read.py) | Use `--list` for first refusals, `--database` for a build, `--load` for a checked import and `--prove-as find_byte` to require a particular proof. |
| Compare a proposed edit | [`compare.py`](../../examples/c/compare.py) | [Scalar comparison](../../examples/c/README.md#compare-two-source-expressions) and [preconditions](../../examples/c/README.md#use-a-caller-precondition). Check the direction of substitution. |
| Start with existing objects | [`lift.py`](../../examples/c/lift.py) · [`validate.py`](../../examples/c/validate.py) | First recover the instructions. For a recognized search, ask for an actual path proof. |
| Survey a library | [Inventory](../../examples/c/audit.py) · [whole build](../../examples/c/lift_libuv.py) | Per-file and per-symbol outcomes, input digests and reasons for a missing verdict. |
| Check a concrete proof | [K1 driver](../../examples/c/k1.py) | Require no axioms, unfinished declarations or dependent results. A receipt is a record of a run. Rechecking verifies the proof. |
| Replay only what a theorem uses | [Proof extraction](../../crates/k1-modules/examples/proof_slice.rs) · [instructions](../../examples/c/README.md#replay-one-named-theorem) | Compute the dependency closure, remap slots and check the original declarations on restoration. Replay the extracted wire separately. |
| Prove recurring obligations | [Tactics](../../examples/c/tactic/README.md#pick-a-rule) · [workloads](../../examples/c/rapid.py) | Use ordinary checked terms for objects, arithmetic, instruction effects and linked calls. Benchmark the same goals and compare their extracted proofs. |
| Recheck only an edited client | [Edit session](../../crates/k1-modules/src/lazy/edits.rs) · [command](../../crates/k1-modules/examples/proof_edit.rs) | Pin imports, check each proposed client from the same base and export a standalone proof. Changing the imported build needs a fresh session. |
| Replay a large group | [Size limits](../../crates/k1-cli/src/replay.rs) · [combined recipe](../../examples/c/README.md#replay-every-c-example-together) | Set the node cap explicitly for large files. Arena replay is the practical checker for large generated inputs. The small kernel still runs out of steps on some parses. |
| Check what changed in Heather | [C caller](c-zlib-migration.md) · [typed positions](../../lib/std/data/list/hlist.hthr) · [native compilation](../../crates/k1-cli/src/build/native/compile.rs) | Includes stack padding, deterministic C guard selection, reusable library proofs, extraction and replay diagnostics. No new kernel rules. |

## External semantics

| Project or approach | What was actually used | How to reuse it |
| --- | --- | --- |
| [CompCert 3.18 and Rocq](c-source-survey.md#a-proof-about-todays-file-in-an-existing-semantics) | Exported Csyntax and Clight on 40 / 42 benchmark and 15 / 15 zlib units. The initial [execution proofs](../../examples/c/rocq/check.py) cover 34 distinct functions. | Use normalized Clight to start proofs today. Keep preprocessing, export and normalization assumptions visible. |
| [Different integer semantics](c-libuv-clight.md) | [Rocq](../../examples/c/rocq/Translate.v) gives the same Clight result for both edits on every input. Strict C can lose one defined input. | Specify the exact semantics before reusing an equivalence. No automatic proof transfer into K1. |
| [Cerberus](c-source-survey.md#an-executable-comparison-for-the-difficult-cases) | Interpreted empty searches, changed guards, overflow and lifetime examples. C11 translated 37 / 42 benchmark and 14 / 15 zlib units. | Use it to find disagreements and specify litmus tests. Concrete executions do not establish the universal theorem. |
| [CN](../../examples/c/rocq/cn_copy.py) | Verified an annotated copy, rejected a bad store. [Rocq](../../examples/c/rocq/Unchanged.v) also checked that the braced copy retained its normalized definition. | Borrow the modular ownership and invariant workflow. Its source permissions may be stronger than a caller needs. |
| [AutoCorres2, CH₂O, RefinedC and VST](c-source-survey.md#other-targets-worth-borrowing-from) | Surveyed abstraction, object models and separation logic. | Design references for extracting a simpler function with a proof back to the original memory operation. |
| [Frama-C, VeriFast, CBMC, SAW, Vellvm and Alive2](c-source-survey.md#other-targets-worth-borrowing-from) | Surveyed analysis, invariant discovery, bounded checks and LLVM-specific methods. | Useful sources of obligations, counterexamples and techniques. A proof at LLVM still needs both adjoining translations. |

## What to build next

| Priority for this experiment | Acceptance test |
| --- | --- |
| Share the integer and effect rules across readers | Load a signed, mutating function with a nested call through the ordinary importer and preserve fault location and the write set. |
| Give every selected field a typed object and lifetime | Derive subobject permissions from the declared profile. Generalize the partial-write experiment to mixed origins, exposure, reuse and legitimate aliases. |
| Make caller contracts compositional | Supply an actual provider for an open formatter or allocator call, including errors and returned ownership. Replace one component and recheck unchanged clients. |
| Keep the original build trustworthy | Derive more binding facts from the linked files. Run the same cases under native MSVC with its SDK and compare layouts, calls and observable behavior. |
| Reduce replay cost | Share parser and decoder computations across independently checked claims. Make source-level failures and the small kernel's step limits easy to locate. |

The [longer wishlist](c-source-survey.md#where-heather-needs-work) gives
specific tests. The first practical target is C17 plus explicit GNU11 and
GNU17 profiles, keeping GNU23, older dialects, MinGW and MSVC choices
distinct. We should retain a checked machine route for functions whose C we
cannot yet import.
