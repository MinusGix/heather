# Rung 2: spans of anything, a span that grows, and memory a function owns

Status: **design, 2026-11-24**, for Minus's review. Asked for as "the
missing parts for memory, so that runtime programs can start allocating
vectors and we can design hashmaps". It is step 6 of
`docs/native/dogfooding-plan.md` §7 (the design note rung 2 opens with) and
extends `docs/native/span-record-design.md` (`Bytes(n)`),
`docs/native/layout-design.md` §9 (functions of a laid record) and
`docs/native/native-heap-arena-design.md` (the builder's arena). It changes
no principle of `docs/compilation-vision.md`: a buffer is a value in every
meaning, addresses appear only where a level is tied to the machine (§2.5).
§10 lists what Minus decides.

## 0. Recommendation

- **A fixed-capacity hash table compiles today.** A word map in one laid
  record (keys and values side by side, a Fibonacci slot, linear probing)
  and a byte set over a lent `Bytes(n)` are compiled `runtime fn`s with
  their agreement published and runs by `refl` (the ledger,
  `lib/_tests/native/runtime/runtime_ports_tests.hthr`, "a hash table of
  fixed capacity"). What stops it being *written* the natural way is a
  short list of surface gaps (§2), each now pinned by a ledger row.
- **Spans of anything are laid records that take parameters** (Minus,
  2026-11-24: a general feature, not a type of its own). A parameter that
  sizes an array is carried at run time as a word, one that does not reach
  the layout is erased; the parameter counts elements; a variable array
  stands last in the first version. The codec laws already hold at an open
  count, and the accessor already reads at a base and count that are words
  (`Accessor::read_at`, `stored_accessor.hthr`); what is new is in the
  generator. Little-endian accessors make `laid`'s default compile (§3).
- **A vector is a parameterized laid record with a fill mark**, and pushing
  past its capacity is an outcome the function answers, never a
  precondition (§4).
- **Memory a function owns is an arena inside its one written span.** The
  arena's top is a field of a header at the span's start; an allocation is a
  window `(base, count)`; growing a vector is allocating a larger window and
  copying within the same span. The compiler's theorem needs nothing new:
  it is all one span (§5). Exhaustion is an answer (`Full`), and a caller
  that can (Rust, through an export) lends a larger span and calls again.
- **Several written spans wait for a customer one span cannot serve** (§6).
- **A hash map's correctness is a theorem about the Heather function**, not
  a `datarepr`: the `runtime fn` *is* the function the agreement certifies,
  so "it refines a finite map" is proved over the function directly, against
  `assoc.hthr`'s laws (§7).
- `mmap`, frees of single windows and metered bounds stay where they are
  filed (`native-arena-mmap`, `nh-ownership`, `memory-bound-certificates`).

## 1. What memory a `runtime fn` has

As of this note:

| What | Where | Size fixed by |
|---|---|---|
| A byte span with its length, `Bytes(n)`, read and stored at a found index | `bytes.hthr`, `rt_bytes.hthr`, `rt_bytes_loop.hthr` | the caller (`n` is a word) |
| A laid record over a span, its word fields and arrays of words indexed by a word | `laid.hthr`, `rt_held*.hthr`, `stored_words.hthr` | the type (an array's count is a literal) |
| Spans only read, besides the one written | `runtime-loop-over-several-spans` (closed) | the caller |
| A window of a span lent to a callee | `FTm::Lend`, `function_ir_lower_views.hthr` | the lender |
| The builder's arena of write-once line cells | `native_arena.hthr`, `native_build_arena.hthr` | the program's buffer |
| An arena of words in the written span, windows of it, a vector that grows (§5, built 2026-11-24) | `arena.hthr`, `arena_laws.hthr` | the type (sixteen words) and the header's limit |

and what it does not have: a span of anything but bytes with a run-time
count (an array parameter `[u64; n]` "has no runtime layout"), more than
one *written* span (`rt_file.hthr`: "a computation writes one span, span 0
of its file"), and any way to obtain memory (the Linux model's calls are
`read`, `write`, `open`, `close` and `stat`). `rt::Ty::Lines` and
`ConsLine` exist, but the lowering refuses them (`runtime-fn-arena-lists`).

`import runtime_data;` is the one import a function of a span or a laid
record needs (`lib/native/runtime/runtime_data.hthr`, this round): the
generator cites the span and record meanings by qualified name, and those
modules cannot sit under `runtime`, since the codecs' accessors are written
with `runtime fn`.

## 2. What the hash table rows showed

Written as a newcomer writes them, each refused (the ledger rows):

| Shape | Refusal | Owner |
|---|---|---|
| a lookup loop that only reads the record, or a reader of a `Bytes(n)` answering a word | "a loop that only reads the record is not taken yet"; "a function over a span returns `Mutated<…>`" | built 2026-11-24: a reader publishes the writer's statement at the record unchanged (`HWorld::unchanged`), loops included (`layout-design` §9.5, `span-record-design`); a reader loop that calls is left (`runtime-record-function-limits`) |
| the slot as `k % cap` | `bv_omega` reads `urem` as an atom, so `k % 4 < 4` is not found | built 2026-11-24: `x % c < c` at a literal, `x % n < n` under `0 < n` or `n ≠ 0`, the quotient's bounds (`bv-omega-word-remainder-quotient`); a mask (`k.band(3)`) and a shift of the top bits were found before |
| the insert as a `while` whose measure is assigned in its arms | "must decrease the measure": the search did not split the `if` | built 2026-11-24: the decreases closer splits a stuck `if` and searches each arm (`while-decrease-through-branches`, closed); its state of three words beside the span, and the stores in its arms, built in the next round (below) |
| a store under an `if` with code after it | "the span through a branch that joins again" | inside a loop's pass, built 2026-11-24: the rest of the pass is written into each arm, and a loop's state of several words is a record the span's program holds (`loop-combinator-design` §6.4; `port_set_put`, `port_count_clear_word`); a byte beside the span keeps a loop lifted (`port_count_clear`), and a join in straight-line code waits on the shared control language (dogfooding plan §5.3b) |
| `break` or `return` in a `for` (stop at the found slot) | "has no `return` yet"; a `break` lifts the loop as `f#run` (2026-12-02), which a span function does not compile | `loops-on-one-combinator` |
| a span function that ends in a call of another | "ends in `Mutated(span, value)`…"; binding the call first works | `runtime-record-function-limits` |
| a `u8` key beside the span | "takes 64-bit words beside its record" | `runtime-repr-narrow-words` |
| a table as a parameter, `mut t: [u64; 8]` | "a type with no runtime layout" | §3: built as a laid record that takes its count (`PortLimbs(n)`, straight-line; its loop waits for `loops-on-one-combinator`) |

None of these is about memory. They are rung 1 and the generator's
coverage, and they are what a port meets first. The first two rows were
closed in the round that wrote this note, and the third's elaborator half; the table keeps them so the
ledger's history reads.

## 3. Laid records that take parameters

Decided by Minus (2026-11-24): spans of anything are a general feature of
`laid record`, not a type of their own ("less magic types, more powerful
language features"). An earlier draft of this section proposed a
`Span<A>(n)` record with a meaning of its own; it would have been a second
mechanism beside laid records, and every customer with a header (a fill
mark, a count, an arena's top) would have needed both.

```heather
laid record Limbs(n: u64)     { w: [u64; n.toNat()] }
laid record Vector(cap: u64)  { len: u64, items: [u64; cap.toNat()] }
laid record Table(cap: u64)   { count: u64, entries: [Entry; cap.toNat()] }
laid record Arena(size: u64)  { top: u64, heap: [u8; size.toNat()] }
```

Today `laid` takes only a record without parameters ("`Limbs` is not a
type with no parameters"), so every size is a literal.

**Which parameters are carried.** A parameter the layout depends on is
carried at run time; one it does not depend on is erased. The layout is
computed from the declaration (`Stored<T(p…)>`'s `layout`, a function of
the parameters), so the generator reads off which parameters it mentions:

- a parameter that sizes an array (`n` in `[u64; n.toNat()]`) is a word the
  code takes beside the span's place and length, as `Bytes(n)`'s length
  word is: passed, not stored in the span's bytes;
- a parameter that does not reach the layout (a phantom index, a bound that
  only refines a field's type, a proof) is not passed at all.

A count read from the bytes themselves (a length-prefixed message, where a
field holds the count) is a different thing: the field and the count are
tied by an invariant, not by the type. It is left for a customer
(`layout-design` §10.3 notes that `Shape` has no size read from bytes
either).

**The parameter counts elements** (Minus, 2026-11-24). The span's length
word is in bytes; the record's premise is that its size, an expression in
the parameters, fits: `size(n) <= length <= span.len()`
(`Stored::Holds`, with the size now open). Because the premise is over
`Nat` and `length` is a word, every offset `base + i * stride` with
`i < n` is below `2^64`, so the code's offset arithmetic cannot wrap, and
the proofs say so once.

**The meaning needs no new theory.** `Stored::array(s, n)` already takes
any `Nat`, and its laws hold at an open count, so `laid`'s codec for a
parameterized record is the same composition with `n.toNat()` in place of
a literal. An element is `t.items.at(i)` and `t.items := t.items.put(i, x)`
(`Vec::at`/`Vec::put`, `stored_words.hthr`), under a found proof of
`i.toNat() < n.toNat()`, and the reflector maps them to the accessor's
`read_at(span, length, base, count, i)` with the count the parameter's
word where it is a literal today. The accessor's laws (`reads_at`,
`writes_at`) are stated at an open base and count already. What is new is
in the generator: the record's size and the trailing array's count as
terms in the parameter words, the parameter words among the code's
operands, and `runs_held` stated at every value of them.

**Where a variable array may stand.** In the first version, only last, like
C's flexible array member: every other field keeps a literal offset, and
only the trailing array's count is open. The design does not depend on it:
offsets are layout expressions (`layout-design` §4's run-time twins of the
layout functions), and an array of open size in the middle makes the
fields after it start at a computed base. That is the general case, built
when a customer needs it (two parallel arrays, `keys[cap]` and
`vals[cap]`, are one; a table of entries does not need it).

**Elements that are records.** `[Entry; cap]` with `Entry` a laid record:
field `f` of element `i` lies at `base + i * stride + offset(f)`, a `Part`
through the array's element and then the field (`Part::through`). The
accessor class finds the field's codec as it does for a field of a record.
Needed for the hash table's entries and the token array; arrays of words
come first.

**Byte order.** `laid`'s default is already little-endian, but only
big-endian words have compiled accessors (`Stored::u32_be`, `u64_be`,
chosen for SHA-256), which is why every compiled record in the tree says
`endian := BigEndian`. Little-endian accessors (`u32_le`, `u64_le`) make
the default compile, cost no byte swap on x86, and match what Rust lends:
a `&mut [u64]` is little-endian, so an exported function over limbs reads
Rust's values as they are. Big-endian stays an opt-in, as SHA-256 has it
(Minus, 2026-11-24).

**What the code costs.** An element's offset is `i * stride + base`: a shift
where the stride is a power of two, the multiply row otherwise
(`Operation::Mul`). The accessor tests `i` against the count on every access
today, which is never false where a proof was found; dropping it is
`layout-design` §9.5's next step and applies unchanged.

**`Bytes(n)` stays** as it is: its meaning is its bytes by conversion,
which is cheaper than a held meaning. It could later be
`laid record Bytes(n: u64) { b: [u8; n.toNat()] }` once a byte has an
accessor and the conversion route is kept for it.

**Element types are fixed per declaration** in the first version. A record
generic in its element (`Vector<A>(cap)`) has a layout that depends on
`A`'s codec, and generics by specialisation are rung 4's (dogfooding plan
§4); until then a vector is declared per element type.

**Customers.** `numeral`'s limbs (`port_pred_limbs`, ledger row 11, over
`Limbs(n)`), the token array (elements that are records), and the hash
table with a capacity chosen at run time (§7).

**Built (2026-11-24, straight-line half;** `layout-design` §11). What the
build settled or changed against the text above:

- *Which parameter is carried* is read off the field types: a parameter an
  array's count is the `toNat()` of. It is the code's operand right after
  the length word (`Limbs::dec_at::bytes(own, length, n, i, borrow)`), and
  `runs_held` takes it as the record's parameter, so no second word stands
  for it. A count computed from parameters is refused for now.
- *The theory needed one thing the text did not foresee*: a carried count
  cannot be compared with a mark's count, neither by the held meaning (at
  the pin it is `n.toNat().same(n.toNat())`, stuck) nor by a verdict
  computed by evaluation. So such an array's marks are found by offset
  alone, and the verdict checks instead that the count operand *is* the
  variable after the length word; the agreement carries that variable's
  word and that the marks count it (`rt_held_counted.hthr`). The existing
  marks and theorems are unchanged.
- *Middle arrays* are refused by type, not by trying values: a field whose
  type's size may depend on the parameters must be last.
- Not taken yet, each refused by name: loops over such records (after
  `loops-on-one-combinator`'s round 4: ledger row `port_pred_limbs`), calls
  between their functions, a span read beside a carried count, and an
  accessor that reaches both a literal-count array and a carried one.

## 4. A vector: the fill mark

A vector is a parameterized laid record (§3), nothing more:

```heather
laid record Vector(cap: u64) { len: u64, items: [u64; cap.toNat()] }
```

Its meaning is the first `len` items, a `List<u64>`, under `len <= cap`:

- `get(i)` takes `i < len`, found as every index is;
- `push(x)` stores at `len` and increments it when `len < cap`, and
  otherwise answers `Full` and leaves the vector as it was. That is
  `datarepr-design` §1.3's FINDING 1: construction is where finiteness
  bites, so the outcome is part of the answer, never a precondition an
  argument could discharge;
- `pop`, `truncate`, `clear` change only `len`.

The fill mark and the items sit in the one span the function writes, so a
function of a vector is a function of a laid record, with `cap` the word
§3 passes.

## 5. Memory a function owns: an arena in its one span

Spellings in this section are illustrative.

A vector that grows past its capacity needs memory it was not lent at that
size. The cheapest route that keeps the compiler's theorem unchanged is to
make allocation a function *of the span*:

```heather
laid record Arena { top: u64, limit: u64 }   // at the span's start; the rest is the heap
record Window { base: u64, count: u64 }       // a region of the heap, as two words

runtime fn Arena::alloc(mut self a: Arena, size: u64) → Outcome<u64>   // the base, or Full
```

- **Allocation** compares and adds: `top + size ≤ limit` gives `base := top;
  top := top + size`, otherwise `Full`. It is `native-heap-arena-design` §2's
  bump with the top a field of the span instead of a word the program keeps.
- **A vector in the arena** is a `Window` and a fill mark. Its items are at
  `base + i * stride`, which is exactly `Accessor::read_at(span, length,
  base, count, i)`.
- **Growing** allocates a window twice as large, copies the items with a
  loop over the one span (read at the old base, store at the new; no views
  are needed, it is one span), and answers the new window. The old window is
  left behind until the arena is reset.
- **Reset** is `top := mark` at a mark taken earlier: the region pattern,
  freeing everything allocated since. Freeing a single window is
  `nh-ownership`'s (§9).

**Why one span.** The function compiler's homes are already words (an
address and a length, carried by loops and handed on by calls), and the
meaning already threads the one written span's bytes (`FTm::sem`). An arena
inside it adds no level, no home and no machine reasoning: every program
over it is a program over one span, which the compiler proves today. The
rival, memory obtained from the system, needs a buffer reached through an
address in a word in the *program* compiler, the separating product of views
(`wp-view-separating-product`) and the permission change of
`byte-memory-design` §7. That is `native-arena-mmap`, for standalone
programs, and it can come later without changing any of this: the arena's
laws are about its bytes wherever they live.

**The laws, proved once in the library** (the line arena's `extend_abs` and
`cons_abs` generalised):

| Law | Statement | What it gives |
|---|---|---|
| `alloc_below` | allocation changes no byte below the old top | every window allocated before survives every later allocation |
| `alloc_fresh` | the window allocated is inside the heap and at or above the old top | a new window is disjoint from every older one, as numbers |
| `store_apart` | a store into window `W` changes no byte of a window disjoint from `W` | pushing to one vector leaves every other |
| `grow_abs` | after growing, the new window's first `len` items are the old window's | growing keeps the vector's meaning |

Disjointness is a comparison of two intervals of words, so it is decided
by evaluation or found by `bv_omega` where the windows are open, never
proved inside the compiler (vision §2.5's "geometry is decided where
addresses are numbers").

**Aliasing.** A `Window` is two words, so a program can copy one, and two
copies can then push into one window. The compiler's theorem is still
right (it is about bytes). What fails is the list-level statement "this
vector means the list it was built from" for the copy that did not push.
Under the default setup such theorems take the windows' disjointness as a
hypothesis, discharged per program by the laws above; under `nh-ownership`
the judgment discharges it once (the `Unique` fact,
`facts-on-demand-design` §7). The line arena avoids the question by writing
each cell once; a growing vector cannot. Over typed handles (`arena_handles.hthr`,
`ownership-design.md` §10.7 "Built") the hypothesis is gone: a window is
valid by a key into erased claims, two valid windows of different keys are
apart, and a window used after the reset that ended it has no proof of
validity, so its use is refused.

**Exhaustion.** `Full` is an answer, not an exit: a function has no exit.
A Rust caller that receives it lends a larger span and calls again (an
export's contract states the answer; `native-library-exports-design`). A
`write-elf` program chooses what `Full` does, normally the "memory
exhausted" exit `native-heap-arena-design` §2 already gives its tools.

**The builder's line arena** becomes the special case: a line is a window
written once while it is the top (`open_cell`/`push`/`close_cell`), and its
`extend_abs` is `alloc_below`. `runtime-fn-arena-lists` (lists as arena
cells in `rt`) stays rung 3's: cells with a tag and pointers between them
are inductive data, and this note gives them their allocator.

**Built (2026-11-24;** `lib/native/runtime/arena.hthr`, its laws
`arena_laws.hthr`, ledger rows "an arena in the written span"). What the
build settled or changed against the text above:

- *The representation.* `laid record Arena { top: u64, limit: u64, heap:
  [u64; 16] }`: the header as designed, the heap an array of words of a
  literal count. Words, because an array of words has a compiled accessor
  at a word index and a byte array field has none; a literal count,
  because the growing copy is a loop and loops over a record that takes
  parameters wait for the loop combinator's round 4. The ledger's
  `PortArena(size)` shows the rest at a run-time size: its `alloc` and
  `store` compile, its copy is refused by that reason. A `Bytes(n)` span
  has loops but no words (each word eight byte reads, the laws about
  bytes). When round 4 lands the record becomes `Arena(size)` with the
  carried `size` as the limit, and the laws carry over with `16` replaced
  by it.
- *The outcome is an enum*, `Alloc { Got(base: u64), Full }` (2026-11-24,
  `docs/native/runtime-fn-setups-design.md` §16.21): a function of a span
  answers several words as a plain function does, here the tag word and
  the base. As first built it answered one word and spelled `Full` as
  `2^64 - 1`, a value no base could be but nothing in the type said so.
  A niche (the same word, with the reason in the base's type) is designed
  in `layout-design.md` §12 and not built: one word against two does not
  matter for these calls. `alloc` tests the limit within the heap and the
  top within the limit before the sum it compares, so the sum cannot
  wrap.
- *A window is read through the heap array's accessor*, at the word index
  `base + i`: the accessor's `read_at` is called with the array's place and
  count, not the window's. A window's base as the accessor's would need an
  accessor at a computed place, which the record verdict does not take (it
  wants a known field). `Arena::read` and `Arena::store` take found proofs
  that `i < count` and that the window is inside the heap, as `Bytes::at`
  and `Vec::at` do, with no junk default past the count (Minus,
  2026-11-24). A function of a laid record does not take a proof parameter
  yet, so these two are ordinary functions and the compiled form is a
  refused ledger row; compiled code reads and stores a window under its own
  tests (`push_in`, `copy_at`).
- *A vector lives in the arena*, a header of three heap words (its
  window's base, its capacity, its length) beside its window, not a
  `Window` and a fill mark held in words. A function answered one word
  when this was built, so a push that moves the window leaves the new base
  where the next call finds it (which a header in the heap does anyway; a
  push answering its new window waits for a compiled caller of a function
  of several words, `span-function-several-words`). `grow` takes a window of twice the capacity at the top,
  points the header at it and copies; `push` is `push_in` (2 when full),
  then `grow` and `push_in` again; past the limit it answers 0 with the
  arena as it was. Accepted as the default (Minus, 2026-11-24): one header
  per vector, so `h` is a stable reference across growth and the laws
  compose by location; a header held by value could be copied, and the
  copy that did not push would name a window grown away from it (the
  aliasing below). A header held by value (in registers, returned from
  calls) comes later as a second placement of the same laid record, once
  results of several words and ownership exist.
- *The laws, as proved* (over the functions; `runs_held` carries each to
  the bytes): `alloc_below` is stronger than stated (allocation changes no
  heap word at all); `alloc_fresh` gives the base of an answer `Got(base)`
  as the old top, inside the limit and the heap, the top past it, and with
  it `alloc_apart` (apart from every window below the old top),
  `alloc_got` (where it fits, `Got` of the old top) and `alloc_full` (at
  the limit, `Full` and the arena as it was); `store_apart` is stated at reads: a
  store into `W` changes no read of a window `V` apart from it, both inside
  the heap, each element under its found proof (`read_store_same` reads
  back what was stored); `grow_abs` holds under `VecInv` (header and window below the
  top and apart, length within capacity). `push_in_abs` adds that a push
  with room appends. The copy's invariant is proved by induction on its
  measure, since a `mut self` loop gets step equations and no `induct`
  principle.
- *Aliasing* is as the text says: the negative control keeps a window past
  a reset, allocates it again, and shows the two meet (`¬Apart`) and a
  store through one is read through the other
  (`lib/_tests/native/runtime/arena_laws_tests.hthr`).
- What the generator's limits shaped: a heap index's bound is tested where
  the index is used (`h < 14`), as `bv_omega` does not read a bound through
  a sum of words read from the heap; a window's `read` and `store` are
  ordinary functions until a function of a record takes a proof parameter
  (`runtime-record-function-limits`); and `push`, a call, a test
  of its answer and a call, gets no branch equations, so its meaning is
  read off `push_in_abs` and `grow_abs` (a `push` whose arms call two
  functions is refused by the elaborator,
  `mut-self-arms-calling-two-functions`).

## 6. Several written spans

`rt_file.hthr`'s computations write one span and read others; a call lends
windows of them (`FTm::Lend`). FunctionIR lowers views of one buffer, any
of them written, where the path knows them apart, and puts every written
window back (`views-of-one-buffer-apart`). A `runtime fn` lends a window
to read of the span the call writes beside the written window
(`rt-window-of-the-written-span`, 2026-11-25): the reflector emits both as
views of span 0, the meaning reads the window to read off the span as it
is at the call, and the function compiler refuses the call where the path
does not order the windows' bounds (`runtime_span_split_tests.hthr`:
`shift_at` with `mid` open, `shift_two` at a literal, `shift_gap` ordered
by a comparison, `shift_over` and `shift_backwards` refused by name).
Two *written* windows of the written span (`split_at_mut` with both
halves written) are not said in `rt`: the callee would write two spans,
and an `FTm` computation writes one (below; `rt-several-written-spans`).
A program statement lends its first buffers whole
(`statement-lends-named-buffers`).

Every customer in §3 to §7 fits one written span: a vector and a map
together are two windows of one arena. So rung 2 does not wait on two
written spans. They are wanted when a function is handed two buffers it did
not allocate and writes both (a `memcpy` between buffers its caller owns,
ledger row 15; a codec reading one image and writing another). Then the
meaning threads a list of spans. Below it nothing is missing: FunctionIR's
`put_views` puts back several windows and `Loan::view_windows_reads` is
stated for any set of them (`views-of-one-buffer-apart`). Four home words per two spans make register
pressure the first cost (`function-ir-values-in-kept-registers`).

## 7. The hash map

**Today** (the ledger rows): capacity fixed by the type, open addressing,
linear probing, 0 the empty key, a Fibonacci slot or a mask. Probing ends in
its own call with each arm its own `Mutated`; lookup is written as a
function that leaves the record (until readers land, §2).

**Its specification is a theorem about the function.** A `runtime fn` is
ordinary Heather, and its agreement says the code is that function. So
"this table is a finite map" is proved over the compiled functions as
Heather functions, against `assoc.hthr`'s laws, with no `datarepr` between.
Built (2026-11-24) at the ledger's capacity: the table is
`lib/native/runtime/word_map.hthr` (`WordMap`) and its laws
`word_map_laws.hthr`:

- `abs(m)` is the association list of the occupied slots, and a lookup in
  it is read off the slots (`abs_get_at`, `abs_get_none`), so each
  operation's agreement is a statement about which slots it changed
  (`abs_get_same` over `Moves` both ways);
- `WordMapInv(m)` is the probing invariant: every key is reachable from its
  home slot without passing an empty one, keys are distinct, `count` is the
  number of occupied slots, and one slot is empty;
- `insert` keeps it and, on its success arm, means `assoc_set` up to
  lookup (`insert_get`): at every key, `abs(insert(m, k, v)).assoc_get(i)`
  is `abs(m).assoc_set(k, v).assoc_get(i)`. Equality of the lists is the
  wrong statement, since `assoc_set` shadows by consing and a table holds
  one row per key in slot order. The full answer comes only at `cap - 1`
  keys (`insert_full`);
- `get` means `assoc_get` under the invariant (`get_is`), and `remove`,
  backward shifting, keeps the invariant and means `assoc_remove`
  (`remove_spec`); the laws `get_insert_same`, `get_insert_other`,
  `get_remove_same`, `get_remove_other` follow.

**The table keeps one slot empty.** Backward shifting (Knuth's Algorithm R)
stops at an empty slot; at a full table it runs out of slots first, and a
key it moved across the wrap is left behind a later hole
(`shift_at_full_is_wrong`: removing from a closed full table leaves a key
stored twice). So insert answers full at `cap - 1` keys; with rehashing
the load factor keeps the slot instead.

The proofs are inductions along each function's own recursion (`f::induct`
applied to a motive, a stated lemma per case); the shift's invariant
counts slots from the removed key's slot and keeps an original empty slot
ahead of the scan (`ShiftInv`). `datarepr` earns its place when generic
code over `List` or a map interface is to run on the table (transfer),
which is rung 4's. The capacity as a parameter and rehashing are
`runtime-hash-map-rehash`.

**With §3 and §5**: the table is a `Table(cap)` laid record whose trailing
array holds its entries, in a window of the arena, and a full table (or a load factor reached) allocates a window
of twice the capacity and reinserts every entry, the old window left until
reset. Deletion takes tombstones or backward shifting; backward shifting
keeps the invariant above without a third slot state and is preferred.

**Keys that are byte strings** are windows of the arena; hashing one is a
read-only loop (FNV compiles today, ledger row "FNV-1a"), comparing two is a
read-only loop over two windows of one span, which is a reader (§2) and
needs no second written span.

**Generic `K`, `V`.** The table is generic in its entry's codec at
kerneltime, and the accessor class finds the code per codec, so one
`runtime fn` per instantiation is what the generator emits once generics by
specialisation exist (rung 4: an ordinary generic `fn` is refused today,
ledger row `port_bump_twice`). Until then a table is written per key and
value type.

## 8. Order of work

Each step lands its ledger rows; none needs a decision beyond §10's.

1. **The surface gaps of §2** that rung 1 does not already own: readers,
   the remainder's bound and the `while` decrease (all three built
   2026-11-24).
2. **Laid records that take parameters** (§3): `laid` over a record with
   word parameters and a trailing array of open count, the parameter words
   among the code's operands, `runs_held` at every value of them, and the
   little-endian accessors. Customer: `numeral`'s limbs. Issue
   `runtime-span-of-codec`. **The straight-line half is built**
   (2026-11-24); loops over such records wait for the loop combinator's
   round 4, which moves `rt_held_loop`.
3. **Elements that are records** (§3) and **the vector** (§4) over 2; push
   answers `Full`. Customers: the token array, the growing vector.
4. **The arena** (§5): `Arena`, `alloc`, `reset`, the four laws, the growing
   vector over 2 and 3. Issue `runtime-arena-in-span`. **Built**
   (2026-11-24) at a heap of a literal sixteen words; at a run-time size
   after the loop combinator's round 4.
5. **The hash map's specification** (§7), first at fixed capacity over the
   ledger's table (built 2026-11-24, `runtime-hash-map-spec`), then
   rehashing over 4 (`runtime-hash-map-rehash`).
6. Two written spans (§6) when a customer needs them.

Steps 2 and 5's first half are independent and can run in parallel.

## 9. What this does not do

- No `mmap` (`native-arena-mmap`), no free of a single window, no garbage
  collection: one arena, reset whole or to a mark.
- No allocation bound as a theorem (`memory-bound-certificates`); a
  program's arena size is chosen by its caller.
- No change to `Source`, FunctionIR, the lowering or
  `native_compile_correct`.
- No `datarepr` declaration; `datarepr-guarded-images` stays the route for
  the arena's representations when transfer wants them.

## 10. Questions for Minus

1. **Exhaustion as an answer.** `Full` is returned, and a caller that can
   retry lends more (§5). Recommended: yes; the alternative, an exit, exists
   only for programs.
2. **The arena in the written span** rather than memory from the system
   first (§5). Recommended: yes; `mmap` keeps its issue for standalone
   programs.
3. **Spans of anything.** Answered (Minus, 2026-11-24): a general feature
   of `laid record`, its parameters carried where they size the layout and
   erased where they do not, counting elements, the variable array last in
   the first version with a design that allows it anywhere, and
   little-endian the default (§3).
4. **Hash map correctness as theorems about the function**, against
   `assoc`, before any `datarepr` (§7). Recommended: yes.
