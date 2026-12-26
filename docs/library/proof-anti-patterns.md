# Proof and library anti-patterns (what not to imitate)

[The style guide](../style-guide.md) states the rules and [Program and proof style](program-and-proof-style.md)
states the positive ideal. This document tracks the **failure modes that actually exist in `lib/` today** —
because existing files are contagious: agents open a neighboring file, imitate its local habits, and
perpetuate legacy debt even when the style guide says otherwise.

**Rule of thumb:** before imitating a pattern from an existing file in `lib/`, check whether it is listed
below. If it is, **do not copy it** — use the modern idiom or extract the missing abstraction instead. As
hotspots are cleaned up, remove them from the lists here.

---

## 1. Anti-patterns in `lib/` today

### 1.1 Prefix-named free functions instead of namespaces and methods

**What it looks like:**
```heather
fn space_peek_from(s: Space, start, i: u64, ...) → u64 { ... }
fn growing_grow(h: &mut Growing, count: u64, ...) → Bool { ... }
fn span_end(s: Span) → ℕ { ... }
fn uf_find(u: Uf, x: ℕ) → ℕ { ... }
```

**Why it is a trap:** It hides what type an operation belongs to, defeats dot-call syntax (`h.grow(count)`),
and splits a file across multiple prefixes so `scripts/prefixes` can miss it (e.g. `space_*` + `growing_*`
in the same file).

**Do this instead:** Put operations and laws in the type's namespace (`namespace Growing { ... }` or
`fn Growing::grow`) and call them with receiver syntax (`h.grow(count)`).

**Known hotspots (do not imitate):**
- [lib/native/growing.hthr](../../lib/native/growing.hthr) (`space_*`, `growing_*`)
- [lib/native/owning/fixed_code.hthr](../../lib/native/owning/fixed_code.hthr) (`fixed_*`),
  [lib/native/owning/growing_code.hthr](../../lib/native/owning/growing_code.hthr) (`growing_*`),
  [lib/native/owning/growing_in_program.hthr](../../lib/native/owning/growing_in_program.hthr) (`has_*`)
- Legacy-ported `lib/std/data/`:
  [span.hthr](../../lib/std/data/set/span.hthr) (`span_*`),
  [union_find.hthr](../../lib/std/data/uf/union_find.hthr) (`uf_*`),
  [seg_tree.hthr](../../lib/std/data/tree/seg_tree.hthr) (`seg_*`),
  [slot_map.hthr](../../lib/std/data/hash/slot_map.hthr) (`slot_*`),
  [egraph/core.hthr](../../lib/std/data/egraph/core.hthr) (`eg_*`),
  [robin_hood.hthr](../../lib/std/data/hash/robin_hood.hthr) (`rh_*`),
  [vec/view.hthr](../../lib/std/data/vec/view.hthr) (`model_*`)

---

### 1.2 One-line forwarding wrapper + `::native { by read }` + `calls_* { Refl() }` tails

**What it looks like:**
```heather
fn growing_take_in(h: &mut Growing, j, n: u64) → Option<u64> { h.take_in(j, n) }
fn growing_take_in::native → Native(growing_take_in) { by read }
register native growing_take_in::native;
theorem calls_take_in(h: Growing, j, n: u64): Growing::take_in(h, j, n) = growing_take_in(h, j, n) { Refl() }
register native calls_take_in;
```

**Why it is a trap:** Scores of identical 5-declaration blocks drown out the real logic in a file and invent
a parallel set of free-function names (`growing_take_in`) that duplicate the real methods (`Growing::take_in`).

**Do this instead:** Compile/register the method directly where `by read` supports it; if `by read` or
`register native` cannot accept a method or needs a wrapper for a technical reason, file/link an issue rather
than silently multiplying wrapper tails across new files.

**Known hotspots (do not imitate):**
- [lib/native/growing.hthr](../../lib/native/growing.hthr) (lines 744–868, 11 copies)
- [lib/native/heap.hthr](../../lib/native/heap.hthr) (lines 19–252, 11 copies)
- [lib/native/owning/fixed_code.hthr](../../lib/native/owning/fixed_code.hthr) (lines 26–102) and
  [lib/native/owning/growing_code.hthr](../../lib/native/owning/growing_code.hthr) (lines 25–101)
- Already leaked into [lib/native/examples/primes/on_linux.hthr](../../lib/native/examples/primes/on_linux.hthr) (lines 89–101)

---

### 1.3 Dummy `*_types` functions compiled solely to harvest `Passing` / signatures

**What it looks like:**
```heather
fn space_take_types(s: &mut Space, start, n, count, k: u64, ...) → Option<u64> { None }
fn space_take_types::native → Native(space_take_types) { by read }
// Later, solely to read `space_take_types::native.routine.params` / `.ways` / `.how`
```

**Why it is a trap:** It abuses `by read` as a signature macro by emitting dead functions with fake bodies
(`{}`, `0`, `None`).

**Do this instead:** Construct the `Routine` / `Passing` value directly (or via a reusable `NativeCode`
forwarding builder — see §2.2).

**Known hotspots (do not imitate):**
- [lib/native/growing.hthr](../../lib/native/growing.hthr) (lines 153–183, 334–336)
- Already leaked into [lib/native/examples/packed_run.hthr](../../lib/native/examples/packed_run.hthr) (lines 39–53, 89–103)
  and [lib/native/examples/primes/on_linux.hthr](../../lib/native/examples/primes/on_linux.hthr) (lines 57–71)

---

### 1.4 Hand-rolled identity argument chains (`Place::mk(0, Squash::mk(Refl())), ...`)

**What it looks like:**
```heather
Code::call(_, _, target,
    (Place::mk(0, Squash::mk(Refl())),
     (Place::mk(1, Squash::mk(Refl())),
      (Place::mk(2, Squash::mk(Refl())), ()))),
    (In::here([], _), ()))
```

**Why it is a trap:** Every forwarding routine hand-writes a nested tuple of positional indices `0..n-1`
with identical `Squash::mk(Refl())` proofs.

**Do this instead:** Build a single `Places::identity(params)` / `Code::forward(target)` combinator and
prove its forwarding semantics once (see §2.2).

**Known hotspots (do not imitate):** 13 call sites across
[files.hthr](../../lib/native/files.hthr),
[lent.hthr](../../lib/native/lent.hthr),
[growing.hthr](../../lib/native/growing.hthr),
[copies.hthr](../../lib/native/copies.hthr),
[examples/packed_run.hthr](../../lib/native/examples/packed_run.hthr), and
[examples/primes/on_linux.hthr](../../lib/native/examples/primes/on_linux.hthr).

---

### 1.5 Copy-pasted syscall wrappers and `w8` / `w16` / `w32` monomorphization

**What it looks like:**
- Repeating the 5-declaration bundle (`opens`, `opens_code`, `passes_name`, `open_is`, `open::native`)
  verbatim for `open`, `read_into`, `close`, `write`, `fill`, `space_new`, `space_take`, `space_give`, `space_ask`.
- Duplicating definitions and 10-line proofs three times for `8`, `16`, and `32` (`parts_8`/`parts_16`/`parts_32`,
  `Has_items_8`/`16`/`32`, `Fixed_linked_8`/`16`/`32`, `fixed_take_8`/`16`/`32`).

**Why it is a trap:** Any change to the calling convention or width model has to be edited in 3–9 places,
and proofs stay long because they never abstract over the shared descriptor (`LinuxCall`, `Entrance`, `Width`).

**Do this instead:** Parameterize over the descriptor (`LinuxCall`, `Width`, or a `ByWidth<F>` family)
and write one forwarding constructor / theorem.

**Known hotspots (do not imitate):**
- Syscall/entrance bundles: [files.hthr](../../lib/native/files.hthr), [lent.hthr](../../lib/native/lent.hthr), [growing.hthr](../../lib/native/growing.hthr)
- Width triples: [fixed_code.hthr](../../lib/native/owning/fixed_code.hthr),
  [growing_code.hthr](../../lib/native/owning/growing_code.hthr),
  [program_in_memory.hthr](../../lib/native/owning/program_in_memory.hthr)

---

### 1.6 Re-inventing `std::core` and `std::data::list` locally

**What it looks like:**
- Re-defining `Option::is_some` as `is_there`, `present`, `is_same`, or another local `is_some` (two
  different copies exist in [lib/native/entrance.hthr](../../lib/native/entrance.hthr) alone!).
- Re-defining `Option::unwrap_or` as `if_meant`, `or_none`, `number_in`, `lookup_option_payload`.
- Re-defining `Option::get` + `Option::get_is` as `got` + `got_is` in
  [program_on_linux.hthr](../../lib/native/owning/program_on_linux.hthr).
- Re-writing `List::all` / `List::any` / `Mem` by hand (`all_plain`, `is_named`, `none_named`, `below_doors`,
  `all_bit`/`any_bit`, `Is_in`).
- Maintaining a shadow prelude ([lib/std/data/store/support.hthr](../../lib/std/data/store/support.hthr))
  with `choose`, `neg`, `both`, `DataOr`, `data_same`, `data_false_elim`, or local equality combinators
  (`on_side`, `mapped`, `carry`, `along`).

**Why it is a trap:** Every local clone breaks lemma reuse across modules and forces callers to prove
bridge lemmas between identical concepts.

**Do this instead:** Check [option.hthr](../../lib/std/core/option.hthr),
[mem.hthr](../../lib/std/data/list/mem.hthr), and `std::core` first. If a small combinator genuinely does
not exist yet (e.g. `Option::map2`, `List::Forall2`), add it to `lib/std/` instead of defining a private one.

**Known hotspots (do not imitate):**
- [lib/std/data/store/support.hthr](../../lib/std/data/store/support.hthr) (and its importers: `swiss_table`, `span`, `union_find`, `pointwise`, `view`, `nat_map`)
- [lib/std/data/map/certified_lookup.hthr](../../lib/std/data/map/certified_lookup.hthr) (`lookup_option_payload`, `LookupOptionNonempty`, ...)
- [lib/std/data/list/pointwise.hthr](../../lib/std/data/list/pointwise.hthr) (`all_bit`, `any_bit`)
- [lib/native/entrance.hthr](../../lib/native/entrance.hthr),
  [lib/native/growing.hthr](../../lib/native/growing.hthr),
  [lib/native/given.hthr](../../lib/native/given.hthr),
  [lib/native/table.hthr](../../lib/native/table.hthr),
  [lib/native/owning/program_on_linux.hthr](../../lib/native/owning/program_on_linux.hthr),
  [lib/native/owning/parts_in_memory.hthr](../../lib/native/owning/parts_in_memory.hthr)

---

### 1.7 Bloated multi-concern structs and hardcoded positional indices

**What it looks like:**
- `On_linux` in [program_on_linux.hthr](../../lib/native/owning/program_on_linux.hthr) (18 fields mixing
  index witnesses into `parts`, name-disjointness invariants, plan equations, and OOM startup hooks).
- `Has_growing` + 32 numbered `has_*` lemmas in
  [growing_in_program.hthr](../../lib/native/owning/growing_in_program.hthr) indexing a 32-element list
  literal by magic constants `0, 1, ..., 31` (`h.all(_, 7, Refl())`).

**Why it is a trap:** Every theorem over the struct drags in unrelated obligations, and reordering a list
silently breaks dozens of numbered index proofs.

**Do this instead:** Factor distinct concerns into small composable records (placement witness, well-formedness,
entry configuration) and express linked bundles structurally instead of by hardcoded list positions.

---

### 1.8 Raw `J` / `cong` / `eq_subst_l` / `by_test` / `Empty` proof noise

**What it looks like:**
- Multi-line explicit `J(λ (t: Space) _ => ..., p, h)` or 2-level nested `J` over `Option<a = b> × Option<u = w>`
  copy-pasted across five lemmas.
- Local boolean-case helpers (`by_test`, `by_side`, `by_name`, `either`) written to generalize a test result
  before matching.
- Manual `Bool::and_true_of` + `eq_subst_l` + `cong(λ (b: Bool) => match b { ... })` chains.
- Using `Empty` / `false_elim` / `→ Empty` instead of `False` / `⊥` / `¬`.
- Using legacy `leb`, `same`, `Succ(k)`, `Nil`/`Cons` or `Eq::trans(h, g)` (which means `h.symm.trans(g)`).

**Why it is a trap:** It hides a 2-line proof inside 25 lines of transport boilerplate and makes statements
and proofs unreadable.

**Do this instead:**
- Use `rw(h);` for transport, `if h: P { ... } else { ... }` or `match e: expr { ... }` for case splits
  with equations, and `by omega` / `by ground` / `by grind` / `by decide` for arithmetic and decidable goals.
- If a 2-index dependent transport really is needed repeatedly (e.g. `Routine` parameter/way equality),
  extract one generic transport lemma (`move_sig`) instead of pasting nested `J`s.
- Use `False` / `⊥` / `¬` instead of `Empty` and `h.trans(g)` / `h.symm` instead of `Eq::trans`.

**Known hotspots (do not imitate):**
- Nested `J`s: [given.hthr](../../lib/native/given.hthr) (L439), [entrance.hthr](../../lib/native/entrance.hthr) (L417–504)
- `eq_subst_l` + `cong` chains: [growing.hthr](../../lib/native/growing.hthr) (L432–603),
  [swiss_table.hthr](../../lib/std/data/hash/swiss_table.hthr), [union_find.hthr](../../lib/std/data/uf/union_find.hthr)
- `by_test`/`either` helpers: [files.hthr](../../lib/native/files.hthr), [entrance.hthr](../../lib/native/entrance.hthr),
  [parts_in_memory.hthr](../../lib/native/owning/parts_in_memory.hthr), [rules_right.hthr](../../lib/native/owning/proofs/rules_right.hthr)
- Raw `Empty`: [program_on_linux.hthr](../../lib/native/owning/program_on_linux.hthr), [given.hthr](../../lib/native/given.hthr), [entrance.hthr](../../lib/native/entrance.hthr)

---

### 1.9 Deeply nested namespace blocks

**What it looks like:**
```heather
namespace Native {
    namespace Owning {
        namespace InHeap {
            ...
        }
    }
}
```
combined with leaky cross-module paths like `native::owning::parts_in_memory::Native::Owning::InHeap::not_true`.

**Why it is a trap:** Wastes 12 columns of indentation on every line and triggers premature line wrapping
throughout the file.

**Do this instead:** Flatten single-child nested namespaces to `namespace Native::Owning::InHeap { ... }`
(once nested namespace syntax lands), and keep namespace depth proportional to actual name collisions.

---

## 2. Fundamental data structures hiding in plain sight

Many clusters of ad-hoc helpers and recursive `Sort`-valued predicates in `lib/native/` and `lib/std/` are
actually standard data structures in disguise.

### 2.1 Already in `lib/std/` — use these instead of re-inventing

| If you are writing… | Use what is already in `lib/std/` |
| --- | --- |
| `is_there`, `present`, `or_none`, `got` / `got_is`, `Has` | [std::core::option](../../lib/std/core/option.hthr) (`is_some`, `IsSome`, `unwrap_or`, `get`, `some_inj`, `none_ne_some`, `bind_split`) |
| `Is_in`, `all_plain`, `none_named`, `all_bit` / `any_bit` | [std::data::list::mem](../../lib/std/data/list/mem.hthr) (`∈`, `List::all`, `List::any`, `all_iff`, `any_iff`) |
| Point-updated `ℕ → Option<V>` (`with_block`, `plans_after`) | `MapModel` / `override` ([std::data::vec::view](../../lib/std/data/vec/view.hthr)) |
| Squashed in-bounds list index | [std::data::list::index](../../lib/std/data/list/index.hthr) (`Index(xs)`) |

### 2.2 Buried or missing fundamental abstractions to extract

| Buried today in… | Fundamental data structure / abstraction | What extracting it replaces |
| --- | --- | --- |
| `All_there`, `All_stepped`, `stepped_there`, `all_found` ([program_on_linux.hthr](../../lib/native/owning/program_on_linux.hthr), `lent_as_tree.hthr`, `machine/has_bytes.hthr`) | **`List::Forall2(R, xs, ys)`** + generic `Forall2::get` projection | Every bespoke two-list positional correspondence predicate and lookup lemma |
| `own_names`, `is_named`, `named`, `not_there`, `found_part` ([parts_in_memory.hthr](../../lib/native/owning/parts_in_memory.hthr)) | **Unique-key association list (`NoDupKeys` / `KeyedList`)** | Ad-hoc unique-key lookup proofs (`find(k) = Some(xs[i])`) |
| `Native::Tree<A>`, `Native::Items<A>`, `Native::Table<A>` ([lib/native/table.hthr](../../lib/native/table.hthr)) | **Okasaki skew-binary random-access list** (`lib/std/data/`) | A full verified O(1) `push` / O(log n) `get`/`put` persistent sequence currently hidden inside `namespace Native` |
| `Near`, `put_in`, `merge`, `tidy`, `merge_all` ([lib/native/owning/table.hthr](../../lib/native/owning/table.hthr)) | **Sorted association map with join (`SortedMap::union_with`)** | Ad-hoc sorted `ℕ`-keyed merge/dedup logic |
| `Vals`, `Places`, `joined`, `read`, `move_places`, `small_all` ([value.hthr](../../lib/native/value.hthr), [scope.hthr](../../lib/native/scope.hthr), [entrance.hthr](../../lib/native/entrance.hthr)) | **Heterogeneous list (`HList<F, ts>`)** + typed renaming (`Context` / `Moves`) | Repeated structural recursion over `List<Ty>` in every native module |
| `same_width`, `same_ty`, `at_width`, `at_lent`, `at_lanes`, `cons_same` ([value.hthr](../../lib/native/value.hthr)) | **Computational `Refl`-reducing equality (`CompEq<A>`)** + `lift1`/`lift2` | ~180 lines of manual `Option<a = b>` congruence combinators |
| `moved`, `moved_does`, `moved_through` ([native.hthr](../../lib/native/native.hthr), [given.hthr](../../lib/native/given.hthr), [entrance.hthr](../../lib/native/entrance.hthr)) | **2-index dependent transport (`move_sig`)** | 5 copy-pasted 2-level `J` proofs |
| `Place::mk(0, Squash::mk(Refl())), ...`, `opens`/`reads`/`closes`, `space_*_types` ([files.hthr](../../lib/native/files.hthr), [lent.hthr](../../lib/native/lent.hthr), [growing.hthr](../../lib/native/growing.hthr)) | **`Places::identity` + `Code::forward` + `NativeCode::forward_given` / `forward_entrance`** | All 13 hand-rolled identity call chains, 9 copy-pasted wrapper bundles, and dummy `*_types` functions |
| `Space::has_run`/`run`/`with_run`, `Growing::holds`, `parts_{8,16,32}` ([entrance.hthr](../../lib/native/entrance.hthr), [growing.hthr](../../lib/native/growing.hthr), [program_in_memory.hthr](../../lib/native/owning/program_in_memory.hthr)) | **Typed memory slice (`SpaceSlice<w>`)** + **width-indexed family (`ByWidth<F>`)** | Scattered `(s, start, n, there)` plumbing and 3x `w8`/`w16`/`w32` copy-paste |
| `annotate`, `with_it`, `listed`, inline `Option` pair matching | **`Option::map2`**, **`Option::cons_onto`**, **`List::traverse_option`** | Ad-hoc option-lifting helpers across `lib/native/` and `lib/std/` |
| `On_linux` (18 fields), `Has_growing` + 32 `has_*` indices ([program_on_linux.hthr](../../lib/native/owning/program_on_linux.hthr), [growing_in_program.hthr](../../lib/native/owning/growing_in_program.hthr)) | **Factored `LinkCert` / `ProgramWF` / `EntryConfig` + `LinkedBundle`** | Monolithic certificate structs and brittle hardcoded list-index DAGs |

---

## 3. Quick check before copying from an existing file

1. **Naming:** Am I about to write `foo_bar(x: Foo, ...)` instead of `Foo::bar` / `x.bar(...)`?
2. **Stdlib check:** Does `std::core::option`, `std::data::list::mem`, or `std::core` already have this helper?
3. **Copy count:** Am I writing a third copy of the same wrapper, width case, or `J` proof? Stop and extract the descriptor or combinator.
4. **Data structure check:** Does this recursive `Sort`-valued predicate or 10-field struct describe a general container (`Forall2`, `NoDupKeys`, `HList`, `SortedMap`, `SpaceSlice`) that belongs in `lib/std/` or a shared module?
5. **Proof check:** Am I writing explicit `J` motives, `by_test` helpers, `eq_subst_l` chains, or `Empty` where `rw`, `if h:`, `match e:`, `False`, or `omega`/`ground`/`grind` works directly?
