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
`fn Growing::grow`) and call them with receiver syntax (`h.grow(count)`). You can migrate whole prefix
families atomically with `heather rename --prefix old_=Type:: --in <file> --to-method`.

**Known hotspots (do not imitate):**
- Remaining `lib/std/data/` files: `lib/std/data/bitvec/*` (`resize_`, `bv_`, `bit_`, `zero_`, `sign_`, `times_`, `carry_`, `borrow_`, `shift_`, `reciprocal_`) and [list/window.hthr](../../lib/std/data/list/window.hthr) (`window_`, `nth_`).
- *(Retired in Waves 3–6: **all** of `lib/std/float/` (`0` flagged files), `list/list.hthr`, `uf/cc/{core,sound,apart,index,complete}.hthr`, `uf/backtrack.hthr`, `set/{bitset,sparse,tree_finite,finite,transfer}.hthr`, `list/bounded.hthr`, `store/{store,graph}.hthr`, `map/nat_map.hthr`, `tree/tree.hthr`, `vec/{ring_buffer,sorting}.hthr`, `hash/{swiss_table,slot_map,robin_hood}.hthr`, `tier2.hthr`, `egraph/*`, `tactic/{norm_num,mono,wlog,cdcl,simp,hgrind_core,...}`, `x86/Proofs/Encode/{Head,Sound}.hthr`.)*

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

**Do this instead:** Do not pre-register ordinary stdlib or user helpers manually — `heather build`
now splits non-trivial callees upfront into content-addressed cached `Native(f)` units (`routines.rs`)
and the proved optimizer (`placed_by_cost` in [placing.hthr](../../lib/native/optimize/placing.hthr))
re-inlines small/hot-loop callees automatically. For genuine OS/runtime boundary primitives, compile
the method directly (`Native(Growing::take_in)`, `Native(@Pages::mark)`, `Native(Growing.word)`,
`Native(block_take<Growing>)`, or `Native(λ (count: u64) => block_take<Fixed(count)>(...))`). For native
optimizer rewrite rules, register existing generic-width theorems directly with `register rule BitVec::add_zero;`
instead of writing forwarding `rule theorem` wrappers.
*(All known forwarding-wrapper and stdlib-shim hotspots in `growing.hthr`, `growing_code.hthr`,
`fixed_code.hthr`, `heap.hthr`, `paged.hthr`, `lines.hthr`, `in_bytes.hthr`, and the deleted
`find.hthr` / `routines.hthr` have been retired.)*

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

**Do this instead:** Construct the `Routine` / `Passing` value directly via
[lib/native/forward.hthr](../../lib/native/forward.hthr) (`NativeCode::forward` / `NativeCode::forward_given`).
*(All known hotspots in `lib/` have been retired.)*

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

**Do this instead:** Use `Places::identity`, `Code::forward`, and `NativeCode::forward` /
`NativeCode::forward_given` from [lib/native/forward.hthr](../../lib/native/forward.hthr).
*(All known hotspots in `lib/` have been retired.)*

---

### 1.5 Copy-pasted syscall wrappers and `w8` / `w16` / `w32` monomorphization

**What it looks like:**
- Repeating the 5-declaration bundle (`opens`, `opens_code`, `passes_name`, `open_is`, `open::native`)
  verbatim for `open`, `read_into`, `close`, `write`, `fill`, `space_new`, `space_take`, `space_give`, `space_ask`.
- Duplicating definitions and 10-line proofs three times for `8`, `16`, and `32` (`parts_8`/`parts_16`/`parts_32`,
  `Has_items_8`/`16`/`32`, `Fixed_linked_8`/`16`/`32`, `fixed_take_8`/`16`/`32`).

**Why it is a trap:** Any change to the calling convention or width model has to be edited in 3–9 places,
and proofs stay long because they never abstract over the shared descriptor (`LinuxCall`, `Entrance`, `Width`).

**Do this instead:** Use `NativeCode::forward_given` ([lib/native/forward.hthr](../../lib/native/forward.hthr))
for forwarding wrappers and `ByWidth<F>` / `WidthMap<A>` / `WordMode`
([lib/std/data/bitvec/width.hthr](../../lib/std/data/bitvec/width.hthr),
[widths-design.md](../native/widths-design.md)) for hardware-width-indexed tables and proofs.
*(All known `lib/native/` width-monomorphization hotspots in `packed.hthr`, `item_places.hthr`, `facts.hthr`,
and `fixed_code.hthr` have been retired.)*

---

### 1.6 Re-inventing `std::core` and `std::data::list` locally

**What it looks like:**
- Re-defining `Option::is_some` as `is_there`, `present`, `is_same`, or another local `is_some`.
- Re-defining `Option::unwrap_or` as `if_meant`, `or_none`, `number_in`, `lookup_option_payload`.
- Re-defining `Option::get` + `Option::get_is` locally instead of using [std::core::option_result](../../lib/std/core/option_result.hthr).
- Re-writing `List::all` / `List::any` / `Mem` by hand (`all_plain`, `is_named`, `none_named`, `below_doors`,
  `all_bit`/`any_bit`, `Is_in`).
- Maintaining a shadow prelude (such as the now-deleted `lib/std/data/store/support.hthr` or old `tactic_*`
  wrappers in [lib/std/tactic/core/support.hthr](../../lib/std/tactic/core/support.hthr))
  with `choose`, `neg`, `both`, `tactic_len`, `tactic_map`, or local equality combinators
  (`on_side`, `mapped`, `carry`, `along`).

**Why it is a trap:** Every local clone breaks lemma reuse across modules and forces callers to prove
bridge lemmas between identical concepts.

**Do this instead:** Check [option.hthr](../../lib/std/core/option.hthr),
[option_result.hthr](../../lib/std/core/option_result.hthr),
[list/core.hthr](../../lib/std/data/list/core.hthr),
[mem.hthr](../../lib/std/data/list/mem.hthr), and `std::core` first. If a small combinator genuinely does
not exist yet (e.g. `Option::map2`, `Option::or_none`, `List::Forall2`), add it to `lib/std/` instead of
defining a private one.

**Known hotspots (do not imitate):**
- *(Retired in Wave 6 + audit follow-up: `lib/std/data/store/support.hthr` deleted; `lib/std/tactic/core/support.hthr` stripped to
  11 tactic-bridge declarations; `lookup_option_payload`/`lookup_some_injective`/`lookup_none_ne_some` retired from
  `certified_lookup.hthr`; duplicate `Option::or`/`Option::or_none` consolidated into `std::core::option_result`;
  all legacy compatibility helpers (`choose`, `neg`, `both`, `either`, `member`, `impossible`, `force_false`,
  `both_left`, `both_right`, `cong`, `binary`) retired from [lib/std/data/list/core.hthr](../../lib/std/data/list/core.hthr),
  with `cong_fn` moved beside `cong_args` in [lib/std/core/logic.hthr](../../lib/std/core/logic.hthr).)*

---

### 1.7 Bloated multi-concern structs and hardcoded positional indices

**What it looks like:**
- Monolithic 18-field certificate structs mixing index witnesses, name-disjointness invariants, plan equations,
  and startup hooks (see the refactored `LinkCert` / `ProgramWF` / `EntryConfig` split in
  [program_on_linux.hthr](../../lib/native/owning/program_on_linux.hthr)).
- Indexing list literals by magic constants `0, 1, ..., 31` (`h.all(_, 7, Refl())`) instead of structural
  membership bundles (see `GrowingLinked` in [growing_in_program.hthr](../../lib/native/owning/growing_in_program.hthr)
  and `FixedLinked` / `Has_in_program` in [fixed_in_program.hthr](../../lib/native/owning/fixed_in_program.hthr)
  for the refactored pattern).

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
- Remaining `lib/std/tactic/bv/` and `lib/std/tactic/ground.hthr` files still carry a small number of legacy `J(`/
  `Eq::trans`/`Empty` proofs left untouched to preserve `bv_decide` replay stability.
- *(Retired in Wave 6: `swiss_table.hthr`, `union_find.hthr`, `list/list.hthr`, `std/memory/heap/*`,
  `native/machine/{agrees,main,place,given_right,renamed,finds,landed}.hthr`,
  `native/owning/proofs/{table_right,calls_right,built_in_right,call_turns_right,asks_in_order,leaving,starting,step_right}.hthr`,
  `x86/Thread/{WideMemory,Wide,Moves,SendAll,Compare,Insn/Repeats}.hthr`, and `lib/c0/*`; `|x|` pipe lambdas and
  `theorem ... =/:= proof;` were removed from syntax in Stage 1A.)*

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
(`heather fmt` now collapses these automatically), and keep namespace depth proportional to actual name collisions.

---

## 2. Fundamental data structures hiding in plain sight

Many clusters of ad-hoc helpers and recursive `Sort`-valued predicates in `lib/native/` and `lib/std/` are
actually standard data structures in disguise.

### 2.1 Already in `lib/std/` and `lib/native/` — use these instead of re-inventing

| If you are writing… | Use what already exists |
| --- | --- |
| `is_there`, `present`, `or`, `or_none`, `got` / `got_is`, option pair matching | [std::core::option](../../lib/std/core/option.hthr) & [std::core::option_result](../../lib/std/core/option_result.hthr) (`is_some`, `unwrap_or`, `or`, `or_none`, `get`/`get_is`, `unwrap`/`unwrap_is`, `map2`, `zip`, `some_inj`, `none_ne_some`) |
| Computational `Refl`-reducing equality or 2-index nested `J` transport | [std::core::comp_eq](../../lib/std/core/comp_eq.hthr) (`CompEq`, `lift1`, `lift2`, `lift_list`, `transport2`, `transport2_opt`, `transport2_or`, `eq2_elim`) |
| `Is_in`, `all_plain`, `none_named`, `all_bit` / `any_bit` | [std::data::list::mem](../../lib/std/data/list/mem.hthr) (`∈`, `Mem::left`/`right`, `List::all`, `List::any`, `all_iff`, `any_iff`, `all_ext`, `any_ext`) |
| Two-list positional correspondence (`All_there`, `All_stepped`) | [std::data::list::forall2](../../lib/std/data/list/forall2.hthr) (`List::Forall2`, `Forall2::get`, `Forall2::of_get`) |
| Keyed list lookup and key uniqueness (`own_names`, `found_part`) | [std::data::list::keyed](../../lib/std/data/list/keyed.hthr) (`List::find_by`, `List::has_key`, `List::unique_keys`, `UniqueKeys`) |
| Option-returning list traversal (`cons_onto`, `traverse_option`) | [std::data::list::traverse](../../lib/std/data/list/traverse.hthr) (`Option::cons_onto`, `List::traverse_option`, `List::sequence_option`) |
| Heterogeneous typed tuples (`Vals`, `Places`) | [std::data::list::hlist](../../lib/std/data/list/hlist.hthr) (`HList`, `HList::In`, `map`, `map_comp_ext`, `append`, `get`/`set`, `All`) |
| Verified persistent random-access sequence | [std::data::list::skew](../../lib/std/data/list/skew.hthr) (`SkewList<A>`: O(1) `push`/`head`/`tail`/`len`, O(log n) `get`/`set`) |
| Sorted map with linear-time combining merge (`Near`, `merge`) | [std::data::map::sorted](../../lib/std/data/map/sorted.hthr) (`SortedMap<K, V>`, `insert_with`, `union_with`, `of_list_with`, `fold_key`; pair with `Rev<K>` in [std::finite::compare](../../lib/std/finite/compare.hthr) for descending order) |
| Hardware widths, N-bit container lowering, width tables, word modes | [std::data::bitvec::width](../../lib/std/data/bitvec/width.hthr) (`Width`, `container`, `pack_u`/`pack_s`, `ByWidth<F>`, `WidthMap<A>`, `WordMode`) |
| Typed word & packed-item memory slice (`Space::has_run`/`run`/`with_run`) | [native::slice](../../lib/native/slice.hthr) (`SpaceSlice(w)`: `items`, `put`, `sub`, `see`, `on`, `enters`) |
| Identity-arg native forwarding & `Given` syscall wrappers | [native::forward](../../lib/native/forward.hthr) (`Places::identity`, `Routes::identity`, `Code::forward`, `NativeCode::forward`, `NativeCode::forward_given`) |
| Point-updated finite map (`with_block`, `plans_after`) | [std::data::map::nat_map](../../lib/std/data/map/nat_map.hthr) (`NatMap::insert` / `lookup`) |
| Squashed in-bounds list index | [std::data::list::index](../../lib/std/data/list/index.hthr) (`Index(xs)`) |
| Native optimizer pass composition & abstract-domain combinators | [native::optimize::pass](../../lib/native/optimize/pass.hthr) (`RoutinePass`, `ProgramPass`, `GuardedPass`), [native::optimize::property](../../lib/native/optimize/property.hthr) (`Property::unit`, `Property::pair`, `Reduction`, `Property::reduced_pair`), and `register rule <thm>;` |

---

## 3. Quick check before copying from an existing file

1. **Naming:** Am I about to write `foo_bar(x: Foo, ...)` instead of `Foo::bar` / `x.bar(...)`?
2. **Stdlib check:** Does `std::core::option`, `std::data::list::mem`, or `std::core` already have this helper?
3. **Copy count:** Am I writing a third copy of the same wrapper, width case, or `J` proof? Stop and extract the descriptor or combinator.
4. **Data structure check:** Does this recursive `Sort`-valued predicate or 10-field struct describe a general container (`Forall2`, `NoDupKeys`, `HList`, `SortedMap`, `SpaceSlice`) that belongs in `lib/std/` or a shared module?
5. **Proof check:** Am I writing explicit `J` motives, `by_test` helpers, `eq_subst_l` chains, or `Empty` where `rw`, `if h:`, `match e:`, `False`, or `omega`/`ground`/`grind` works directly?
