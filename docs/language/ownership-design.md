# Ownership, Borrows, and Shared Mutation — Living Specification

> The checker described here belongs to the toolchain before the K1 cutover. In K1, ownership comes at
> part E of [the native compiler](../native/compiler-design.md#13-ownership), with [simpler rules](ownership-k1-design.md).

> **History archived:** The 6,173-line session chronicle from 2026-11-24 to 2026-11-26 is preserved at `docs/archive/ownership-design-chronicle.md` (and the superseded 16k-line patched-invariant `sound*.hthr` proof remains in git history at `origin/claude/focused-darwin-it31c1`). This document is the compact, authoritative specification going forward.

---

## 1. Core Principles & Architectural Stance

1. **Disciplines are libraries (`docs/compilation-vision.md` Principle 7).** Ownership is a decidable judgment (`lib/lang/ownership/checker.hthr`) over reflected code (`body.hthr`) plus one soundness theorem against an operational semantics (`run.hthr`) and placement into bytes (`placement.hthr`). The kernel never learns the word "ownership".
2. **Values in the meaning, addresses in the machine.** In the mathematical meaning (`body.hthr`), there are no references at all: a place lent to change means its value goes in and the updated value comes back. Ownership words control permission (who may read, write, or own), never representation.
3. **Predictable cost rule.**
   - Values that fit in registers (words; small plain records) travel in registers in every mode (read = copy in, `&mut` = copy in & out, `move` = copy).
   - Larger values (buffers, sequences, large records) travel by address.
   - **No implicit clones** of non-word data (`copy` is explicit); **no implicit moves** (`move` is written on both parameter and argument).
4. **One text, three levels.**
   - **Level 1 (Meaning, `body.hthr`):** Pure value semantics over `Env` of `Dyn`.
   - **Level 2 (Run, `run.hthr`):** Heap of blocks (`Heap`) + cells (`Plain` or `Refer`) + activation write scope (`Act`).
   - **Level 3 (Bytes, `placement.hthr` → `lib/native/bytes_level/`):** Concrete byte-addressed memory and x86-64 contracts (`x86_64_memory_contract.hthr`).

---

## 2. The Surface (Agreed 2026-11-26)

Write `&` or `&mut` only where the difference is visible across a boundary, and `move` where ownership changes hands:

| Position | Syntax | Meaning |
|---|---|---|
| Parameter / argument | *(none)* | Shared read loan (or copy for register-sized data; unobservable to callee) |
| Parameter / argument | `&mut` | Exclusive loan to mutate; updated value comes back |
| Parameter / argument | `move` | Ownership transfers in; caller's variable is statically gone |
| Result | plain `T` | Owned value |
| Result | `&{…} T`, `&mut{…} T` | View living inside the named place(s) |

Example signatures:
```heather
fn copy_span(src: List<u8>, dst: &mut List<u8>, same: src.len() = dst.len())
fn push(v: &mut Vec<A>, move x: A)
fn field(line: List<u8>, k: u64) → (lo: u64, hi: u64, f: &{line[lo .. hi]} List<u8>)
```

- **No dereference syntax:** inside `copy_span`, `dst` is used directly as a value (`dst[i] := …`).
- **Regions are places, not lifetime variables:** `&{m} V` ("somewhere inside `m`"), `&{line[lo .. hi]} List<u8>` (exact place, leaving the rest writable), `&{a, b} T` (union), or elided `&T`.
- **Types declare their places (accessors):** a place is a path of lawful lens steps (`get`/`put` + validity precondition + apartness decider). Built-in: fields, elements, windows; custom lawful accessors (e.g., even vs. odd indices) plug into the same generic soundness theorem.
- **Obligations are solver-default arguments:** accessor preconditions and apartness residuals use Heather's existing `:= infer` / solver-default mechanism (`hx: x > 0 := infer`), with linear arithmetic over hypotheses in scope.
- **Pure meaning of `&mut` functions (provisional):** returns the result followed by changed parameters (a 1-tuple collapses to the value: `sort(xs)` returns the sorted list, `pop(xs)` returns a pair).
- **Explicitly deferred to later rounds:** borrows stored inside data (`&mut{o} T` fields / objects with holes), moving out of the middle of a structure, returned `&mut` views, and user declaration syntax for custom accessors.

---

## 3. The Local Soundness Invariant (Refined §26)

The original 16k-line proof (`sound*.hthr`) choked because it defined agreement against a *globally patched meaning* (`s.patched(e, m)` folded over all levels) with 28 coupled clauses dragged through 14 builders.

The replacement invariant is **strictly local** (mentions a variable and its direct write-children only—no global environment patching, no level folds):

Write `cell(l)` for level `l`'s runtime `Cell`, `val(l)` for what `cell(l)` reads through `m.heap`, and `d(l)` for level `l`'s value in the pure meaning `Env`.

1. **Agreement (split cleanly by `Plain` vs `Refer`):**
   - **If `cell(l) = Plain(v)`:** **`v = d(l)` (exact equality, zero holes).** Every `run.hthr` operation on a `Plain` cell mirrors the pure meaning identically, and `uni` guarantees a `Plain` parent never has a `Refer` write-child. No `cfit`, no copy-chain `Sync`, no copy-chain patching.
   - **If `cell(l) = Refer(r)`:**
     - If `l` is a **read-view**: **`val(l) = d(l)` (exact equality).** Read-views cannot be mutated, and the licence blocks writes overlapping any entry in `s.ents(l)`.
     - If `l` is a **write-view**: **`val(l) = puts(direct_write_children(l), val(l), d(l))`** — `val(l)` and `d(l)` agree everywhere outside the places of `l`'s direct live write-children.
     - If `l` is a **holder (`KHold(o, _)`)**: **`val(l) = puts(unsynced_write_views(o), val(l), d(l))`** — matches `CSt::meets` even when `o1 = o2` is yielded across a `Join` while a live view of `o` survives (`branch`/`swapped`/`poke`).
   - *Helper library:* `puts` over pairwise-apart selection lists gets one small standalone lemma kit (`puts_perm`, `puts_remove`, `puts_get_apart`, `puts_put_member`) proved once.
2. **Sync (write-views only):**
   - A referring write-view `w` with `e.back = True` satisfies `get(e.at, d(e.par)) = d(w)`.
   - At `Back(p, w)`, `s.read_var(w)` already guarantees `w` has **no live write-children**, so `Agreement(w)` gives `val(w) = d(w)` directly without induction over levels.
3. **Cell location (`CellLives`):**
   - Holder of object `o`: `cell(l)` is `root(o)` (with `own = True` iff `AcOwn` and referring).
   - Write-view (`s.ents(l) = [e]`): `cell(l)` is `narrow(cell(e.par), e.at)` (or `Plain` iff `cell(e.par)` is `Plain`).
   - Read-view (possibly multi-entry after `Join`): **`∃ e ∈ s.ents(l)`** such that `cell(l)` is `narrow(root(e.obj), e.reg)` (or `Plain` if `e.par` was `Plain`). Using `∃` handles `Join`-merged read views whose non-taken arm entries are static over-approximations.
4. **Footprints apart (stated once):**
   - For any two live levels neither of which is an ancestor of the other and not a `(KHold(o, _), KView(obj=o))` pair (matching `CSt::meets`), if either may write (holder with `AcWrite`/`AcOwn`, or write-view), their realized runtime footprints are apart (`Ref::Apart`; a `Plain` cell's footprint is disjoint from every heap reference).
5. **Shape stability (stated once):**
   - A value's *shape* is its `Shape` code plus the length of every sequence in it. Every live block keeps its initial shape, and `d(l)` has the same shape as `val(l)`. Fit depends only on shape and index words, discharged by `RFits`.
6. **Heap & checker state well-formedness:**
   - `CSt::Wf` (purely syntactic, no machine), `Act` / `LentFrame` (lens equation against `h0`), heap growth/no-holes (`Bare`).

### Run stuck on meaning fallbacks (old §26.5)
Wherever the total meaning takes a junk fallback (`Dyn::words`, `Dyn::back`/`over_in`, `Dyn::at_in`, `Dyn::ix`, `REnv::get`/`ixs`, `Cell::pass_all`/`args`/`results`, `Kind::len`), the run is stuck. `check_sound`'s "not stuck" then discharges code agreement cleanly without `place` needing interim runtime code checks.

### 3.1 The proof (`check_sound`, M1.1 — done)

`theorem check_sound(tys): CheckSound(tys, checker::check(tys))` (`sound.hthr`) is proved with zero axioms
(`heather axioms check_sound --deny-axioms`). Its layers:

1. **The local invariant** `InvAt` (`sound_inv`) over a real-entry selector `real` (one dynamically
   active entry per view level, so a join's untaken-arm entries are static over-approximations), and
   per-statement steps `StmtStep` (`sound_stmt` … `sound_call`): `stmt_sound`. A step records which old
   levels keep their cells (`StepOk.keep`).
2. **Leaves:** `ret_sound`, `test_sound` (`sound_ret`), `jump_sound` (`sound_jump`).
3. **Static invariants of the verdict alone**, for both arms of a join, taken or not (`sound_static*`):
   `StaticOk` (wf, read entries written back, `ParamOwn`, `ParamTakeOwn`) and `ArmRel(s0, s)` (what a
   checked path leaves of the levels it started with, including write-back closure: a written view's
   parent is written by the next yield, `wrote_new_to_par`/`unbacked_to_par`; a view with a child is
   never killed unwritten, `par_kept_old/new`). `stmt_static`, `meet_static`, `body_static`.
4. **Meaning codes:** `CodedAll` (every level's meaning has its recorded code, live or not) through
   statements (`stmt_coded`) and joins (`coded_join`), so an arm's meaning yields its verdict's codes
   (`body_mean_coded`) and `Body::joined` is the taken arm's outputs (`joined_true`/`joined_false`).
5. **The join** (`sound_join*`): the invariant after the join is the taken arm's, read through the
   meet: old levels unwritten by the arm keep the cells and meaning from before the join; outputs are
   the taken arm's yielded levels; a kept entry is real where an alike taken-arm entry is; a read
   output's real entry is opened on the taken arm's nearest real ancestor the join keeps
   (`chosen_par`); minted ids map to the taken arm's objects (`obj_ref_join`). `join_cls` classifies
   the meet; `sound_join_objs`/`views`/`apart` prove the fields; `views_apart` walks real ancestor
   chains, which survive the meet because writes climb chains (write-back closure) and yielded or
   killed views are childless.
6. **The body** (`sound.hthr`): `body_sound` by induction on the body, carrying `InvAt`, `StaticOk`,
   `CodedAll`, argument stability with the writes before the enclosing joins (`ArgStable`, `AtomsFree`;
   an atom written forces the body to yield it written, `body_atom_leaf`), the meaning equation and
   the owed residuals, with a callback for the yield; then `check_sound`.

**Changes the proof forced (spec, checker, invariant):**
- `Value::ViewIs` (returned views are this call's, not an argument's); `Prog::Coded` covers every callee.
- `obj_live_role` counts only real view entries.
- Checker bugs #6–#13 (regressions in `oracle_tests.hthr`): #11 the same `Writing` view yielded twice;
  #12 a function body that yields (no results; `SafeAt` fails); #13 a view yielded with live children
  against a gone output (its child kept with its ancestry cut).
- `arg_stable` moved out of `InvAt` (false at an arm's start, `CSt::arm` resets `wrote`).
- `StepOk.keep`; `ParamTakeOwn` in `StaticOk`; `ArmRel`'s write-back and parent fields.

### 3.2 Placement (`placement_sound`, M1.2)

`theorem placement_sound(tys, strs, w, prim): PlacementSoundAll(tys, strs, w, prim)` (`placement_top.hthr`)
is proved with zero axioms, and `ownership_end_to_end` (`placement_sound.hthr`) instantiates
`placement_seam::end_to_end` with it and `check_sound`: a checked program that `place` answers and
`Program::lower` lowers meets `EndToEnd` at every site. `EndToEnd` is stated over the contract with
the out-of-room stop (§3.3): entered with its room by routine, the code returns the source
function's answer or stops spent. Its layers:

1. **The stage invariant** `StageRel` (`placement_seam`): the heap injected (every live image below
   the bytes level's block count), every variable's slots reading its value lowered at its code
   (`SlotIs`) where the cell is live or the slot a word (`slot_live`), the activation's stores
   writable, ids below the next, every cell below the heap's end (`CellsGood`; a cell may own its
   block and a death may kill it: a dead cell is inert, level 2 stuck reading or handing it on), the
   heap no shorter than at the activation's start, the arguments live and older than the activation
   (`ArgsOld`), every owner's block the activation's own (`OwnersNew`), every slot reading its code's
   count of ids (`EnvFits`, so a yield copies a dead cell's slot like any other). A step concludes
   `StepTo`: the relation at the next environment, the locals below the next id (`Locals::Agree`),
   every block older than the activation still live (`Stays`), and `HeapEvolves` (a block live after
   was live before or is past the heap's end before; the injection kept on blocks live before and
   after; every value read before and still live reads at the same code and lowers alike: stores keep
   lengths and codes under `Strs::Laid`, `evolves_store`). A statement either steps or halts whatever
   follows (`Halts`). A call's `AnswerRel` adds that every block it made and left live is writable
   (`made`) and that it killed nothing live before it (`stays`), so a caller's invariant survives.
2. **The stages**, one per form `place` emits: `stage_lit`, `stage_death` (`placement_stages`); the walk
   (`placement_walk`: a variable's slot against its cell, an atom's word its index, a place's code to
   the reference level 2 locates, a load reading the index); `stage_op`/`read`/`len`/`view`/`take`
   (`placement_leaves`); `stage_write`/`back` (`placement_store`); `stage_call` (`placement_call`, under
   `CallsLower`, the fuel induction's hypothesis); `stage_test`/`ret`/`jump` (`placement_leave`: a
   path's end is its copies). `stages_of` bundles them (`placement_stages_all`).
3. **The body** (`placement_body`, statement in `placement_body_defs`): `body_sim_ok` by induction on
   `place_go`'s fuel. Level 2's `yld` continuations are `place_go`'s frames (`FramesRel`): a copied
   join's `rest` runs in the arm where it yields; a shared join's arms end at its outputs
   (`YieldEnd`) and its `rest` runs once after. A path ends at a `Ret` (`RetEnd`), a `Jump`
   (`JumpEnd`) or a shared join's outputs.
4. **Routines** (`placement_routine`): `routine_sound` at the run's own calls; a straight routine is its
   body's `RetEnd`; a loop, by induction on level 2's calls fuel, joins passes by `JumpEnd`s
   (`loop_later(Succ k) = loop_run(k)`).
5. **The program** (`placement_top`): strong induction on the fuel; `CallsLower` at every fuel below
   from the bytes level's monotonicity (`run_settled`); level 2 never exits and goes only at its start
   world; the bytes run's history extends its start.

`theorem place_complete(tys, strs, prim): PlaceComplete(tys, strs, prim)` (`place_complete.hthr`) is
proved with zero axioms, in two halves: a code check in the checker's shape (`cc_go`, what follows a
join checked once at the codes its arms yield) together with the fragment places every body
(`pc_go`, by induction on the fragment's fuel; `place_go`'s frames carry the codes each join expects,
and a slot's ids have the kinds its code lays out, `SlotOk`, so every copy pairs like with like; the
fuel `body_size² + 1` suffices); and the checker's pass implies the code check (`pc_check_func`,
relating the checker state's codes by level through every statement, `CSt::meet` and `Body::verdict`).
So every interim F4 comparison in `place` succeeds on a checked program. The fragment still asks two
code-only things the checker likely implies but that are not proved from it: an index is a word
variable or literal, and a `Back`'s variable exists.

**What the proof found** (regressions in `placement_tests.hthr`, `run_tests.hthr`):
- P1 (run): a callee was given an `Act` from its own arguments, so a block lent to read could be
  written below it. A call or jump lends to change only what the caller may change (`Cell::lend_all`;
  `check_sound` discharges it from `CallArgs.lent_may`).
- P2 (`place`): a taken object, viewed, killed, the view returned: a dead reference answered. `place`
  takes an object only lent (`Param::placed`), as the fragment does; no cell then owns a reference.
- P3 (`place`): a call past the program's functions (level 2 runs the empty function, the bytes level
  has no routine): refused (`prim_or_past`).
- P6 (`place`): a loop keeping its answer in its parameters answered them as the pass entered, not as
  its `Ret` left them (a word parameter written whole is rebound): `Leave::ret` takes them as found.
- P7 (`place`): an index into elements wider than a byte was shifted by an id number (`ShiftLeft`'s
  count is a literal): every such access was wrong.
- Seam statements made true: P4 the top function not a primitive; P5 a live cell's value lowers
  (`SlotIs`); G2 arguments' selections fit (`ArgsFit`, `Lendable.live`'s form); G3 the routine stated at
  the run's own calls; G5 a shared join's fixed outputs apart from the slots that yield to them
  (`SharesOk`); G4 `StageCall` matched with a module-qualified constructor pattern, which silently
  matches nothing (`issues/qualified-constructor-pattern-never-matches.md`).
- C1 (`PlaceComplete`): a checked loop answering a view it made is refused by `place` (its state's
  answers start at zero); the fragment leaves it out (`Func::loop_state_words`).
- C2 (`PlaceComplete`): a view of a word is checked, but `place` gives a view a sequence's slots
  (reference and length) or a record's (its reference at the narrowed offset, the record's layout
  being fixed); the fragment asks a view's target be a sequence or a record. A record view was placed
  as one reference slot (`issues/ownership-place-record-views.md`); a word view has no slot.
- C3 (`PlaceComplete`): a window's code need not be laid out (`Shape::steps_ok` follows it anyway), so
  a field of a window is checked but has no layout to walk; the fragment follows codes as `place` does
  (`CEnv::walk`, equal to `steps_ok` where both answer), and `Write`/`Back` need their place's target.
- C4 (`PlaceComplete`): `check` answers a primitive from its signature alone while `place` places every
  body; `PlaceComplete` asks that no function of the program is a primitive.
- F4 stays: `place`'s interim code comparisons cannot be retired by `check_sound`, since
  `PlacementSound` holds of every placed program, checked or not, and the run is not stuck at a code
  mismatch (§3, "Run stuck on meaning fallbacks", is not implemented).

### 3.3 Out of room (M1.3, `issues/bytes-level-out-of-room.md`)

The contract has one resource stop (the chronicle's §17.9 design, §17.10 as built). The meaning does
not learn of room. `Site::Tracks` is entered with `rooms(f) <= i`, a table by routine alone
(`routine_rooms`), and at every fuel the code performs what the meaning reaches or escapes
`Site::OutOfRoom`: the run's room by depth (`stop_rooms`) is not there, and the code exits with the
reserved status 139 (`Site::SpentAt`) in a world whose history is a prefix of one the meaning reaches.
`Site::TracksAt` (no escape where `room(f, peak(n, …)) <= i`) is its corollary (`Site::tracks_at`).

- **Guards**: a call whose callee can reach the caller (one strongly connected component of the call
  graph, `program_guards`) tests `24 + rooms(g)` against the room left above the floor before its
  CALL (`SUB RSP,RBP; CMP RSP,need; JB stop; ADD RSP,RBP`) and jumps to the stop otherwise. The floor
  is RBP (the model has no data-word load). A program with no cycle has no guard and lowers to the
  bytes it lowered to before.
- **The start** (`bytes_level_start`): `Program::lower_started` puts the start code after the
  program (RBP from the stack pointer and the compiled budget, CALL the entry, exit with its answer)
  and refuses statically where `rooms(entry) + 8` exceeds the budget; `Site::StartRuns` is the
  process theorem from `Site::GivenStack`, the one premise about the system.
- **The lowering's theorem**: `lower_program_tracks` (`LowerProgramSpends`), with
  `lower_program_tracks_at` the corollary; `placement_seam::EndToEnd` carries the stop.
- **Gate**: `scripts/bytes-level-compare --gates --deep --start 4096:10 --start 200:10 --start 16:10
  rsum`: `rsum(10)` exits 55 within its budget, stops spent (139) at 200 bytes, and is refused
  statically at 16 (it needs 120). `--deep` is a probe translation (FunctionIR's levels erased).

### 3.4 Linux I/O: world statements (`io.hthr`)

An `owned fn` reads standard input and writes standard output through `io::read`, `io::write` and
`io::exit` (lib/lang/ownership/io.hthr), each a **world statement** `Stmt::Sys(SysOp)` of the IR
(`SRead(fd, buf, n)`, `SWrite(fd, buf, n)`, `SExit(status)`; its one value the answer word):

- **Surface.** `io::read(&mut w, fd, &mut buf, n)`, `io::write(&mut w, fd, buf, n)`,
  `io::exit(&mut w, status)`, every word a `u64` and the buffer a `List<u8>`. The world `w: &mut
  io::World` is a capability threaded through each call, so two equal calls are two terms and an
  unused answer is not dropped (the reflector sees `let`s substituted,
  `issues/owned-reflector-let-sharing.md`); it reflects each call once, keyed by its text. `World` is
  `linux_world`'s `Io`, so `io::read` and `io::write` mean the call put to a world (a test runs an
  `owned fn` on `Io::of(World::piped(..))` and reads `Io::sent`). The reflector checks the world as
  an exclusive loan like any written parameter, then erases it from the published program
  (`erase_world` in owned.hthr: its parameters, the arguments and holders that pass it, their
  write-backs), so a compiled function passes it in no register or stack word. A count is tested with a `Bool` (`k.eq_bit(0)`): an `if` on
  a proposition sees the call's pure answer, which the reflector refuses
  (`issues/owned-io-if-prop-sees-pure-answer.md`).
- **Checking.** A read's buffer is an exclusive loan (written), a write's a shared one (read);
  `SysOp::verdict` and `sys_sound` (sound_call.hthr) carry it through `check_sound`, still axiom-free.
- **Meaning.** The pure meaning gives a world statement the word zero, and level 2 (run.hthr) stops
  at one (`Going(m.io)`), so `SafeAt` never sees the I/O; measured functions refuse world statements,
  while an `owned fn`'s program measures nothing, so every function of it may do I/O.
- **Placement.** placement.hthr places a world statement as the bytes level's `SysCall::Read` /
  `SysCall::Write` / `Exit`, the count cut to the buffer's length first (`UnsignedLessThan` and a
  `Branch`), so every window lies in its buffer; `placement_sound` and `ownership_end_to_end` stay
  axiom-free. `place_complete`'s fragment leaves world statements out (`place_why` fault 12 where a
  word is not a `u64` or the buffer not bytes). The register planner keeps values that cross a system
  call out of the registers it touches and its spares (R8–R10).
- **What is proved.** The bytes level runs a world statement against an `Io`; nothing ties
  `io::read`'s pure body to the compiled program's I/O (`issues/owned-io-level2-world.md`). A
  compiled I/O program's guarantee is its `compile-owned` certificate
  (docs/native/owned-native-cli.md §6), staged a routine and a part at a time so the looping
  filters certify too (§2 there).
- **Programs.** examples/owned-native/filters.hthr (`echo_once`, `cat`, `untab`, `wc_c`), run as ELFs on
  real pipes by crates/cli/tests/native_owned.rs, and lib/_tests/lang/ownership/io_tests.hthr (the
  same at the bytes level against `World::piped`). Not yet: a `&mut` helper called once per use of its result
  (`issues/owned-callees-not-in-program.md`),
  a loop inside another's pass that reads outer words after it (`issues/owned-nested-loop-pass-words.md`), allocation (`issues/owned-io-fresh-buffers.md`) and
  `argc`/`argv` (`issues/owned-io-argv.md`). Reflector limits met on the way:
  `issues/owned-conditional-write-then-use.md`, `issues/owned-steps-loop-captures.md`.

---

## 4. Process Guardrails (Anti-Spiral Rules)

Lessons enforced after the 12-session `sound.hthr` bloat:

1. **Oracle before proof (hard gate):** Do not prove `check_sound` over an invariant or checker until an executable oracle (`lib/lang/ownership/oracle.hthr` + enumerator) evaluates **both `SafeAt` and every clause of the local invariant at every step** across enumerated small programs (including `Call`, `Join`, `Jump`, `Back`, `Len`, `Death`, `Take`) and catches all historical defect mutants.
2. **Hard complexity budget:** If the restated `check_sound` proof exceeds ~3–4k lines before covering `Call`, `Join`, and `Jump`, **stop and re-examine the invariant** rather than accreting clauses.
3. **Test the surface early (`compilation-vision.md` Principle 4):** Wire Milestone B (the §27 surface + reflector) onto 2–3 real programs as soon as the oracle is clean, rather than polishing 20k lines of proofs over an IR no user program has touched.
4. **Keep branches & docs bounded:** Retire superseded experiments immediately; update this spec in place rather than appending multi-thousand-line session transcripts.

---

## 5. Active Modules & Milestones

### Current ownership modules (`lib/lang/ownership/`)
- Core interfaces & semantics: `atom.hthr`, `steps.hthr`, `shape.hthr`, `sequences.hthr`, `body.hthr`, `level2.hthr`, `run.hthr`, `checker.hthr`, `verdict.hthr`
- Placement to bytes level: `placement.hthr`, `placement_inject.hthr`, `placement_laid.hthr`, `placement_seam.hthr` (statements)
- Placement soundness (§3.2): `placement_stages` (kit, Lit, Death), `placement_walk`, `placement_leaves`, `placement_store_shape`, `placement_store`, `placement_call`, `placement_leave`, `placement_stages_all` (stages); `placement_body_defs`, `placement_body` (the body); `placement_routine`, `placement_top` (`placement_sound`); `placement_sound` (`ownership_end_to_end`); `place_complete` (`PlaceComplete`)
- Soundness proof (§3.1): `sound_lens`, `sound_inv`, `sound_stmt`, `sound_take`, `sound_view`, `sound_write`, `sound_back`, `sound_call_prep`, `sound_call_spec`, `sound_call_post`, `sound_call` (statements); `sound_defs`, `sound_vd`, `sound_ret`, `sound_jump`, `sound_meet`, `sound_mean`, `sound_coded`, `sound_coded_body`, `sound_mean_body`; `sound_static`, `sound_static_stmt`, `sound_static_rel`, `sound_static_meet`, `sound_static_body`; `sound_join_defs`, `sound_join_cls`, `sound_join_objs`, `sound_join_views`, `sound_join_apart`, `sound_join`; `sound` (`body_sound`, `check_sound`)
- Verification oracle: `oracle.hthr` (deciders for `SafeAt`, `Owes::Due`, and step-by-step refined §3 local invariant)
- Surface reflector: `owned.hthr` (`owned fn` prefix generator: reflects §27 Heather functions with dynamically synthesized `TypeDesc` schemas into `body::Func`, checks with `checker.hthr`, and publishes `<name>::schema`, `<name>::ir`, `<name>::checked`, and `<name>::placed`)

### Milestones
- **M0 — Executable Oracle & Checker Hardening (done):** Built `oracle.hthr` + fast enumerator, calibrated 10/10 on historical §23 mutants, found and fixed 5 `Join` soundness bugs in `checker.hthr`, and verified 0 `SafeAt` / 0 local-invariant failures across 1.26M due-passing runs.
- **M1 — End-to-end First Fragment (words, flat records, sequences of words; no allocation, no holes):**
  1. **Done (M1.1):** `check_sound` over the §3 local invariant, zero axioms (§3.1).
  2. **Done (M1.2):** `placement_sound` and `ownership_end_to_end`, zero axioms; `place_complete` (`PlaceComplete` on the narrowed fragment), zero axioms (§3.2).
  3. **Done:** the out-of-room stop (§3.3).
  4. **Done (2026-12-06):** the bytes level's loop exits: a pass ends per arm in
     `Again(next)` (go on, fuel spent at the back edge) or `Leave(done)`, a
     source `Jump` is an `Again` leaf and a `Ret` inside the loop a `Leave`
     leaf, so no flag word and no shadow exit words; lowered as forward `Jcc`s
     plus one back jump per continuing arm, re-proved zero-axiom
     (`issues/bytes-level-loop-exits.md`). Next: the same leaf at a join
     (`issues/bytes-level-join-leaves.md`).
- **M2 — Usable Surface (§2) (in progress):**
  - **Done:** §27 parameter modes (`x: T` read, `move x: T`, `x: &mut T`, `mut x: T`), call-site `move` / `copy`, compositional slicing (`xs[lo..hi]`, `xs[lo..][..len]`), single returned views (`→ &{…} T`, `→ &T`) + `tactic::return_view`, and `owned fn` prefix generator ([owned.hthr](file:///home/minus/Kairos/Code/heather-ownership/lib/lang/ownership/owned.hthr)) with dynamic per-function `TypeDesc` schema synthesis (arbitrary `List<T>` and user `record`s), cross-function `Stmt::Call` + `&mut` write-backs, `Origin::OView`, and `decreases` tail-recursive loops (`Body::Jump`) + non-tail recursion (`Stmt::Call(0, ...)`). Three real §27 looping/recursive functions (`count_newlines_loop`, `copy_span` over `&mut List<u8>`, and `sum_down`) run end-to-end by `refl` through `owned fn` → `checker.hthr` → `placement.hthr` → live `bytes_level::run` execution → `Program::lower` to `x86_64_asm::Prog` ([surface_tests.hthr](file:///home/minus/Kairos/Code/heather-ownership/lib/_tests/lang/ownership/surface_tests.hthr)).
  - **IR/placement friction observed on real programs:** `placement.hthr` now lowers `PMul` (`*`) as FunctionIR's `Apply(Mul, …)` and the bytes level has an automatic register planner (`bytes_level_plan.hthr`, `Program::plan` / `lower_planned`); `List::nth`/`update` take `Nat` so byte-buffer loops unwrap `BitVec::toNat` to preserve `WBits(64)` indices.
  - **Done (2026-12-02):** imperative loops reflected as functions of the program (`<name>::program`): `while`, counted `for i in lo..hi`, and `for x in xs` over a read-lent list (its loop takes an added index word, reads `xs[i]`, tests `i < xs.len()`); `break`/`continue` in each (a `break` answers the state as it stands); tests of several comparisons (`&&`, `||`, `!`, a `Bool` helper read through its definition) as nested `Join`s; a repeated element read reflected once ([owned_surface_loops_tests.hthr](../../lib/_tests/lang/ownership/owned_surface_loops_tests.hthr)).
  - **Done (2026-12-03):** word operations beyond `+ - *`: `&`, `|`, `bxor`, `complement`, `<<`/`>>` and `rotr`/`rotl` by a constant amount (`Prim`'s `PAnd`, `POr`, `PXor`, `PShl(k)`, `PShr(k)`, `PRotr(k)`), placed on 64-bit views and settled to a narrow width, a rotation as its shift pair and an or; SHA-256's Ch/Maj/Σ/σ and message schedule and masking byte scanners are `owned fn`s (`lib/_tests/lang/ownership/owned_bits_tests.hthr`, `issues/ownership-bitwise-shift-prims.md`).
  - **Done (2026-12-06):** `<<`/`>>` by a variable amount, `x << k.toNat()` with `k` a word of `x`'s width (`PShlBy`, `PShrBy`): Heather's `shift_left`/`shift_right` by the count's value, zero from the width up, placed as FunctionIR's `ShlBy`/`ShrBy` (`SHL`/`SHR r, CL` and the row's fix-up for counts past 63); SwissTable's control byte write is two of them, 100 bytes where its constant-shift mux was 260 (`lib/_tests/lang/ownership/owned_shift_by_tests.hthr`, `examples/owned-native/shifts.hthr`, `issues/ownership-variable-shift-amount.md`).
  - **Done (2026-12-05):** flat enums as `u64` tags (a constructor's position) and a multi-arm `match` on one as a chain of `==` tests (`_` arms merged into the default); a `List<R>` / `&mut List<R>` of a record whose fields share one word width packed as `R`'s words end to end, read and written through `stride * i + f` under an `i < len / stride` guard, all in the reflector over the existing word-list placement, so zero axioms ([owned_enum_packed_tests.hthr](../../lib/_tests/lang/ownership/owned_enum_packed_tests.hthr), `examples/owned-native/records.hthr`; follow-ups in `issues/owned-packed-records-followups.md`).
  - **Next:** a `return` from inside a loop, named dependent return tuples (`issues/named-dependent-return-tuples.md`), solver-default obligations, readable refusal messages, and unifying `TypeDesc`/`Struct` with `Layout`/`Part`.
- **M3 — Full Shift:** Objects with holes (stored borrows / nested containers), `Fresh` + allocator + reclamation bounds, optimizer on bytes level, port customers (`arena`, `word_map`, lexer, SHA-256) and retire old pipelines.
