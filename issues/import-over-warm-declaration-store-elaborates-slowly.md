---
title: "Every edit to a file that uses an imported generated model re-elaborates the model, at five times its cold cost"
status: open
labels: [performance,cache,elaboration,instances]
area: infrastructure
created: 2026-12-16
updated: 2026-12-17
---

Found 2026-12-16 while bumping the generated ISA models
([[hol-generated-isa-models]]). A file that imports
`vendor/sequent-isa/x86isa.hthr` and uses its decoder or step function
elaborates the model again on its first check and after every edit, and
that elaboration costs five to seven times what checking the model cold
does: about two and a half minutes per check where the model alone takes
half a minute. Under the checkout's default rail (`dev`, 120 CPU-s) the
check never finishes, and a stopped run leaves the next one no better off:
three runs in a row stopped at the rail.

This is the working loop the bridge to the generated model will have
([[x86-execute-rule-against-generated-step]]): a lemma file that imports
`x86isa`, edited and checked again.

## To reproduce

An importer that uses the model (the replay harness's first definitions):

```
import logic; import nat; import bitvec; import pair; import list; import option;
import hol_prelude; import x86isa;

def ReplayState: Type = SqX86Machine<(BitVec(3) → BitVec(80)), (BitVec(4) → BitVec(64)), (BitVec(64) → BitVec(8)), (BitVec(64) → SqPerm), (BitVec(4) → BitVec(128))>;
fn step_once(cpu: SqX86Cpu, u: SqEflags, s: ReplayState) → Pair<Nat, ReplayState> {
    (match sq_step_(cpu, u, s) { SqNext(t) => Pair(0, t), SqFault(kind) => Pair(1, s) }: Pair<Nat, ReplayState>)
}
```

Over an empty `HEATHER_CACHE_DIR`, with
`L="-L lib -L scripts/hol-import/heather -L vendor/sequent-isa"`:

    heather check vendor/sequent-isa/x86isa.hthr --limits dev,cpu=900 $L --cache    # ok, about half a minute
    heather check user.hthr --limits dev $L --cache                                 # error[rail/cpu] in x86isa::sq_decode_vex_moves_0f
    heather check user.hthr --limits dev $L --cache                                 # error[rail/cpu] again, and again

With `--limits dev,cpu=900` the second command succeeds after about five
times the first one's time, and every later check of `user.hthr` is
instant (`1 semantic module replayed`) **as long as `user.hthr` does not
change**. Any edit to it, one appended theorem, and the next check pays
the whole cost again: about two and a half minutes each time, measured on
four successive edits, inside the checkout as well as outside it, with and
without `--accept-stale-images` (`0 semantic modules replayed, 1067
declarations replayed after an edit`; `--trace relocation` prints
nothing). So this is not a first-run cost. It is the cost of every
iteration on a proof against the generated model.

The proofs themselves are not the cost. In the same file, `sq_decode` of
the bytes `48 01 d8` equal to `SqBinopC(SqADD, SqS64, SqRmReg(0),
SqRmReg(3))` at length 3, and `sq_execute_with` of that instruction on a
symbolic state, processor record and flag oracle equal to one unfolding of
the executor's arm, both check by `refl` in a few milliseconds each.

## What was measured

All on one machine, one release binary (built at `1b52f37`), `--timings` run rows.

| Run | Verdict line | `decl_body_ns` | `unify_calls` | `conclusion_clashes` | `syntax_eq_nodes` |
|---|---|---|---|---|---|
| `x86isa.hthr` itself, empty store | 8,353 kernel-checked | 18 s | 36,668 | 241 | 77 M |
| `user.hthr`, empty store | 8,357 kernel-checked, 605 accepted | 18 s | 36,454 | 243 | 77 M |
| `x86isa.hthr`, then `user.hthr` | 32 kernel-checked, 5,549 accepted | 126 s to 180 s | 836,835 | 721,488 | 325 M |
| `x86isa.hthr`, then `x86isa.hthr` under another spelling of `-L` | 6,120 accepted, 2,086 replayed after an edit | under 1 s | 1,575 | 0 | 2 M |

So:

- It is not the import alone: over an empty store the importer costs what
  the module costs.
- It is not the spelling of the search path: a second direct check under
  another spelling replays in seconds.
- It is not kernel work, which the declaration store saves as intended
  (`kernel_gate_ns` falls from 2.2 s to 0.3 s).
- It is elaboration doing more: twenty times the unifier calls, and
  instance resolution reporting three thousand times the conclusion
  clashes. The slow run also pushes fewer generated definitions
  (`gendefs_pushed` 15 to 2,973 against 3,599), so one guess is that
  generated instances (`generate decidable_eq(…)` for the model's 61
  inductives) arrive from the store without the index entry a fresh
  elaboration gives them, and every resolution over those types then
  scans. Not confirmed.
- A module that imports `x86isa` and uses nothing from it checks in a
  fraction of a second in the same state, and so does an edited module
  that imports only the prelude (`17 declarations replayed after an
  edit`), so the cost is in what the importer's use pulls in: imports are
  loaded by need, and `sq_step_` or `sq_decode` needs nearly the whole
  model.

## Wanted

- Find which of the two it is: resolution scanning (an index not rebuilt
  for declarations taken from the store), or the same bodies elaborated
  more than once.
- Whatever the cause, a run stopped at the rail should leave something
  behind, or the next run repeats it.
- An edited importer should get the imported module from its image, as an
  importer of a `lib/` module does.

## Workaround

Leave the store out. A check of the importer without `--cache`, or with
`HEATHER_CACHE_DIR` pointing at an empty directory, elaborates the model
at its cold cost and finishes inside the default rail: half a minute per
edit where the warm store takes two and a half and stops at the rail
(measured again on a second importer, a 191-arm `match` over the
instruction type and a decode loop: 30 s without `--cache`, 30 s over an
empty store). So for a file under edit that uses the model, the
declaration store is at present worse than no cache at all. Files that
only use such an importer's own definitions are not affected once it has
an image: the hardware replay's files import the model and its harness
and evaluate in seconds each.

Not the same as [[warm-path-rewalks-unchanged-declarations]] (hashing
unchanged declarations on a warm run) or [[module-image-rejected-on-replay]]
(no image is refused here; none is tried: `0 semantic modules replayed`).

## Log

- 2026-12-17: A second place this is paid, 2026-12-17: the theorems stated over the generated x86-64 model (`isa/x86_64/`, [[isa-model-platform-assumption]]). Seven files import `x86isa`; `scripts/hol-import/run check` checks them without `--cache` because of this issue, and one `heather check` given all of them elaborates the model once per file, so the tier's time is the model's elaboration times the number of files while the proofs are seconds in all. It is also one of the two reasons that layer is staged outside `lib/`: the library sweep would pay the same per module.
