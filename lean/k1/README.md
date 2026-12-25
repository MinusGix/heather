# K1 in Lean 4

Run these commands here with Lean 4.19.0 and Bash. All 67 modules
use only Lean and Std. The audit lists all 1,745 explicitly named public theorems.

```sh
lake clean && lake build
{ echo 'import K1.Finite'
  echo 'import K1.Generated'
  echo 'import K1.Nominal'
  echo 'import K1.Write'
  echo 'import K1.GpdSlot'
  echo 'import K1.GpdNat'
  echo 'import K1.RawConv'
  echo 'import K1.RawEntry'
  echo 'import K1.RawTrace'
  echo 'import K1.GpdRawTest'
  echo 'import K1.GpdRawSound'
  echo 'import K1.GpdRawUniv'
  echo 'import K1.GpdRawUnivSound'
  echo 'import K1.GpdRawUnivConv'
  echo 'import K1.GpdRawTransport'
  echo 'import K1.GpdRawData'
  echo 'import K1.GpdRawInterp'
  echo 'import K1.GpdRawCoherence'
  echo 'import K1.GpdRawMain'
  echo 'import K1.GpdRawOpen'
  echo 'import K1.GpdRawRelease'
  awk '/^namespace / {ns=ns $2 "."}
       /^end / {sub($2 "\\.$","",ns)}
       /^theorem / {sub(/\.\{.*/, "", $2); n=ns $2; sub(/.*_root_\./, "", n); print "#print axioms " n}' \
    K1/{Level,Syntax,Typing,Conv,Sets,Model,Nominal,Declare,Generated,Telescope,Family,Block,Values,Recursor,Admit,Structures,Records,Corec,Signatures,Natural,Once,Finite,Rename,Thin,Count,Word,Machine,Grow,Checker,Accept,Read,Write,Gpd,GpdBase,GpdInterp,GpdFull,GpdSpine,GpdReject,GpdInvariant,GpdSlot,GpdNat,Raw,RawSubst,RawSound,RawElim,RawObserve,RawConv,RawEntry,RawTrace,GpdRaw,GpdRawTest,GpdRawSound,GpdRawUniv,GpdRawUnivSound,GpdRawUnivConv,GpdRawTransport,GpdRawData,GpdRawInterp,GpdRawCoherence,GpdRawMain,RawOpen,RawOpenSound,RawOpenElim,RawOpenObserve,RawOpenConv,GpdRawOpen,GpdRawRelease}.lean
} | lake env lean --stdin
```

The following additional check collects dependencies of every declaration
in each imported K1 module, including private helpers and definitions.
It rejects `sorryAx` everywhere and choice in Gpd*, Raw* and Nominal.
A second pass checks the axiom list for kernel-safe declarations.
This omits unsafe compiler output such as lifted lambdas from the roots
of the second pass only.

```sh
lake env lean --stdin <<'EOF'
import Lean
import K1.GpdRawTest
import K1.GpdRawSound
import K1.GpdRawUniv
import K1.GpdRawUnivSound
import K1.GpdRawUnivConv
import K1.GpdRawTransport
import K1.GpdRawData
import K1.GpdRawInterp
import K1.GpdRawCoherence
import K1.GpdRawMain
import K1.GpdRawOpen
import K1.GpdRawRelease
import K1.Write
import K1.Generated
import K1.Finite
open Lean
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  for (name, data) in env.header.moduleNames.zip env.header.moduleData do
    let n := name.toString
    if n.startsWith "K1." then
      let (_, s) := ((data.constNames.forM CollectAxioms.collect).run env).run {}
      logInfo m!"{name} {data.constNames.size} choice={s.axioms.contains `Classical.choice} sorry={s.axioms.contains `sorryAx}"
      let safe := data.constNames.filter fun c => !(env.find? c).any (·.isUnsafe)
      let (_, deps) := ((safe.forM CollectAxioms.collect).run env).run {}
      for ax in deps.axioms do
        unless [`propext, `Quot.sound, `Classical.choice].contains ax do
          throwError "unexpected axiom {ax} in {n}"
      let restricted := n.startsWith "K1.Gpd" || n.startsWith "K1.Raw" || n == "K1.Nominal"
      if (restricted && s.axioms.contains `Classical.choice) || s.axioms.contains `sorryAx then
        throwError "unexpected dependency in {n}"
EOF
```

## Proof status

**Raw consistency is proved. Full raw ¬K and ¬UIP remain open.** For signatures without globals,
[excluding three remaining transitions to closed Nat](#using-raw-soundness-at-the-transition) would prove
both ¬K and ¬UIP. Each transition alone is equivalent to the full
obligation. The [positive lambda exit](#a-counterexample-to-lambda-exclusion)
is provable. A [restricted first projection](#a-restricted-first-projection)
remains equivalent to Crossing. A restricted exit or a trace to Nat → Nat
would yield a
[restricted construction of a raw K realizer](#reconstructing-a-term-from-a-route).
The reduction needs no normalization assumption.
The [groupoid interpretation of raw realizers](#groupoids-of-raw-realizers)
reduces both closed refutations to preservation of parallel arrows over free types.
[Open weak-head normalization](#open-weak-head-normalization) further gives
a necessary and sufficient test in the single three-slot loop context.
[Open conversion](#open-conversion) rules out a change from reflexivity
and shows that every candidate must reduce to a frozen J.
[The final J contraction](#the-final-j-contraction) isolates a single
remaining condition along the computation after erasing the loop.
[Consecutive root releases](#consecutive-root-releases) cannot finish
that computation on their own.
[Descent through forcing frames](#descent-through-forcing-frames) reduces
the conditional exclusion to a minimal tested term satisfying `Critical`.
It rules out every outer Nat elimination, both pair projection redexes
and binder applications of matching lambdas. For a frozen term, the
immediate input must lose its required typing on release.
The theorem `noLoopRoute` excludes mixed sequences of slot releases,
beta steps, neutral spines and Nat iterations that retain the required
observation. `Demand.reject` transfers tests through dependent projections
under local coverage hypotheses. `exclude_of_demand_gaps` follows the
test from the outer frame and allows a smaller branch to use a new
typed spine. `exclude_of_forcing_gaps` follows ordinary contractions
as well and isolates failed computations and stopping points in
reconstruction. The JQ refinement transfers tests along common reducts,
handles simultaneous J releases and classifies the raw binders exposed
at a reconstruction stop. JT tracks which variable the probe reads
and transfers tests across changes to parts of the type it ignores.
JY rules out a failed branch test for every variable-headed J path.
It restricts computed neutral indices and lets reconstruction use
independent witnesses at exposed binder components.
JZ fixes one direct body type for all beta arguments, identifies the
three computations in a fresh annotation and allows reconstruction
through multiple binders without typed intermediate components.
KJ rules out failed returns below any application frame and separates
the source and target classes of a failed J test even for nonquiet
targets. KK classifies failed J tests at identity point types and
checks the cost of a rebuilt beta spine after all applications and
projections. KO permits typed replacements through J and ordinary
applications, including for mismatched annotations, and counts uses
through all binders. KQ follows open and erased computations through
the remaining projections. A failed second projection must expose a
pair, and a fresh function step must lead to a lambda. Reconstruction
can still stop at a frontier.
KW also descends by erased computation time. This removes the size
bound on shorter runs and bypasses the frontier. KX eliminates Nat
from the five KW cases by normalizing the erased target and proving
that the replacement cannot increase the remaining time. KY proves weakening for the bare signature and uses it
to subsume fresh application under ordinary application. LB rules out
release of the second projection's input at a shortest run. LC proves
substitution for directly typed arguments, excludes beta reductions
that recover the required input type, and tests the J path on its own
clock. Wave 12 follows the decoded type through ordinary evaluation.
At a shortest tested run, a computed pair or lambda requires a
specific failure of beta substitution. Frozen functions and J paths also admit a typed inner
J whose path computes to the loop slot. All three cases remain open.
A separate [unbounded raw interpretation](#unbounded-raw-interpretation)
excludes closed terms of Empty in every signature without globals.

All 1,745 public theorems are checked without admitted proofs or project axioms.
The Lean 4.19.0 audit gives these exact dependency sets.

| Axioms | All public theorems | K1.Gpd | K1.Gpd.Univ | K1.Raw | K1.RawOpen | K1.GpdRaw | K1.Nominal |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| None | 66 | 37 | 6 | 0 | 0 | 4 | 4 |
| `Quot.sound` | 25 | 21 | 5 | 1 | 1 | 0 | 0 |
| `propext` | 35 | 3 | 2 | 0 | 0 | 5 | 0 |
| `propext`, `Quot.sound` | 1,348 | 234 | 13 | 136 | 89 | 584 | 19 |
| `propext`, `Classical.choice` | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Classical.choice`, `Quot.sound` | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `propext`, `Classical.choice`, `Quot.sound` | 269 | 0 | 0 | 0 | 0 | 0 | 0 |
| Total | 1,745 | 295 | 26 | 137 | 90 | 593 | 23 |

On 2026-12-24 the consistency proof got [data types](#data-types), in ten new modules, and three more
connect it with [what the kernel checks](#one-check-for-all-levels). A [checker that runs](#a-checker-that-runs) replaced
the one for the core rules. Both audits above
passed with Lean 4.19.0, over 17,979 declarations in 65 modules. `K1.Sets`, `K1.Model`, `K1.Rename`, `K1.Word`, `K1.Accept` and the new modules
of the consistency proof use choice. The 1,138 public theorems and 8,409 declarations in the 36 Gpd*, Raw* and Nominal modules don't.

Wave 12 adds 11 public GpdRaw theorems, including three previously
private helpers. All 11 use exactly `propext` and `Quot.sound`. The
Lean 4.19.0 build emitted zero warnings and zero errors. All 11,688
declarations in 45 modules passed the `sorryAx` check. The kernel-safe
audit found zero unexpected or project axioms. None of the 1,137 public
theorems or 8,394 declarations in the 36 Gpd*, Raw* and Nominal modules
depends on `Classical.choice`. Only Sets and Model use choice.

The 1,237-theorem LC audit added 12 public GpdRaw theorems, each using exactly
`propext` and `Quot.sound`. The clean Lean 4.19.0 build emitted zero
warnings and zero errors. All 11,599 declarations in 45 modules passed
the `sorryAx` check. The kernel-safe audit found zero unexpected or
project axioms. None of the 1,126 public theorems or 8,305 declarations
in the 36 Gpd*, Raw* and Nominal modules depends on `Classical.choice`.
Only Sets and Model use choice.

The 1,225-theorem LB audit added 13 public GpdRaw theorems. `Release.openLoop` and
`Release.head` use no axioms. The other 11 use exactly `propext` and
`Quot.sound`. The clean Lean 4.19.0 build emitted zero warnings and
zero errors. All 11,547 declarations in 45 modules passed the `sorryAx`
check. The kernel-safe audit found zero unexpected or project axioms.
None of the 1,114 public theorems or 8,253 declarations in the 36
Gpd*, Raw* and Nominal modules depends on `Classical.choice`.
Only Sets and Model use choice.

The 1,212-theorem KY audit added 16 public GpdRaw theorems. Each uses exactly
`propext` and `Quot.sound`. The clean Lean 4.19.0 build emitted zero
warnings and zero errors. All 11,526 declarations in 45 modules passed
the `sorryAx` check. The kernel-safe audit found zero unexpected or
project axioms. None of the 1,101 public theorems or 8,232 declarations
in the 36 Gpd*, Raw* and Nominal modules depends on `Classical.choice`.
Only Sets and Model use choice.

The 1,196-theorem KX audit added 23 public GpdRaw theorems, each using exactly
`propext` and `Quot.sound`. The clean Lean 4.19.0 build emitted zero
warnings and zero errors. All 11,469 declarations in 45 modules passed
the `sorryAx` check. The kernel-safe audit found zero unexpected or
project axioms. None of the 1,085 public theorems or 8,175 declarations
in the 36 Gpd*, Raw* and Nominal modules depends on `Classical.choice`.
Only Sets and Model use choice.

The 1,173-theorem KW audit added 33 public GpdRaw theorems, each using exactly
`propext` and `Quot.sound`. The clean Lean 4.19.0 build emitted zero
warnings and zero errors. All 11,327 declarations in 45 modules passed
the `sorryAx` check. The kernel-safe audit found zero unexpected or
project axioms. None of the 1,062 public theorems or 8,033 declarations
in the 36 Gpd*, Raw* and Nominal modules depends on `Classical.choice`.
Only Sets and Model use choice.

The 1,140-theorem KQ audit added 25 public GpdRaw theorems, each using exactly
`propext` and `Quot.sound`. The clean Lean 4.19.0 build emitted zero
warnings and zero errors. All 11,238 declarations in 45 modules passed
the `sorryAx` check. The kernel-safe audit found zero unexpected or
project axioms. None of the 1,029 public theorems or 7,944 declarations
in the 36 Gpd*, Raw* and Nominal modules depends on `Classical.choice`.
Only Sets and Model use choice.

The 1,115-theorem KO audit added 24 public GpdRaw theorems. `LiftCost.var` and
`natDepth_shift` use only `propext`. The other 22 use exactly `propext`
and `Quot.sound`. The clean Lean 4.19.0 build emitted zero warnings and
zero errors. All 11,166 declarations in 45 modules passed the `sorryAx`
check. The kernel-safe audit found zero unexpected or project axioms.
None of the 1,004 public theorems or 7,872 declarations in the 36 Gpd*,
Raw* and Nominal modules depends on `Classical.choice`. Only Sets and
Model use choice.

The 1,091-theorem KK audit added 17 public GpdRaw theorems, each using exactly
`propext` and `Quot.sound`. The clean Lean 4.19.0 build emitted zero
warnings and zero errors. All 11,054 declarations in 45 modules passed
the `sorryAx` check. The kernel-safe audit found zero unexpected or
project axioms. None of the 980 public theorems or 7,760 declarations
in the 36 Gpd*, Raw* and Nominal modules depends on `Classical.choice`.
Only Sets and Model use choice.

The 1,074-theorem KJ audit added 17 public GpdRaw theorems, each using exactly
`propext` and `Quot.sound`. The clean Lean 4.19.0 build emitted zero
warnings and zero errors. All 10,985 declarations in 45 modules passed
the `sorryAx` check. The kernel-safe audit found zero unexpected or
project axioms. None of the 963 public theorems or 7,691 declarations
in the 36 Gpd*, Raw* and Nominal modules depends on `Classical.choice`.
Only Sets and Model use choice.

The 1,057-theorem JZ audit added 21 public GpdRaw theorems, each using exactly
`propext` and `Quot.sound`. The clean Lean 4.19.0 build emitted zero
warnings and zero errors. All 10,922 declarations in 45 modules passed
the `sorryAx` check. The kernel-safe audit found zero unexpected or
project axioms. None of the 946 public theorems or 7,628 declarations
in the 36 Gpd*, Raw* and Nominal modules depends on `Classical.choice`.
Only Sets and Model use choice.

The 1,036-theorem JY audit added 33 public GpdRaw theorems. All 33 use exactly
`propext` and `Quot.sound`. The clean Lean 4.19.0 build emitted zero
warnings and zero errors. All 10,825 declarations in 45 modules passed
the `sorryAx` check. The kernel-safe audit found no unexpected or
project axioms. In the 36 Gpd*, Raw* and Nominal modules, none of the
925 public theorems or 7,531 declarations depends on `Classical.choice`.
The only modules using choice are Sets and Model.

The 1,003-theorem audit added 14 public GpdRaw theorems on probe
transfer and reflection of the slot read by a probe. All 14 use
exactly `propext` and `Quot.sound`. The clean Lean 4.19.0 build emitted
zero warnings. All 10,703 declarations in 45 modules passed the check
for admitted proofs. The kernel-safe audit found zero project axioms.
None of the 7,409 declarations in Gpd*, Raw* and Nominal depends on
`Classical.choice`.

The 989-theorem audit added 16 public GpdRaw theorems on neutral sampling,
simultaneous release, binder descent and reconstruction. All 16 use
exactly `propext` and `Quot.sound`. The clean Lean 4.19.0 build emitted
zero warnings. All 10,657 declarations in 45 modules passed the check
for admitted proofs. The kernel-safe audit found zero project axioms.
None of the 7,363 declarations in Gpd*, Raw* and Nominal depends on
`Classical.choice`.

The 973-theorem audit added 23 public GpdRaw theorems on probe traces,
ordinary contractions and reconstruction through forcing frames.
All 23 use exactly `propext` and `Quot.sound`. The clean Lean 4.19.0
build emitted zero warnings. All 10,571 declarations in 45 modules
passed the check for admitted proofs. The kernel-safe audit found
zero project axioms. None of the 7,277 declarations in Gpd*, Raw*
and Nominal depends on `Classical.choice`.

The 950-theorem audit added 14 public GpdRaw theorems on tested demands,
branch exits and reconstruction. All 14 use exactly `propext` and `Quot.sound`.
The clean Lean 4.19.0 build emitted zero warnings. All 10,417
declarations in 45 modules passed the check for admitted proofs.
The kernel-safe audit found zero project axioms. None of the
7,123 declarations in Gpd*, Raw* and Nominal depends on
`Classical.choice`.

The 936-theorem audit added 11 public GpdRaw theorems on neutral
spines, Nat iteration and dependent demands. `RouteHead.head` and
`Release.routeHead` use no axioms. The other nine use exactly
`propext` and `Quot.sound`. The clean Lean 4.19.0 build emitted zero
warnings. All 10,305 declarations in 45 modules passed the check for
admitted proofs. The kernel-safe audit found zero project axioms.
None of the 7,011 declarations in Gpd*, Raw* and Nominal depends on
`Classical.choice`.

The 925-theorem audit added 10 public GpdRaw theorems on routes
through beta, J and projection frames. All 10 use exactly `propext`
and `Quot.sound`. The clean Lean 4.19.0 build emitted zero warnings.
All 10,227 declarations in 45 modules passed the check for admitted
proofs. The kernel-safe audit found zero project axioms. None of the
6,933 declarations in Gpd*, Raw* and Nominal depends on `Classical.choice`.

The 915-theorem audit added 27 public GpdRaw theorems on local
frame failures, slot chains under converted annotations, and beta
typing. All 27 use exactly `propext` and `Quot.sound`. The clean
Lean 4.19.0 build emitted zero warnings. All 10,133 declarations
in 45 modules passed the check for admitted proofs. The kernel-safe
audit found zero project axioms. None of the 6,839 declarations in
Gpd*, Raw* and Nominal depends on `Classical.choice`.

The 888-theorem audit added 22 public GpdRaw theorems on beta
substitution, repeated uses and guarded descent to the loop slot.
The three examples of `FitsSlot` use only `propext`. The other 19 use
exactly `propext` and `Quot.sound`. The clean Lean 4.19.0 build emitted
zero warnings. All 10,059 declarations in 45 modules passed the check
for admitted proofs. The kernel-safe audit found zero project axioms.
None of the 6,765 declarations in Gpd*, Raw* and Nominal depends on
`Classical.choice`.

The 866-theorem audit added 17 public GpdRaw theorems on mixed beta
spines, slot substitution and frozen input failures. All 17 use exactly
`propext` and `Quot.sound`. The clean Lean 4.19.0 build emitted zero
warnings. All 10,001 declarations in 45 modules passed the check for
admitted proofs. The kernel-safe audit found zero project axioms.
None of the 6,707 declarations in Gpd*, Raw* and Nominal depends on
`Classical.choice`.

The 849-theorem audit added 44 public GpdRaw theorems on nested
observations, J branches and beta projections. All 44 use exactly
`propext` and `Quot.sound`.
The clean Lean 4.19.0 build emitted zero warnings. All 9,917 declarations
in 45 modules passed the check for admitted proofs. The kernel-safe audit
found zero project axioms. None of the 6,623 declarations in Gpd*, Raw*
and Nominal depends on `Classical.choice`.

The 805-theorem audit added ten public GpdRaw theorems on domain
transfer through J and lambda body tests. All ten use exactly `propext`
and `Quot.sound`. The clean Lean 4.19.0 build emitted zero warnings.
All 9,805 declarations in 45 modules passed the check for admitted proofs.
The kernel-safe audit found zero project axioms. None of the 6,511
declarations in Gpd*, Raw* and Nominal depends on `Classical.choice`.

The 795-theorem audit added ten public GpdRaw theorems on Nat descent,
neutral replacement and frozen inputs. All ten use exactly `propext`
and `Quot.sound`. The clean Lean 4.19.0 build emitted zero warnings.
All 9,762 declarations in 45 modules passed the check for admitted proofs.
The kernel-safe audit found zero project axioms. None of the 6,468
declarations in Gpd*, Raw* and Nominal depends on `Classical.choice`.

The 785-theorem audit added ten public GpdRaw theorems, including the
previously private `directTest`. All ten use exactly `propext` and
`Quot.sound`. The clean Lean 4.19.0 build emitted zero warnings.
All 9,601 declarations in 45 modules passed the check for admitted
proofs. The kernel-safe audit found zero project axioms. None of the
6,307 declarations in Gpd*, Raw* and Nominal depends on `Classical.choice`.

The 775-theorem audit added nine GpdRaw theorems on forcing frames and
branch descent. Each uses exactly `propext` and `Quot.sound`. The clean
Lean 4.19.0 build emitted zero warnings. All 9,536 declarations across
45 modules passed the check for admitted proofs, and the kernel-safe
audit found zero project axioms. None of the 6,242 declarations in
Gpd*, Raw* and Nominal depends on `Classical.choice`.

The 766-theorem audit added nine GpdRaw theorems. All nine used exactly
`propext` and `Quot.sound`. That all-declaration audit covered 9,478
declarations in 45 modules, including 6,184 in Gpd*, Raw* and Nominal.
None of these 6,184 depends on choice.

The 757-theorem audit includes ten additional public GpdRaw theorems,
including two previously private helpers. All ten use exactly `propext`
and `Quot.sound`. That audit covered 9,421 declarations
in 45 modules, including 6,127 in Gpd*, Raw* and Nominal. None of those
6,127 depends on choice.

The 747-theorem audit adds 90 RawOpen and six GpdRaw theorems.
`RawOpen.domain` uses only `Quot.sound`. The other 95 use exactly
`propext` and `Quot.sound`. That audit covered 9,359
declarations in 42 modules, including 6,065 in Gpd*, Raw* and Nominal.
None of these 6,065 depends on choice.

The 651-theorem audit adds 18 new theorems and exposes `zeroLevels` and
`assignedOne`. All 20 use exactly `propext` and `Quot.sound`.

The 631-theorem audit adds four groupoid theorems, seven GpdRaw theorems
and `Conv.invariant`. The 619-theorem audit adds 13 GpdRaw theorems and one Raw theorem.
Between the 546- and 605-theorem audits, the eight GpdRaw modules add 47 theorems
and Nominal adds ten. The direct membership proof of `forbidden_index`
removes the last use of choice in Nominal. The remaining choice
dependencies occur in Sets and Model.

The 135 theorems in the eight Raw modules use no choice. All eleven Raw additions
between the 535- and 546-theorem audits use exactly `propext` and `Quot.sound`.

The 295 groupoid theorems include the 26 universe results. None uses
`Classical.choice`. The fourteen additions between the 399- and 413-theorem audits use exactly
`propext` and `Quot.sound`. The 13 additions between the 386- and 399-theorem audits concern
conversion and finite traces. The 21 additions between the 365- and
386-theorem audits include seven newly public level substitution lemmas
and fourteen groupoid theorems.
Decidable list search and explicit order proofs remove choice from
`isLeq_iff_eval`, `eq_iff_eval`, `Conv.substLevel` and `HasType.substLevel`.
Of the 22 additions between the 343- and 365-theorem audits,
`natDiagram_iff` uses only `Quot.sound`. The other 21 use `propext` and
`Quot.sound`. Of the 19 additions between the 324- and 343-theorem audits,
`reject_zero` uses no axioms. The other 18, including the newly public
`k_shift`, use only `propext` and `Quot.sound`. The 64 additions between
the 260- and 324-theorem audits use exactly
`propext` and `Quot.sound`. The 16 additions between the 244- and 260-theorem audits use exactly
`propext` and `Quot.sound`, as do the revised `exclude_k` and `exclude_uip`.
The 36 additions between the 208- and 244-theorem audits use the same pair.
Of the preceding 33 results in `K1.GpdBase` and `K1.GpdInterp`,
7 use no axioms, 3 use only `Quot.sound`, 3 use only `propext` and 20 use both.

In the original `K1.Gpd` module, the five comprehension
laws use no axioms. The six sum laws, `Pi_subst` and `lam_subst` use only
`Quot.sound`. The four other product laws, contextual identity and contextual
BZ2 results use `propext` and `Quot.sound`.

| Namespace | Checked public theorems |
| --- | --- |
| K1.Level | `max_zero_zero`, `isLeq_iff_eval`, `eq_iff_eval` |
| K1.Level | `eval_add`, `eval_succ`, `eval_max`, `eval_subst` |
| K1.Level | `canonical_add`, `canonical_succ`, `canonical_max`, `canonical_subst`, `subst_bound` |
| K1.Expr | `looseBvars_sound`, `shift_zero`, `shift_closed`, `replace_closed`, `replace_above`, `subst_nil`, `subst_slot`, `subst_closed` |
| K1 | `HasType.invert`, `sort_inv`, `pi_inv`, `sigma_inv`, `id_inv`, `nat_inv`, `j_inv`, `no_fixed_endpoint` |
| K1 | `trivialFn_typed`, `unit_beta`, `natLit_eq_iterSucc`, `unit_functions`, `unit_triangle`, `unit_pairs`, `Check.unit_functions` |
| K1.Conv | `left`, `right`, `refl`, `symm`, `trans`, `equivalence`, `single`, `invariant` |
| K1.Conv | `pi`, `sigma`, `id`, `seq`, `squash`, `succ`, `fst`, `snd`, `pi_eta`, `sigma_eta` |
| K1.Model.ZFSet | 25 set membership, closure, computation and extensionality lemmas |
| K1.Model.ZFSet | `streamSet_mem_ULevel`, `stream_destruct`, `stream_final` |
| K1.Model.ZFSet | `list_nil`, `list_cons`, `listSet_mem_ULevel`, `list_initial` |
| K1.Model.ZFSet | `w_sup`, `wSet_mem_ULevel`, `w_initial` |
| K1 | `Conv.put`, `Direct.rename`, `Conv.rename`, `HasType.rename`, `Signature.Closed.extend`, `Signature.Closed.declare` |
| K1.Count | `at_known`, `add`, `mul`, `pow`, `sub`, `leb`, `same`, `digit`, `divmod` |
| K1.Word | `at_equal`, `replace`, `anywhere`, `first_of` |
| K1.Word.Words | `join`, `num_succ`, `num_mod`, `toNat`, `get`, `map`, `zip`, `scan`, `up`, `down` |
| K1.Thin | `up_down`, `typed`, `equal`, `becomes` |
| K1.Checker | `push_signature`, `append_signature`, `good_all` |
| K1.Checker.Dev | `good_empty`, `good_push`, `good_append` |
| K1 | `LevelSubst.ok`, `levels_shift`, `levels_subst`, `levels_fresh`, `levels_branch`, `levels_natStep`, `levels_scope` |
| K1 | `Step.substLevel`, `Conv.substLevel`, `HasType.substLevel` |
| K1.Model | `ind_valid`, `struct_valid`, `co_valid`, `low_valid`, `iota_eval`, `observe_eval` |
| K1.Model | `eval_substLevel`, `poly_def_valid`, `SigValid.env` |
| K1.Model | `Conv.erase`, `HasType.erase`, `poly_id`, `Conv.sound`, `HasType.sound`, `consistent` |
| K1.Nominal | `raw_scoped`, `negative_arrow`, `to_empty`, `indirect`, `nested` |
| K1.Nominal | `forbidden_later`, `forbidden_result`, `forbidden_index`, `index_bound` |
| K1.Nominal | `independent`, `list_positive`, `vec_positive`, `only_proj` |
| K1.Nominal | `plain_iff`, `eta_iff`, `checked_eta`, `dependent_projection` |
| K1.Nominal.StructDesc | `emit_iff`, `only_struct_proj`, `project_rebuild`, `zero_eta`, `struct_eta`, `eta_rebuild` |
| K1.GpdRaw.Space | `head`, `beta`, `pi_eta`, `sigma_eta`, `parallel`, `j`, `j_beta`, `irrelevant`, `cumulative` |
| K1.GpdRaw.Space | `squash_irrel`, `strict_irrel`, `empty_elim`, `squash_elim`, `nat_elim`, `same_raw`, `separate`, `j_twist`, `arrow_iff` |
| K1.GpdRaw | `Value.raw`, `raw_path`, `lift_iff`, `Covers.ident`, `Domain.covers`, `Assigned.fits`, `realize_elim`, `exclude_both_of_arrowSound` |
| K1.GpdRaw | `arrow_var`, `arrow_higher`, `arrowSound_iff_parallel`, `exclude_both_of_parallelSound` |
| K1.GpdRaw.Space.Display | `display_classify` |
| K1.Gpd.Univ.Iso | `ext` |
| K1.Raw | `decode_eq`, `Number.elimRelated` |
| K1.GpdRaw.Space | `raiseRank_display` |
| K1.GpdRaw.Space.Display | `points_subst`, `variable_beta`, `elimNat_zero`, `elimNat_succ` |
| K1.GpdRaw.Frame | `bind_subst`, `bind_beta`, `bind_tree`, `apply_abstract`, `fresh_ext` |
| K1.GpdRaw | `probe_refl`, `transport_iff_probe`, `exclude_both_of_transportSound` |
| K1.GpdRaw | `exclude_both_of_probeSound` |
| K1.GpdRaw | `assignedOne`, `Assigned.collapse`, `Collapse.normalize`, `Frozen.stuck`, `Collapse.reflect_path`, `Collapse.open_path` |
| K1.GpdRaw | `Value.unique`, `Domain.unique`, `Domain.weaken`, `Assigned.lookup`, `arrowSound_iff_typed`, `direct_leaf` |
| K1.GpdRaw | `Collapse.induct_path`, `probe_iff_boundary`, `exclude_both_of_boundarySound`, `loop_collapse`, `loop_normal`, `no_loopBreak_iff`, `no_loopBreak_iff_exclusion` |
| K1.GpdRaw | `sample_progress`, `slotZero`, `slotBranch`, `testedChain`, `loopTest_goal` |
| K1.GpdRaw | `loop_no_slot_chain`, `loop_no_slot_branch`, `release_counterexample_untyped`, `loop_remaining` |
| K1.GpdRaw | `inert_progress`, `natBranch`, `pathBranch`, `testedDoublePath`, `testedHead` |
| K1.GpdRaw | `testedLastRelease`, `Release.spine`, `testedDescent`, `exclude_of_no_obstruction` |
| K1.GpdRaw | `directTest`, `testedNat`, `pairTests`, `noTestSquash`, `noTestEmpty`, `jCases` |
| K1.GpdRaw | `Obstruction.critical`, `Release.smaller`, `Obstruction.boundary`, `exclude_of_no_critical` |
| K1.Gpd.Interp.Test.Spine | `zeroLevels` |
| K1.GpdRaw.Comparison | `extend_trans`, `extend_depJ`, `elimJ` |
| K1.GpdRaw.Frame | `transport_obstruction`, `convertJ_trans`, `changeJ_raw` |
| K1.Gpd.GpdFam | `comparison_refl`, `comparison_unique`, `comparison_inverse`, `depJ_natural` |
| K1.GpdRaw | `code_rel`, `parallel_iff_transport` |
| K1.GpdRaw.Frame | `agree`, `decodes`, `decode_code`, `code_subst`, `convert`, `related` |
| K1.GpdRaw.Space.Display | `j_rel`, `j_beta` |
| K1.GpdRaw.Space | `pathCode_transport`, `pathCode_faithful` |
| K1.GpdRaw.Space | `display_subst`, `display_realize`, `discrete_obstruction`, `loop_transport` |
| K1.Gpd | `J_refl`, `seq_irrel` |
| K1.Gpd.BZ2 | `J_loop`, `two_paths`, `loop_ne_refl`, `no_K`, `no_UIP`, `no_strict_transport` |
| K1.Gpd.GpdFam | `reindex_id`, `reindex_comp`, `J_refl` |
| K1.Gpd.GpdFam.Hom | `left`, `right`, `assoc`, `map_id`, `map_comp`, `reindex_id`, `reindex_comp` |
| K1.Gpd.BZ2 | `swap`, `gpd_J_loop`, `gpd_no_K`, `gpd_no_UIP` |
| K1.Gpd.GpdFam | `pair_proj`, `pair_var`, `pair_eta`, `pair_subst`, `weaken_subst` |
| K1.Gpd.GpdFam | `depJ_refl`, `Id_subst`, `refl_subst`, `depJ_subst` |
| K1.Gpd.BZ2 | `ctx_J_loop`, `ctx_no_K`, `ctx_no_UIP` |
| K1.Gpd.GpdFam | `Sigma_subst`, `fst_pack`, `snd_pack`, `pack_eta`, `pack_subst`, `projections_subst` |
| K1.Gpd.GpdFam | `Pi_subst`, `unlam_lam`, `app_lam`, `lam_eta`, `lam_subst`, `app_subst` |
| K1.Gpd.Univ | `decode_classify`, `classify_subst`, `classify_decode` |
| K1.Gpd.Univ | `decode_Sigma`, `decode_Pi`, `decode_Id`, `decode_Empty`, `decode_Triv`, `decode_Nat`, `decode_BZ2` |
| K1.Gpd.Univ | `swap_ne_id`, `depJ_loop`, `no_K`, `no_UIP` |
| K1.Gpd.GpdFam | `absurd_subst`, `elimUnit_beta`, `elimUnit_subst`, `elimNat_zero`, `elimNat_succ`, `iter_subst`, `elimNat_subst` |
| K1.Gpd.Univ | `embed_id`, `embed_comp`, `cumulative`, `rank_max`, `rank_succ`, `sort_succ`, `rank_subst`, `lower_closure`, `small_decode`, `large_decode`, `upper_closure` |
| K1.Gpd.Interp | `lookup`, `typed`, `decode_sort`, `quote_subst`, `code_beta`, `var_beta`, `flat_subst`, `flat_beta` |
| K1.Gpd.Interp.Test | `loop_type`, `loop_context`, `k_type`, `no_k_section`, `twice_context`, `uip_type`, `no_uip_section` |
| K1.Gpd.Interp | `weaken`, `denotes_subst`, `diag_realizes`, `beta`, `pair_beta`, `fresh_app`, `eta`, `pi_eta`, `sigma_eta` |
| K1.Gpd.Interp | `j_specialize`, `j_sound`, `j_beta`, `j_motive_subst`, `j_subst` |
| K1.Gpd.Interp.Core | `formation`, `sound`, `hasType` |
| K1.Gpd.Interp.Test | `no_k_deriv`, `no_uip_deriv` |
| K1.Gpd.Interp | `nat_step_type`, `nat_sound`, `nat_zero`, `nat_succ`, `nat_lit_succ`, `empty_sound` |
| K1.Gpd.Interp.Core.Dependent | `endpoint_sound`, `change_sound`, `move_coherent` |
| K1.Gpd.Interp.Core.Full | `hasType`, `convert`, `ofDenotes` |
| K1.Gpd.Interp.Core.Dependent | `Change.subst`, `move_reindex` |
| K1.Gpd.Interp.Core.Full | `small_level`, `emptyRec`, `natRec`, `pathRec`, `weaken`, `subst`, `subst_hasType`, `fresh_app`, `beta`, `recover_var` |
| K1.Gpd.Interp.Test | `no_k_full`, `no_uip_full`, `no_k_function`, `no_uip_function` |
| K1.Gpd.Interp.Test | `specialize_k`, `specialize_uip`, `exclude_k`, `exclude_uip` |
| K1.Gpd.Interp.Core.Full | `substFull`, `instantiate`, `recover`, `recoverAt` |
| K1.Gpd.Interp.Core.StableConv | `raw`, `substFull`, `ofConv` |
| K1.Gpd.Interp.Core.Dependent | `Endpoint.stable`, `Change.stable` |
| K1.Gpd.Interp.Core.Dependent.EqualType | `convert`, `symm`, `trans`, `beta`, `pi`, `sigma`, `piDomain`, `sigmaDomain`, `id` |
| K1.Gpd.Interp.Core.Dependent.EqualTerm | `same`, `symm`, `trans`, `succ`, `beta`, `app`, `piEta`, `fst`, `appArg`, `snd`, `sigmaEta` |
| K1.Gpd.Interp.Test | `exclude_k_ready`, `exclude_uip_ready` |
| K1.Gpd.Interp.Test.Spine | `classify`, `higher_spine`, `k_spine`, `uip_spine`, `blocked_not_ready`, `typed_blocked`, `ready_obstacle` |
| K1.Gpd.Interp.Test.Spine | `step_unique`, `whnf_unique`, `conv_tests`, `no_clash`, `no_obstacle`, `normal_higher` |
| K1.Gpd.Interp.Test.Spine | `k_root`, `k_normal`, `uip_root`, `uip_normal` |
| K1.Gpd.Interp.Test | `specialize_uip_k`, `abstract_k`, `root_iff`, `blocked_k_iff`, `exclude_uip_root` |
| K1.Gpd.Interp.Test | `exclude_k_spine`, `exclude_uip_spine` |
| K1.Gpd.Interp.Test.Spine | `independent`, `fill`, `seed_direct`, `no_goal_seed`, `descend` |
| K1.Gpd.Interp.Test | `hit_iff`, `root_iff_no_hit`, `exclude_k_no_hit`, `exclude_uip_no_hit` |

## Groupoid fragment

`K1.Gpd` checks the based identity rules for small groupoids with set-valued
functors as dependent families. The discrete identity fibre at y consists of
arrows from a to y. Equality between parallel arrows is Lean equality.
The groupoid `based a` extends the context by both y and the path p.
Its canonical arrow from `base a` to (y, p) lies over p. Transport along
that arrow gives `J M c : Section M`, including naturality. The beta law
uses the family's identity law. Arbitrary Lean predicates on loops need
not define such motives.

With `{G : Groupoid}` and `{a : G.Obj}`, the general theorems are

```lean
theorem J_refl (M : Family (based (G := G) a)) (c : M.fibre (base a)) :
    (J M c).val (base a) = c
theorem seq_irrel {x y : G.Obj} (p q : SEq G x y) : p = q
```

In `K1.Gpd.BZ2`, B has one object b and Boolean arrows composed by XOR.
Strict equality is mere connectedness (`Nonempty` of the arrow type).
A natural strict transporter applied to refl in the paths family would
select a path invariant under postcomposition by loop, which swaps the
two choices. These are the exact statements in that namespace.

```lean
theorem J_loop :
    (J (a := b) (weaken (paths b) (paths b)) refl).val ⟨b, loop⟩ = loop
theorem two_paths (p : B.Id b b) : p = refl ∨ p = loop
theorem loop_ne_refl : loop ≠ refl
theorem no_K : ¬ (∀ p : B.Id b b, p = refl)
theorem no_UIP : ¬ (∀ p q : B.Id b b, p = q)
theorem no_strict_transport :
    ¬ ∃ f : ∀ y, SEq B b y → B.Id b y,
      ∀ {y z} (q : B.Id y z) (e : SEq B b y) (e' : SEq B b z),
        B.trans (f y e) q = f z e'
```

### Groupoid-valued families

A `GpdFam G` assigns a small groupoid to each object. Transport along a base
arrow is a functor. The laws `map_id` and `map_comp` compare entire functors.
Composition is in traversal order. Strict natural transformations (`Hom`)
form the arrows between families. Precomposition acts contravariantly on
both families and arrows, with all the following laws holding by reduction.

```lean
variable {G H L : Groupoid} {a : G.Obj}
namespace GpdFam
theorem reindex_id (A : GpdFam G) : A.reindex (Functor.id G) = A
theorem reindex_comp (A : GpdFam L) (F : G ⥤ H) (D : H ⥤ L) :
    A.reindex (F.comp D) = (A.reindex D).reindex F

namespace Hom
variable {A B C E : GpdFam G}
theorem left (f : Hom A B) : (id A).comp f = f
theorem right (f : Hom A B) : f.comp (id B) = f
theorem assoc (f : Hom A B) (g : Hom B C) (h : Hom C E) :
    (f.comp g).comp h = f.comp (g.comp h)
theorem map_id (A : GpdFam G) (F : H ⥤ G) :
    (id A).reindex F = id (A.reindex F)
theorem map_comp (f : Hom A B) (g : Hom B C) (F : H ⥤ G) :
    (f.comp g).reindex F = (f.reindex F).comp (g.reindex F)
theorem reindex_id (f : Hom A B) : f.reindex (Functor.id G) = f
theorem reindex_comp (f : Hom A B) (F : H ⥤ G) (D : L ⥤ H) :
    f.reindex (D.comp F) = (f.reindex F).reindex D
end Hom
end GpdFam
```

A pathover from u to v along p is an arrow from the transport of u to v
in the target fibre. `overComp` first aligns the source using `map_comp`,
then transports the first arrow and composes with the second. A section
chooses pathovers respecting `overId` and `overComp`. `Section.reindex`
pulls back this data. The groupoid `GpdFam.pi` has these sections as objects
and pointwise arrows satisfying the naturality squares as morphisms.
For example, `BZ2.diagonal` over the constant B family sends loop to loop.

`GpdFam.J` allows any such family over the based path context. It transports
c along the radial arrow and derives coherent pathovers from strict
naturality. The `Family.toGpd` lift uses discrete groupoids with
arrows `PLift (x = y)`. In particular `BZ2.P` is `(paths b).toGpd`.
Here the negative statements rule out even mere existence of fibre arrows.

```lean
namespace GpdFam
theorem J_refl (M : GpdFam (based (G := G) a)) (c : (M.fibre (base a)).Obj) :
    (J M c).val (base a) = c
end GpdFam

namespace BZ2
theorem swap :
    (P.transport loop).obj refl = loop ∧ (P.transport loop).obj loop = refl
theorem gpd_J_loop :
    (GpdFam.J (a := b) (P.reindex (projection (paths b))) refl).val ⟨b, loop⟩ = loop
theorem gpd_no_K : ¬ (∀ p : (P.fibre b).Obj, Nonempty ((P.fibre b).Id p refl))
theorem gpd_no_UIP :
    ¬ (∀ p q : (P.fibre b).Obj, Nonempty ((P.fibre b).Id p q))
end BZ2
```

### Comprehension and dependent elimination

The next 24 theorems bring the groupoid module to 46 public theorems.
In `GpdFam`, `A.ext` has objects (γ, u) and arrows (p, i), where i is
a pathover along p. The projection forgets the second component. The
generic term `A.var` retains it. Pairing with the identity substitution
gives `A.diag a`, and `A.lift F` substitutes under the last binder.

```lean
namespace GpdFam
variable {G H L : Groupoid} (A : GpdFam G)
theorem pair_proj (F : H ⥤ G) (a : (A.reindex F).Section) :
    (A.pair F a).comp A.proj = F
theorem pair_var (F : H ⥤ G) (a : (A.reindex F).Section) :
    A.var.reindex (A.pair F a) = a
theorem pair_eta (D : H ⥤ A.ext) :
    A.pair (D.comp A.proj) (A.var.reindex D) = D
theorem pair_subst (F : H ⥤ G) (a : (A.reindex F).Section) (D : L ⥤ H) :
    D.comp (A.pair F a) = A.pair (D.comp F) (a.reindex D)
theorem weaken_subst (B : GpdFam G) (a : A.Section) :
    (B.reindex A.proj).reindex (A.diag a) = B
```

For any section a, `A.Id a` over Γ.A has the discrete groupoid of arrows
from a(γ) to the new endpoint. For two free endpoints use a = A.var in
the weakened family. Transport moves both endpoints by conjugation.
The context `(A.Id a).ext` binds the endpoint and the path together.
The natural arrow `ray` goes from the reflexivity case to each such pair.
Transporting an arbitrary section along it gives `depJ`. Computation and
substitution compare whole sections, including their chosen arrows.

```lean
variable (a : A.Section)
theorem depJ_refl (M : GpdFam (A.Id a).ext) (c : (M.reindex (A.introId a)).Section) :
    (A.depJ a M c).reindex (A.introId a) = c
theorem Id_subst (F : H ⥤ G) :
    (A.Id a).reindex (A.lift F) = (A.reindex F).Id (a.reindex F)
theorem refl_subst (F : H ⥤ G) :
    (A.refl a).reindex F = (A.reindex F).refl (a.reindex F)
theorem depJ_subst (M : GpdFam (A.Id a).ext) (c : (M.reindex (A.introId a)).Section)
    (F : H ⥤ G) :
    (A.depJ a M c).reindex (A.liftId a F) =
      (A.reindex F).depJ (a.reindex F) (M.reindex (A.liftId a F)) (c.reindex F)
end GpdFam
```

In `BZ2`, `loops` pulls the identity family of the diagonal section back
to equal endpoints. The motive of `recover` is the identity family weakened
over the path binder. Evaluating this instance of `depJ` at `loopPoint`
recovers the nonidentity Boolean arrow by computation. Even mere existence
of an arrow from this result to the reflexivity case is impossible.

```lean
namespace BZ2
theorem ctx_J_loop : recover.val loopPoint = loop
theorem ctx_no_K : ¬ (∀ p : (loops.fibre b).Obj,
    Nonempty ((loops.fibre b).Id p (recover.val ((constantB.introId diagonal).obj b))))
theorem ctx_no_UIP : ¬ (∀ p q : (loops.fibre b).Obj,
    Nonempty ((loops.fibre b).Id p q))
end BZ2
```

### Dependent sums and products

For B over Γ.A, restrict B along the inclusion of each fibre of A.
`SigmaTy` takes the extension of that restriction. Transport uses the
lift of a base arrow with identity fibre component. Factoring the
diagonal through this lift gives pairing and the dependent projection.

```lean
namespace GpdFam
variable {G H : Groupoid} (A : GpdFam G) (B : GpdFam A.ext)
theorem Sigma_subst (F : H ⥤ G) :
    (A.SigmaTy B).reindex F = (A.reindex F).SigmaTy (B.reindex (A.lift F))
variable (a : A.Section)
theorem fst_pack (b : (B.reindex (A.diag a)).Section) :
    A.fst B (A.pack B a b) = a
theorem snd_pack (b : (B.reindex (A.diag a)).Section) :
    A.snd B (A.pack B a b) = b
variable (s : (A.SigmaTy B).Section)
theorem pack_eta : A.pack B (A.fst B s) (A.snd B s) = s
end GpdFam
```

`PiTy` takes the section groupoid `pi` of the restriction. Transport
precomposes with inverse transport in A and then transports in the
codomain. To evaluate on an arrow, factor it into a vertical arrow
and a lift with prescribed target. The modification square makes this
factorization compatible with composition. Evaluation at the generic
variable (`unlam`) and abstraction are inverse on sections.

The equalities of substituted families are propositional. Heterogeneous
equality (`HEq`) compares terms across those equalities. In the last two
rules t is the reindexed section transported along the corresponding family
equality. Equality induction supplies e for this choice.

```lean
namespace GpdFam
variable {G H : Groupoid} (A : GpdFam G) (T : GpdFam A.ext)
variable (b : T.Section) (s : (A.PiTy T).Section)
theorem Pi_subst (F : H ⥤ G) :
    (A.PiTy T).reindex F = (A.reindex F).PiTy (T.reindex (A.lift F))
theorem unlam_lam : A.unlam T (A.lam T b) = b
theorem app_lam (a : A.Section) :
    A.app T (A.lam T b) a = b.reindex (A.diag a)
theorem lam_eta : A.lam T (A.unlam T s) = s
theorem lam_subst (F : H ⥤ G) :
    HEq ((A.lam T b).reindex F)
      ((A.reindex F).lam (T.reindex (A.lift F)) (b.reindex (A.lift F)))
theorem pack_subst (a : A.Section) (c : (T.reindex (A.diag a)).Section) (F : H ⥤ G) :
    HEq ((A.pack T a c).reindex F)
      ((A.reindex F).pack (T.reindex (A.lift F)) (a.reindex F) (c.reindex F))
theorem app_subst (a : A.Section) (F : H ⥤ G)
    (t : ((A.reindex F).PiTy (T.reindex (A.lift F))).Section) (e : HEq (s.reindex F) t) :
    (A.app T s a).reindex F =
      (A.reindex F).app (T.reindex (A.lift F)) t (a.reindex F)
theorem projections_subst (r : (A.SigmaTy T).Section) (F : H ⥤ G)
    (t : ((A.reindex F).SigmaTy (T.reindex (A.lift F))).Section) (e : HEq (r.reindex F) t) :
    (A.fst T r).reindex F = (A.reindex F).fst (T.reindex (A.lift F)) t ∧
    HEq ((A.snd T r).reindex F) ((A.reindex F).snd (T.reindex (A.lift F)) t)
end GpdFam
```

### A universe of small groupoids

The original 14 results in `K1.Gpd.Univ` bring the module to 60 public theorems.
`U : Groupoid.{1}` has all `Groupoid.{0}` as objects. Its arrows are strict
isomorphisms with specified inverse functors. `El : GpdFam.{1,0} U` takes
the groupoid itself as fibre and transports by the forward functor.
`decode c` abbreviates `El.reindex c`. Classification uses transport along
the reverse path for the inverse. Decoding a classified family is definitional.
The opposite round trip and stability under substitution use equality of
functors, since the forward map determines its inverse.

For a code c over G, the second code d lives over the extended context.
The sum and product codes classify the corresponding dependent families.
The identity code fixes a source section a and varies the endpoint over
the extension. All three decoding laws hold by `rfl` for entire families,
including transport. The three discrete base codes give formation only.

`BZ2.loop` lives **inside** `El.fibre codeBZ2`. An automorphism of the
one-object BZ₂ must fix the identity and hence the only other arrow.
The nonidentity universe loop instead acts on the discrete two-element
path fibre `P.fibre b`, exchanging refl and loop. The constant code
`bz : B ⥤ U` decodes to `constantB`. Its diagonal gives the endpoint for
`decodedLoops`, and `recoverLoop` applies `depJ` to the weakened identity
family. Evaluating it at `loopPoint` witnesses the failure of K and UIP.

```lean
namespace K1.Gpd.Univ
universe u
variable {G : Groupoid.{u}}
theorem decode_classify (A : GpdFam.{u,0} G) : decode (classify A) = A
theorem classify_subst (A : GpdFam.{u,0} G) {H : Groupoid} (F : H ⥤ G) :
    classify (A.reindex F) = F.comp (classify A)
theorem classify_decode (c : G ⥤ U) : classify (decode c) = c
variable (c : G ⥤ U) (d : (decode c).ext ⥤ U) (a : (decode c).Section)
theorem decode_Sigma : decode (codeSigma c d) = (decode c).SigmaTy (decode d)
theorem decode_Pi : decode (codePi c d) = (decode c).PiTy (decode d)
theorem decode_Id : decode (codeId c a) = (decode c).Id a
theorem decode_Empty : El.fibre codeEmpty = discrete Empty
theorem decode_Triv : El.fibre codeTriv = discrete Unit
theorem decode_Nat : El.fibre codeNat = discrete Nat
theorem decode_BZ2 : El.fibre codeBZ2 = BZ2.B
open BZ2
theorem swap_ne_id : (classify P).map loop ≠ U.refl ((classify P).obj b)
theorem depJ_loop : recoverLoop.val loopPoint = loop
theorem no_K : ¬ (∀ p : (decodedLoops.fibre b).Obj,
    Nonempty ((decodedLoops.fibre b).Id p refl))
theorem no_UIP : ¬ (∀ p q : (decodedLoops.fibre b).Obj,
    Nonempty ((decodedLoops.fibre b).Id p q))
end K1.Gpd.Univ
```

### Bounded universes and base eliminators

`K1.GpdInterp` uses the same strict isomorphisms and classifier as
`K1.Gpd`, generalized in the fibre universe. `GpdU : Fin 2 → Groupoid.{2}`
has two levels. The lower level wraps `U` in `ULift`. The upper level
classifies groupoids in Lean universe 1 and has a code for `U`.
`rank` requires a proof that evaluation is below two. There is no truncation
or code for the upper universe in itself. `inclusion` uses `Level.isLeq_iff_eval`
with a canonical upper bound. `cumulative` compares whole decoded families,
including their action on arrows.

For a maximum of zero, `lower_closure` decodes in the original small
universe via `lower` and computes Π and Σ there. For a maximum of one,
`upper_closure` uses `readCode` at a common size, lifting small objects
and arrows. These closure results use different presentations. Coherence
between lifting a small product or sum and forming it after lifting its inputs
remains open.

`K1.GpdBase` gives dependent elimination from Empty and Unit (whose
constructor is Triv). For Nat, `M` lives over Γ.Nat, `b` over Γ at zero
and `s` over Γ.Nat.M at the successor of the Nat variable. The step can
depend on both the predecessor and the induction hypothesis. `iter` builds
one section per numeral. Discreteness of Nat lets `recNat` assemble them
into a section of M. Pullback along any Nat term gives `elimNat`.
Both computation rules and the substitution law compare entire sections.

### Interpretation of syntax

`Interp.Context` interprets newest-first telescopes by context extension.
`Slot` interprets variables by projection and weakening, including a
variable of type Sort 0 via the generic code. `Denotes D Γ e T m` relates
actual K1 expressions to a semantic meaning. The cases cover Sort 0,
small Π and Σ, lambda, application, pairs annotated by a literal Σ,
projections, Id, Refl, Unit, Triv, Empty, Nat, zero, literals and successor.
`typed` extracts `HasType` from this relation. `Realizes` asks that each
variable be interpreted correctly by a simultaneous substitution.
`flat_subst` then covers variables, the base cases, successor, Id and Refl.
`flat_beta` gives the same meaning for an application of a lambda and its
contractum when the body is in this fragment and the diagonal realizes the
substitution. The general results below remove both restrictions on beta.

The two open goals use a type A in Sort 0, a point x in A, and loops
p (and q) at x. `k_type` interprets Id (Id A x x) p (Refl A x).
`uip_type` interprets Id (Id A x x) p q. Both families lack a section.
Evaluating at BZ2 with p the nontrivial loop and q reflexivity would give
an equality between distinct arrows.

### Exact statements of the 33 initial base and interpretation theorems

<details>
<summary>Show the Lean declarations with proofs omitted</summary>

```lean
namespace K1.Gpd.GpdFam
variable {G H : Groupoid}

theorem absurd_subst (M : GpdFam (emptyTy G).ext) (e : (emptyTy G).Section) (F : H ⥤ G) :
    (absurd M e).reindex F = absurd (M.reindex ((emptyTy G).lift F)) (e.reindex F)

theorem elimUnit_beta (M : GpdFam (unitTy G).ext)
    (b : (M.reindex ((unitTy G).diag (triv G))).Section) :
    elimUnit M b (triv G) = b

theorem elimUnit_subst (M : GpdFam (unitTy G).ext)
    (b : (M.reindex ((unitTy G).diag (triv G))).Section) (t : (unitTy G).Section) (F : H ⥤ G) :
    (elimUnit M b t).reindex F =
      elimUnit (M.reindex ((unitTy G).lift F)) (b.reindex F) (t.reindex F)

variable (M : GpdFam (natTy G).ext) (b : (atNat M (lit G 0)).Section)
  (s : (StepTy M).Section)

theorem elimNat_zero : elimNat M b s (lit G 0) = b

theorem elimNat_succ (n : (natTy G).Section) :
    elimNat M b s (succ n) = stepAt M s n (elimNat M b s n)

theorem iter_subst (F : H ⥤ G) (k : Nat) :
    (iter M b s k).reindex F =
      iter (M.reindex ((natTy G).lift F)) (b.reindex F)
        (s.reindex (M.lift ((natTy G).lift F))) k

theorem elimNat_subst (n : (natTy G).Section) (F : H ⥤ G) :
    (elimNat M b s n).reindex F =
      elimNat (M.reindex ((natTy G).lift F)) (b.reindex F)
        (s.reindex (M.lift ((natTy G).lift F))) (n.reindex F)

end K1.Gpd.GpdFam

namespace K1.Gpd.Univ

theorem embed_id (i : Fin 2) : embed (Fin.le_refl i) = Functor.id (GpdU i)

theorem embed_comp {i j k : Fin 2} (h : i ≤ j) (g : j ≤ k) :
    (embed h).comp (embed g) = embed (Fin.le_trans h g)

theorem cumulative {i j : Fin 2} (h : i ≤ j) :
    (readCode j).reindex (embed h) = readCode i

variable (v : Nat → Nat) (a b : Level)

theorem rank_max (ha : a.eval v < 2) (hb : b.eval v < 2) :
    (rank v (a.max b) (by rw [Level.eval_max]; omega)).val =
      max (rank v a ha).val (rank v b hb).val

theorem rank_succ (h : a.succ.eval v < 2) :
    (rank v a.succ h).val = a.eval v + 1

theorem sort_succ (h : a.succ.eval v < 2) :
    ∃ c : (GpdU (rank v a.succ h)).Obj,
      (readCode (rank v a.succ h)).fibre c = U ∧ a.eval v = 0

theorem rank_subst (σ : Nat → Level) (h : (a.subst σ).eval v < 2) :
    rank v (a.subst σ) h =
      rank (fun i => (σ i).eval v) a (by rwa [← Level.eval_subst])

theorem lower_closure {G : Groupoid} (c : G ⥤ GpdU 0)
    (d : (decode (c.comp lower)).ext ⥤ GpdU 0) :
    let A := decode (c.comp lower)
    let B := decode (d.comp lower)
    ∃ p s : G ⥤ GpdU 0,
      decode (p.comp lower) = A.PiTy B ∧ decode (s.comp lower) = A.SigmaTy B

theorem small_decode {G : Groupoid} (A : GpdFam.{_,0} G) :
    (readCode 0).reindex (smallCode A) = (readCode 1).reindex ((smallCode A).comp promote)

theorem large_decode {G : Groupoid} (A : GpdFam.{_,1} G) :
    (readCode 1).reindex (classify A) = A

theorem upper_closure {G : Groupoid} {i j : Fin 2} (c : G ⥤ GpdU i)
    (d : ((readCode i).reindex c).ext ⥤ GpdU j) (h : max i.val j.val = 1) :
    let A := (readCode i).reindex c
    let B := (readCode j).reindex d
    ∃ p s : G ⥤ GpdU ⟨max i.val j.val, by omega⟩,
      (readCode ⟨max i.val j.val, by omega⟩).reindex p = A.PiTy B ∧
      (readCode ⟨max i.val j.val, by omega⟩).reindex s = A.SigmaTy B

end K1.Gpd.Univ

namespace K1.Gpd.Interp
open GpdFam

theorem lookup {Γ i S m} (h : Slot Γ i S m) : Γ.raw[i]? = some S

theorem typed {Γ D T} {e m} (h : Denotes D Γ e T m) : HasType D Γ.raw e T

variable {Γ Δ : Scope} {D : Signature} {A : Small Γ} {T : Expr}

theorem decode_sort : (Univ.readCode 1).reindex (sortCode Γ) = sortFam Γ

theorem quote_subst (F : Δ.ctx ⥤ Γ.ctx) :
    (quoteTy A).reindex F = quoteTy (Γ := Δ) (A.reindex F)

theorem code_beta : Univ.decode ((sortFam Γ).diag (quoteTy A) |>.comp (generic Γ)) = A

theorem var_beta {e} {a : A.Section} (h : Denotes D Γ e T (.tm A a)) :
    Denotes D Γ ((Expr.Var 0).subst [e]) T
      (Meaning.pull (Γ := extend Γ T A) (A.diag a) (.tm _ A.var))

theorem flat_subst {e m} (h : Denotes D Γ e T m) (he : Flat e)
    {args} {F : Δ.ctx ⥤ Γ.ctx} (ρ : Realizes D Γ Δ F args) :
    Denotes D Δ (e.subst args) (T.subst args) (m.pull F)

theorem flat_beta {u e x S} {B : GpdFam.{1,0} A.ext} {b : B.Section} {a : A.Section}
    (t : Denotes D Γ T (.Sort u) (.ty A))
    (body : Denotes D (extend Γ T A) e S (.tm B b))
    (arg : Denotes D Γ x T (.tm A a)) (he : Flat e)
    (ρ : Realizes D (extend Γ T A) Γ (A.diag a) [x]) :
    let m := Meaning.tm (Γ := Γ) _ (A.app B (A.lam B b) a)
    Denotes D Γ (.App (.Lam T e) x) (S.subst [x]) m ∧
    Denotes D Γ (e.subst [x]) (S.subst [x]) m

namespace Test

theorem loop_type :
    Denotes D points (.Id (.Var 1) (.Var 0) (.Var 0)) (.Sort .zero) (.ty L)

theorem loop_context (h : Valid D .zero) : Context D loops

theorem k_type : Denotes D loops kGoal (.Sort .zero) (.ty KFam)

theorem no_k_section : ¬ Nonempty KFam.Section

theorem twice_context (h : Valid D .zero) : Context D twice

theorem uip_type : Denotes D twice uipGoal (.Sort .zero) (.ty UIPFam)

theorem no_uip_section : ¬ Nonempty UIPFam.Section

end Test

end K1.Gpd.Interp
```

</details>

### Substitution and computation

`Scope.history` records which family was used at each term extension so
that slot inversion can recover the projection. For simultaneous replacement
the proof first treats weakening as replacement with no arguments and a
positive shift. It uses weakening to lift realized arguments under binders.
`denotes_subst` covers **every constructor of Denotes**. Id and Refl
substitute componentwise. Π, Σ and lambda increase the cutoff in the body.
Application, pairing and second projection use commutation with single
substitution. `diag_realizes` supplies the required slot proofs for beta.

`beta` and `pair_beta` identify the sections for redexes and contracta.
The second projection retains the type indexed by the first projection.
`fresh_app` interprets application to a fresh variable by uncurrying and
`eta` reabstracts with the original section. The two extensionality lemmas
assume equality of the semantic observations (heterogeneous equality for
second projections). They do not infer this equality from an arbitrary Conv.

### Explicit eliminator rules

For J the motive is λ y : T. λ p : Id T x y. M, with the outer variables
shifted under y. Even on loops, the motive is checked with **both** fresh
variables. `j_specialize` substitutes the endpoint under the path binder,
then the path. `j_sound` builds the actual Direct.j rule, including the
change of type for the reflexive branch. It converts the specialized motive
to the raw double application and supplies the section `runJ` obtained by
pulling back `depJ` at (y,p). `j_beta` checks Step.j and identifies that
section with the branch. `j_motive_subst` lifts a realized substitution
twice. `j_subst` checks the raw expression and reindexing of the resulting
section along any functor.

Empty and Nat use explicit lambda motives. The Nat step is a double
lambda over the predecessor and the induction hypothesis. Its body has
the beta-reduced successor type `stepResult M`. A typed conversion under
both products relates this to K1's `natStep`. The zero and successor
theorems cover constructors and literals. For an expression representing
the recursive section, `nat_succ` also interprets the twice-substituted
step body. K1 has no separate Unit eliminator expression.

### Syntactic independence for Core.Deriv

`Core.Deriv X R e a` is an inductive judgment on syntax. X gives the raw
atomic types and R the available open terms. Its rules include lookup
through arbitrary local binders, nondependent Π and Σ with introduction
and elimination, Unit with Triv, Empty formation, and Nat with zero,
literals and successor. Atomic types may depend on the ambient context.
`Core.Model` interprets the atomic types and the given terms. Under that
hypothesis `Core.sound` constructs a section with a `Core.Full` proof by
induction on Deriv, and `Core.hasType` embeds the derivation into K1.

For the two instances, the atoms are the carrier, its loop type and every
identity type between named loops. The givens are the point, the loops
(including reflexivity), and reflexivity at each loop. The K instance names
p and refl. The UIP instance names p, q and refl. The targets erase to
`kGoal` and `uipGoal` respectively. The proofs construct the models and
apply `no_k_section` and `no_uip_section`. Both conclusions quantify over
all expressions and have **no semantic premises**. A positive example
derives a diagonal identity via weakening, abstraction and application.

The syntax also forms `loopsAt A` (Π x : A, Id A x x) and `bundle A`
(Σ x : A, Id A x x) recursively at any core type A. `reflexive` introduces
the reflexivity function. `packLoop` pairs x with f x and `base` projects
the point. `pathRec` eliminates f x at a given x using both J binders.
`iterate` binds the predecessor and recursive result, and `escape` eliminates
Empty. All three use constant motives in `Deriv`. `K1.GpdFull` checks
Nat recursion inside J with a dependent pair supplying the counter, and
Empty elimination under successor and lambda.

### Exact statements of the preceding 25 theorems with the revised Core.sound

<details>
<summary>Show the Lean declarations with proofs omitted</summary>

```lean
namespace K1.Gpd.Interp
open GpdFam
variable {Γ Δ : Scope} {D : Signature} {A : Small Γ} {T : Expr}

theorem weaken {e S m} (h : Denotes D Γ e S m) :
    Denotes D (extend Γ T A) (e.shift 1 0) (S.shift 1 0) (m.pull A.proj)

theorem denotes_subst {e m} (h : Denotes D Γ e T m)
    {args} {F : Δ.ctx ⥤ Γ.ctx} (ρ : Realizes D Γ Δ F args) :
    Denotes D Δ (e.subst args) (T.subst args) (m.pull F)

theorem diag_realizes {x} {a : A.Section} (arg : Denotes D Γ x T (.tm A a)) :
    Realizes D (extend Γ T A) Γ (A.diag a) [x]

theorem beta {u e x S} {B : GpdFam.{1,0} A.ext} {b : B.Section} {a : A.Section}
    (t : Denotes D Γ T (.Sort u) (.ty A))
    (body : Denotes D (extend Γ T A) e S (.tm B b))
    (arg : Denotes D Γ x T (.tm A a)) :
    let m := Meaning.tm (Γ := Γ) _ (A.app B (A.lam B b) a)
    Denotes D Γ (.App (.Lam T e) x) (S.subst [x]) m ∧
    Denotes D Γ (e.subst [x]) (S.subst [x]) m

theorem pair_beta {u S x y} {B : GpdFam.{1,0} A.ext}
    {a : A.Section} {b : (B.reindex (A.diag a)).Section}
    (t : Denotes D Γ (.Sigma T S) (.Sort u) (.ty (A.SigmaTy B)))
    (hx : Denotes D Γ x T (.tm A a)) (hy : Denotes D Γ y (S.subst [x]) (.tm _ b)) :
    let p := Expr.Pair (.Sigma T S) x y
    Denotes D Γ (.Fst p) T (.tm A a) ∧
    Denotes D Γ (.Snd p) (S.subst [.Fst p]) (.tm _ b)

theorem fresh_app {S f} {B : GpdFam.{1,0} A.ext} {g : (A.PiTy B).Section}
    (hf : Denotes D Γ f (.Pi T S) (.tm _ g)) :
    Denotes D (extend Γ T A) (fresh f) S (.tm B (A.unlam B g))

theorem eta {u S f} {B : GpdFam.{1,0} A.ext} {g : (A.PiTy B).Section}
    (ht : Denotes D Γ T (.Sort u) (.ty A))
    (hf : Denotes D Γ f (.Pi T S) (.tm _ g)) :
    Denotes D Γ (.Lam T (fresh f)) (.Pi T S) (.tm _ g)

theorem pi_eta {S f g} {B : GpdFam.{1,0} A.ext} {s t : (A.PiTy B).Section}
    (hf : Denotes D Γ f (.Pi T S) (.tm _ s)) (hg : Denotes D Γ g (.Pi T S) (.tm _ t))
    (e : A.unlam B s = A.unlam B t) :
    Denotes D Γ f (.Pi T S) (.tm _ t) ∧ Denotes D Γ g (.Pi T S) (.tm _ s)

theorem sigma_eta {S p q} {B : GpdFam.{1,0} A.ext} {s t : (A.SigmaTy B).Section}
    (hp : Denotes D Γ p (.Sigma T S) (.tm _ s)) (hq : Denotes D Γ q (.Sigma T S) (.tm _ t))
    (e : A.fst B s = A.fst B t) (d : HEq (A.snd B s) (A.snd B t)) :
    Denotes D Γ p (.Sigma T S) (.tm _ t) ∧ Denotes D Γ q (.Sigma T S) (.tm _ s)
section
variable {x y p M : Expr} {u v : Level} {a b : A.Section}
  {r : (pathTy A a b).Section} {C : GpdFam.{1,0} (A.Id a).ext}

theorem j_specialize (hm : Denotes D (telescope Γ T x A a) M (.Sort v) (.ty C))
    (hy : Denotes D Γ y T (.tm A b)) (hp : Denotes D Γ p (.Id T x y) (.tm _ r)) :
    Denotes D Γ (specialize M y p) (.Sort v) (.ty (C.reindex (point A a b r)))
variable {z : Expr} {c : (C.reindex (A.introId a)).Section}

theorem j_sound (ht : Denotes D Γ T (.Sort u) (.ty A))
    (hx : Denotes D Γ x T (.tm A a)) (hm : Denotes D (telescope Γ T x A a) M (.Sort v) (.ty C))
    (hz : Denotes D Γ z (specialize M x (.Refl T x)) (.tm _ c))
    (hy : Denotes D Γ y T (.tm A b)) (hp : Denotes D Γ p (.Id T x y) (.tm _ r)) :
    let m := motive T x M
    let R := Expr.App (.App m y) p
    HasType D Γ.raw (.J m z p) R ∧ Conv D Γ.raw (.Sort v) (specialize M y p) R ∧
    Denotes D Γ (specialize M y p) (.Sort v) (.ty (C.reindex (point A a b r))) ∧
    Nonempty (C.reindex (point A a b r)).Section

theorem j_beta (ht : Denotes D Γ T (.Sort u) (.ty A))
    (hx : Denotes D Γ x T (.tm A a)) (hm : Denotes D (telescope Γ T x A a) M (.Sort v) (.ty C))
    (hz : Denotes D Γ z (specialize M x (.Refl T x)) (.tm _ c)) :
    HasType D Γ.raw (.J (motive T x M) z (.Refl T x))
      (.App (.App (motive T x M) x) (.Refl T x)) ∧
    Step D (.J (motive T x M) z (.Refl T x)) z ∧
    Denotes D Γ z (specialize M x (.Refl T x)) (.tm _ (runJ C c a (A.refl a)))

theorem j_motive_subst (hm : Denotes D (telescope Γ T x A a) M (.Sort v) (.ty C))
    {args F} (ρ : Realizes D Γ Δ F args) :
    Denotes D (telescope Δ (T.subst args) (x.subst args) (A.reindex F) (a.reindex F))
      (M.subst args 2) (.Sort v) (.ty (C.reindex (A.liftId a F)))

theorem j_subst {args : List Expr} (F : Δ.ctx ⥤ Γ.ctx) :
    (Expr.J (motive T x M) z p).subst args =
      .J (motive (T.subst args) (x.subst args) (M.subst args 2)) (z.subst args) (p.subst args) ∧
    (runJ C c b r).reindex F =
      runJ (Γ := Δ) (A := A.reindex F) (a := a.reindex F)
        (C.reindex (A.liftId a F)) (c.reindex F) (b.reindex F) (r.reindex F)
end
namespace Core
variable {ι : Type}
variable {X : ι → Expr} {R : Expr → Ty ι → Prop} {V : ι → Small Γ}

theorem formation (h : Model D Γ X R V) (a : Ty ι) :
    Denotes D Γ (a.raw X) (.Sort a.level) (.ty (a.den V))

theorem sound {e a} (d : Deriv X R e a) (h : Model D Γ X R V) :
    ∃ s : (Ty.den V a).Section, Full D Γ e (a.raw X) (.tm _ s)

theorem hasType {e a} (d : Deriv X R e a) (h : Model D Γ X R V) :
    HasType D Γ.raw e (a.raw X)
end Core
namespace Test
open Core
variable {ι : Type}

theorem no_k_deriv (e : Expr) :
    ¬ Deriv kNames.raw (Given kNames) e (.atom (.eq false true))

theorem no_uip_deriv (e : Expr) :
    ¬ Deriv uipNames.raw (Given uipNames) e (.atom (.eq .left .right))
end Test
section
variable {M z s n : Expr} {v : Level}
  {C : GpdFam.{1,0} (natTy Γ.ctx).ext}

theorem nat_step_type (hm : Denotes D (natScope Γ) M (.Sort v) (.ty C)) :
    Denotes D (stepScope Γ M C) (stepResult M) (.Sort v) (.ty (StepTy C))
variable {b : (atNat C (lit Γ.ctx 0)).Section} {t : (StepTy C).Section}
  {k : (natTy Γ.ctx).Section}

theorem nat_sound (hm : Denotes D (natScope Γ) M (.Sort v) (.ty C))
    (hz : Denotes D Γ z (M.subst [.Zero]) (.tm _ b))
    (hs : Denotes D (stepScope Γ M C) s (stepResult M) (.tm _ t))
    (hn : Denotes D Γ n .Nat (.tm _ k)) :
    let m := Expr.Lam .Nat M
    HasType D Γ.raw (.ElimNat m z (stepTerm M s) n) (.App m n) ∧
    Conv D Γ.raw (.Sort v) (.App m n) (M.subst [n]) ∧
    Denotes D Γ (M.subst [n]) (.Sort v) (.ty (atNat C k)) ∧ Nonempty (atNat C k).Section

theorem nat_zero (hm : Denotes D (natScope Γ) M (.Sort v) (.ty C))
    (hs : Denotes D (stepScope Γ M C) s (stepResult M) (.tm _ t))
    (hz : Denotes D Γ z (M.subst [.Zero]) (.tm _ b)) :
    let m := Expr.Lam .Nat M
    HasType D Γ.raw (.ElimNat m z (stepTerm M s) .Zero) (.App m .Zero) ∧
    HasType D Γ.raw (.ElimNat m z (stepTerm M s) (.NatLit 0)) (.App m (.NatLit 0)) ∧
    Step D (.ElimNat m z (stepTerm M s) .Zero) z ∧
    Step D (.ElimNat m z (stepTerm M s) (.NatLit 0)) z ∧
    Denotes D Γ z (M.subst [.Zero]) (.tm _ (elimNat C b t (lit Γ.ctx 0)))

theorem nat_succ (hm : Denotes D (natScope Γ) M (.Sort v) (.ty C))
    (hn : Denotes D Γ n .Nat (.tm _ k))
    (hs : Denotes D (stepScope Γ M C) s (stepResult M) (.tm _ t))
    (hz : Denotes D Γ z (M.subst [.Zero]) (.tm _ b)) :
    let recursor := Expr.ElimNat (.Lam .Nat M) z (stepTerm M s)
    HasType D Γ.raw (recursor (.Succ n)) (.App (.Lam .Nat M) (.Succ n)) ∧
    Step D (recursor (.Succ n)) (.App (.App (stepTerm M s) n) (recursor n)) ∧
    elimNat C b t (succ k) = stepAt C t k (elimNat C b t k) ∧
    ∀ i, Denotes D Γ i (M.subst [n]) (.tm _ (elimNat C b t k)) →
      Denotes D Γ (specialize s n i) (specialize (stepResult M) n i)
        (.tm _ (elimNat C b t (succ k)))

theorem nat_lit_succ (j : Nat) (hm : Denotes D (natScope Γ) M (.Sort v) (.ty C))
    (hs : Denotes D (stepScope Γ M C) s (stepResult M) (.tm _ t))
    (hz : Denotes D Γ z (M.subst [.Zero]) (.tm _ b)) :
    let recursor := Expr.ElimNat (.Lam .Nat M) z (stepTerm M s)
    HasType D Γ.raw (recursor (.NatLit (j+1))) (.App (.Lam .Nat M) (.NatLit (j+1))) ∧
    Step D (recursor (.NatLit (j+1))) (.App (.App (stepTerm M s) (.NatLit j)) (recursor (.NatLit j))) ∧
    elimNat C b t (lit Γ.ctx (j+1)) = stepAt C t (lit Γ.ctx j) (elimNat C b t (lit Γ.ctx j))
end

theorem empty_sound {M e v} {C : GpdFam.{1,0} (emptyTy Γ.ctx).ext}
    {a : (emptyTy Γ.ctx).Section} (hu : Valid D .zero)
    (hm : Denotes D (extend Γ (.Empty .zero) (emptyTy Γ.ctx)) M (.Sort v) (.ty C))
    (he : Denotes D Γ e (.Empty .zero) (.tm _ a)) :
    let m := Expr.Lam (.Empty .zero) M
    HasType D Γ.raw (.ElimEmpty m e) (.App m e) ∧
    Conv D Γ.raw (.Sort v) (.App m e) (M.subst [e]) ∧
    Denotes D Γ (M.subst [e]) (.Sort v) (.ty (C.reindex ((emptyTy Γ.ctx).diag a))) ∧
    Nonempty (C.reindex ((emptyTy Γ.ctx).diag a)).Section
end K1.Gpd.Interp
```

</details>

### Recursive interpretation and conversion

`Core.Full D Γ e T m` is an inductive graph indexed by a scope and a
meaning. Π and Σ use arbitrary small families over comprehension. Id
accepts any two interpreted sections of the same family. Refl and the
J, Nat and Empty eliminators return terms in the same graph, so motives,
branches and scrutinees can contain eliminators. The result types are the
specialized motives. The rules require raw K1 conversion paths for branch
and result types and a typing premise for the J binder. The derived rules
`Full.emptyRec`, `Full.natRec` and `Full.pathRec` discharge all of these
premises for recursive `Full` inputs. `Core.sound` uses these rules directly. `Full.ofDenotes` embeds
the old graph and `Full.hasType` forgets the semantic indices.

`Endpoint` generates comparisons by reflexivity, literal zero and successor,
term β, symmetry and composition. `Change` generates small type conversions
by reflexivity, type β, Id endpoint comparisons, Π and Σ codomain
congruence at fixed domain, symmetry and composition. The β rules use
`Denotes` and its substitution theorem. The proofs produce raw `Conv`
paths together with section or family equalities. `Full.convert` transports
the section with heterogeneous equality to the original. A checked example
changes both endpoints of Id from literal zero to Zero.

### Substitution and reconstruction

`Full.weaken` and `Full.subst` preserve the whole graph. For a term,
`Meaning.pull F (.tm A a)` gives `.tm (A.reindex F) (a.reindex F)`.
`Full.subst` retains its `Realizes` interface. The stronger
`Full.substFull` accepts arbitrary `Full` images, including eliminators and
converted terms. `Full.instantiate` specializes it to one binder. The
example in `GpdFull` substitutes an Empty elimination into the endpoint
evidence for a conversion of Refl.

The proof first derives weakening using the old slot images. It then
lifts arbitrary graph images under binders using that weakening.
`Change.subst` still takes `Denotes` images. For arbitrary images, the proof
extracts equality of the families and a `StableConv` path from `Change`.
Such a path gives a raw comparison after every composed replacement whose
slot images stay typed under extra context prefixes. `Full.cast` reuses
the very same family and section along a stable small type conversion.
`StableConv.substFull` composes the assignments.

`EqualTerm` pairs stability with section equality and `EqualType` pairs it
with family equality. The rules include β on full inputs, Π and Σ η,
and congruences. A change of domain syntax requires the same semantic
domain and a right codomain checked in the new context. Dependent
argument change and second projection need a stable comparison of the
result types. Σ η takes heterogeneous equality of the second projections.
`StableConv.ofConv` handles finite raw paths in either direction for any
indexed relation R given a proof that each typed edge is stable and
preserves R both ways, plus stable reflexivity at the end.

For raw typing, `Full.subst_hasType` permits **Full** images at every slot.
The proof checks images under arbitrary extra context prefixes and composes
replacements. It can therefore instantiate a motive after substituting the
ambient context. It rebuilds the typed β steps for Empty, Nat and J.
`Full.small_level` fixes the level of the Empty motive. No general
substitution lemma for `Conv` is assumed. `Full.beta` uses this argument
with an arbitrary interpreted body and argument.

`Full.recover_var` starts with a raw variable judgment in an interpreted
context. It reconstructs the original semantic slot and isolates the final
type comparison as `TypeMatch`. It does not transport along an arbitrary
raw comparison.

`Full.recover` recursively inverts `HasType` for a `Ready` tree. It
returns `Recovered`, namely a graph at some U and a `TypeMatch` from U
to the requested type. The tree covers variables in interpreted contexts,
Nat, Zero, literals, Π, Σ, λ, application, pairs, both projections, Id
and Refl. `CodeAt` requires the recovered sort and a type meaning.
`TermAt` requires a term meaning and either literal type agreement or a
stable small comparison. Their predicates specify local constraints,
including the Π or Σ shape and alignment of arguments with the domain.
The fresh application case needs typing of the shifted function and
a pair needs a syntactic sum annotation and component typings at that
sum, even if the raw comparison chose a different sum.
`Full.recoverAt` uses `InFamily` to fix the final family. The two
`exclude_*_ready` results accept a typed representative with these
obligations after specialization.

### Closed schemas and theorem statements

`kSchema` quantifies over A : Sort 0, x : A and p : Id A x x and asserts
Id (Id A x x) p (Refl A x). `uipSchema` quantifies over A, x, y and parallel
paths p and q from x to y and asserts their identity. Specialization uses
K1 typing directly. UIP takes x as the second endpoint before introducing
p and q. The two exclusions now ask for coverage only on that particular
specialization of f. The output may be a different term, such as a normal
form. The left disjunct accepts the old syntax-only certificate. The right
accepts a `Full` term at any type connected to the goal by `Change`.
At the goal itself use `.same k_type` or `.same uip_type`. The function
refutations stop at `points`, after identifying the UIP endpoints and
before supplying any loops.

The level calculation used in conversion follows directly from the
definition of level maximum.

```lean
namespace K1.Level
theorem max_zero_zero : Level.zero.max .zero = .zero
end K1.Level

namespace K1.Gpd.Interp
open GpdFam
namespace Core
variable {Γ : Scope} {D : Signature} {T S e : Expr} {A B : Small Γ} {m : Meaning Γ}
namespace Dependent
theorem endpoint_sound {x y a b} (h : Endpoint D Γ T A x a y b) :
    Conv D Γ.raw T x y ∧ a = b

theorem change_sound (h : Change D Γ T A S B) :
    Conv D Γ.raw (.Sort .zero) T S ∧ A = B

theorem move_coherent (h : Change D Γ T A S B) (a : A.Section) :
    HEq (move h a) a

variable {Δ : Scope} {F : Δ.ctx ⥤ Γ.ctx}
theorem Change.subst (h : Change D Γ T A S B) {args} (ρ : Realizes D Γ Δ F args) :
    Change D Δ (T.subst args) (A.reindex F) (S.subst args) (B.reindex F)

theorem move_reindex {U V} (h : Change D Γ T A S B)
    (k : Change D Δ U (A.reindex F) V (B.reindex F)) (a : A.Section) :
    (move h a).reindex F = move k (a.reindex F)
end Dependent
open Dependent

theorem Full.hasType (h : Full D Γ e T m) : HasType D Γ.raw e T

theorem Full.convert {A B : Small Γ} {a : A.Section} {S}
    (h : Full D Γ e T (.tm A a)) (c : Change D Γ T A S B) :
    ∃ b : B.Section, Full D Γ e S (.tm B b) ∧ HEq b a

theorem Full.ofDenotes (h : Denotes D Γ e T m) : Full D Γ e T m

theorem Full.small_level {u} {A : Small Γ} (h : Full D Γ e (.Sort u) (.ty A)) :
    u = Level.zero

section
variable {M z s n p x y : Expr} {u : Level}
theorem Full.emptyRec {C : GpdFam.{1,0} (emptyTy Γ.ctx).ext}
    {a : (emptyTy Γ.ctx).Section} (v : Valid D .zero)
    (hm : Full D (extend Γ (.Empty .zero) (emptyTy Γ.ctx)) M (.Sort u) (.ty C))
    (he : Full D Γ e (.Empty .zero) (.tm _ a)) :
    Full D Γ (.ElimEmpty (.Lam (.Empty .zero) M) e) (M.subst [e])
      (.tm _ (GpdFam.absurd C a))

theorem Full.natRec {C : GpdFam.{1,0} (natTy Γ.ctx).ext}
    {b : (atNat C (GpdFam.lit Γ.ctx 0)).Section} {t : (StepTy C).Section}
    {k : (natTy Γ.ctx).Section}
    (hm : Full D (natScope Γ) M (.Sort .zero) (.ty C))
    (hz : Full D Γ z (M.subst [.Zero]) (.tm _ b))
    (hs : Full D (stepScope Γ M C) s (stepResult M) (.tm _ t))
    (hn : Full D Γ n .Nat (.tm _ k)) :
    Full D Γ (.ElimNat (.Lam .Nat M) z (stepTerm M s) n) (M.subst [n])
      (.tm _ (GpdFam.elimNat C b t k))

theorem Full.pathRec {A : Small Γ} {a b : A.Section} {r : (pathTy A a b).Section}
    {C : GpdFam.{1,0} (A.Id a).ext} {c : (C.reindex (A.introId a)).Section}
    (ht : Full D Γ T (.Sort u) (.ty A)) (hx : Full D Γ x T (.tm A a))
    (hm : Full D (telescope Γ T x A a) M (.Sort .zero) (.ty C))
    (hz : Full D Γ z (specialize M x (.Refl T x)) (.tm _ c))
    (hy : Full D Γ y T (.tm A b)) (hp : Full D Γ p (.Id T x y) (.tm _ r)) :
    Full D Γ (.J (motive T x M) z p) (specialize M y p) (.tm _ (runJ C c b r))
end

section
variable {Δ : Scope}
theorem Full.weaken {S} (h : Full D Γ e S m) :
    Full D (extend Γ T A) (e.shift 1 0) (S.shift 1 0) (m.pull A.proj)

theorem Full.subst (h : Full D Γ e T m)
    {args} {F : Δ.ctx ⥤ Γ.ctx} (ρ : Realizes D Γ Δ F args) :
    Full D Δ (e.subst args) (T.subst args) (m.pull F)

theorem Full.subst_hasType (h : Full D Γ e T m) {args : List Expr}
    {F : Δ.ctx ⥤ Γ.ctx}
    (ρ : ∀ {i S n}, Slot Γ i S n →
      Full D Δ ((Expr.Var i).subst args) ((S.shift (i+1) 0).subst args) (n.pull F)) :
    HasType D Δ.raw (e.subst args) (T.subst args)

theorem Full.fresh_app {f} {B : GpdFam.{1,0} A.ext} {g : (A.PiTy B).Section}
    (hf : Full D Γ f (.Pi T S) (.tm _ g)) :
    Full D (extend Γ T A) (fresh f) S (.tm B (A.unlam B g))

theorem Full.beta {x u} {B : GpdFam.{1,0} A.ext} {b : B.Section} {a : A.Section}
    (ht : Full D Γ T (.Sort u) (.ty A))
    (he : Full D (extend Γ T A) e S (.tm B b)) (hx : Full D Γ x T (.tm A a)) :
    Conv D Γ.raw (S.subst [x]) (.App (.Lam T e) x) (e.subst [x])

theorem Full.recover_var {i} (ctx : Context D Γ) (h : HasType D Γ.raw (.Var i) T) :
    ∃ S m, Full D Γ (.Var i) S m ∧ TypeMatch D Γ.raw S T
end
end Core
namespace Test
open Core
variable {D : Signature} {f : Expr}

theorem specialize_k (h : HasType D [] f kSchema) :
    HasType D loops.raw (fresh (fresh (fresh f))) kGoal

theorem specialize_uip (h : HasType D [] f uipSchema) :
    HasType D twice.raw (fresh (atLoops f)) uipGoal

theorem no_k_full (e : Expr) :
    ¬ ∃ a : KFam.Section, Full D loops e kGoal (.tm KFam a)

theorem no_uip_full (e : Expr) :
    ¬ ∃ a : UIPFam.Section, Full D twice e uipGoal (.tm UIPFam a)

abbrev loopDomain := Expr.Id (.Var 1) (.Var 0) (.Var 0)
abbrev nextDomain := Expr.Id (.Var 2) (.Var 1) (.Var 1)

theorem no_k_function (e : Expr) :
    ¬ ∃ g : (L.PiTy KFam).Section,
      Full D points e (.Pi loopDomain kGoal) (.tm _ g)

theorem no_uip_function (e : Expr) :
    ¬ ∃ g : (L.PiTy ((L.reindex L.proj).PiTy UIPFam)).Section,
      Full D points e (.Pi loopDomain (.Pi nextDomain uipGoal)) (.tm _ g)

def Covers (D : Signature) (Γ : Scope) (e T : Expr) (A : Small Γ) :=
  ∃ (S : Expr) (B : Small Γ) (b : B.Section), Full D Γ e S (.tm B b) ∧ Dependent.Change D Γ S B T A

theorem exclude_k
    (cover : HasType D loops.raw (fresh (fresh (fresh f))) kGoal →
      ∃ t, Deriv kNames.raw (Given kNames) t (.atom (.eq false true)) ∨
        Covers D loops t kGoal KFam) :
    ¬ HasType D [] f kSchema

theorem exclude_uip
    (cover : HasType D twice.raw (fresh (atLoops f)) uipGoal →
      ∃ t, Deriv uipNames.raw (Given uipNames) t (.atom (.eq .left .right)) ∨
        Covers D twice t uipGoal UIPFam) :
    ¬ HasType D [] f uipSchema
end Test
end K1.Gpd.Interp
```

### New theorem statements since 260

These signatures use the implicit section variables of the source files.
The comparison rules live in `Core.Dependent`, the final two results in
`Test`, and the other results in `Core`.

```lean
theorem Full.substFull (h : Full D Γ e T m) {args : List Expr} {F : Δ.ctx ⥤ Γ.ctx}
    (ρ : ∀ {i S n}, Slot Γ i S n →
      Full D Δ ((Expr.Var i).subst args) ((S.shift (i+1) 0).subst args) (n.pull F)) :
    Full D Δ (e.subst args) (T.subst args) (m.pull F)

theorem Full.instantiate {x} {a : A.Section} {n : Meaning (extend Γ T A)}
    (body : Full D (extend Γ T A) e S n) (arg : Full D Γ x T (.tm A a)) :
    Full D Γ (e.subst [x]) (S.subst [x]) (n.pull (A.diag a))

theorem StableConv.raw (h : StableConv D Γ T x y) : Conv D Γ.raw T x y

theorem StableConv.substFull (h : StableConv D Γ T x y) {args : List Expr} {F : Δ.ctx ⥤ Γ.ctx}
    (ρ : ∀ {i S n}, Slot Γ i S n →
      Full D Δ ((Expr.Var i).subst args) ((S.shift (i+1) 0).subst args) (n.pull F)) :
    StableConv D Δ (T.subst args) (x.subst args) (y.subst args)

theorem StableConv.ofConv {I : Type _} (R : Expr → I → Prop)
    (edge : ∀ {v w}, HasType D Γ.raw v T → HasType D Γ.raw w T → Edge D Γ.raw T v w →
      StableConv D Γ T v w ∧ ∀ i, R v i ↔ R w i)
    (h : Conv D Γ.raw T x y) (base : StableConv D Γ T y y) :
    StableConv D Γ T x y ∧ ∀ i, R x i ↔ R y i

theorem Endpoint.stable (h : Endpoint D Γ T A x a y b) : EqualTerm D Γ T A x a y b

theorem Change.stable {B} (h : Change D Γ T A S B) : EqualType D Γ T A S B

theorem EqualType.convert {B} (h : EqualType D Γ T A S B) (d : Full D Γ e T (.tm A a)) :
    ∃ b : B.Section, Full D Γ e S (.tm B b) ∧ HEq b a

theorem EqualType.symm {B} (h : EqualType D Γ T A S B) : EqualType D Γ S B T A

theorem EqualType.trans {B U C} (h : EqualType D Γ T A S B) (k : EqualType D Γ S B U C) :
    EqualType D Γ T A U C

theorem EqualType.beta {B : GpdFam.{1,0} A.ext} (t : Full D Γ T (.Sort .zero) (.ty A))
    (body : Full D (extend Γ T A) S (.Sort .zero) (.ty B)) (arg : Full D Γ x T (.tm A a)) :
    EqualType D Γ (.App (.Lam T S) x) (B.reindex (A.diag a))
      (S.subst [x]) (B.reindex (A.diag a))

theorem EqualType.pi {U B C} (h : EqualType D (extend Γ T A) S B U C)
    (t : Full D Γ T (.Sort .zero) (.ty A)) :
    EqualType D Γ (.Pi T S) (A.PiTy B) (.Pi T U) (A.PiTy C)

theorem EqualType.sigma {U B C} (h : EqualType D (extend Γ T A) S B U C)
    (t : Full D Γ T (.Sort .zero) (.ty A)) :
    EqualType D Γ (.Sigma T S) (A.SigmaTy B) (.Sigma T U) (A.SigmaTy C)

theorem EqualType.piDomain {R U B C} (d : EqualType D Γ T A R A)
    (h : EqualType D (extend Γ T A) S B U C)
    (r : Full D (extend Γ R A) U (.Sort .zero) (.ty C)) :
    EqualType D Γ (.Pi T S) (A.PiTy B) (.Pi R U) (A.PiTy C)

theorem EqualType.sigmaDomain {R U B C} (d : EqualType D Γ T A R A)
    (h : EqualType D (extend Γ T A) S B U C)
    (r : Full D (extend Γ R A) U (.Sort .zero) (.ty C)) :
    EqualType D Γ (.Sigma T S) (A.SigmaTy B) (.Sigma R U) (A.SigmaTy C)

theorem EqualTerm.same (d : Full D Γ x T (.tm A a)) : EqualTerm D Γ T A x a x a

theorem EqualTerm.symm (h : EqualTerm D Γ T A x a y b) : EqualTerm D Γ T A y b x a

theorem EqualTerm.trans (h : EqualTerm D Γ T A x a y b) (k : EqualTerm D Γ T A y b z c) :
    EqualTerm D Γ T A x a z c

theorem EqualTerm.succ (h : EqualTerm D Γ .Nat (natTy Γ.ctx) x p y q) :
    EqualTerm D Γ .Nat (natTy Γ.ctx) (.Succ x) (succ p) (.Succ y) (succ q)

theorem EqualType.id {w d} (t : Full D Γ T (.Sort .zero) (.ty A))
    (h : EqualTerm D Γ T A x a y b) (k : EqualTerm D Γ T A z c w d) :
    EqualType D Γ (.Id T x z) (pathTy A a c) (.Id T y w) (pathTy A b d)

theorem EqualTerm.beta {u} {v : B.Section} (t : Full D Γ T (.Sort u) (.ty A))
    (body : Full D (extend Γ T A) e S (.tm B v)) (arg : Full D Γ x T (.tm A a)) :
    EqualTerm D Γ (S.subst [x]) (B.reindex (A.diag a))
      (.App (.Lam T e) x) (A.app B (A.lam B v) a) (e.subst [x]) (v.reindex (A.diag a))

theorem EqualTerm.app (h : EqualTerm D Γ (.Pi T S) (A.PiTy B) f p g q)
    (arg : Full D Γ x T (.tm A a)) :
    EqualTerm D Γ (S.subst [x]) (B.reindex (A.diag a)) (.App f x) (A.app B p a)
      (.App g x) (A.app B q a)

theorem EqualTerm.piEta (l : Full D Γ f (.Pi T S) (.tm (A.PiTy B) p))
    (r : Full D Γ g (.Pi T S) (.tm (A.PiTy B) q))
    (h : EqualTerm D (extend Γ T A) S B (fresh f) (A.unlam B p) (fresh g) (A.unlam B q)) :
    EqualTerm D Γ (.Pi T S) (A.PiTy B) f p g q

theorem EqualTerm.fst (h : EqualTerm D Γ (.Sigma T S) (A.SigmaTy B) f s g t) :
    EqualTerm D Γ T A (.Fst f) (A.fst B s) (.Fst g) (A.fst B t)

theorem EqualTerm.appArg (h : EqualTerm D Γ (.Pi T S) (A.PiTy B) f p g q)
    (k : EqualTerm D Γ T A x a y b)
    (u : StableConv D Γ (.Sort .zero) (S.subst [y]) (S.subst [x]))
    (r : Full D Γ g (.Pi T S) (.tm (A.PiTy B) q)) (v : Full D Γ y T (.tm A b)) :
    StableConv D Γ (S.subst [x]) (.App f x) (.App g y) ∧
      HEq (A.app B p a) (A.app B q b)

theorem EqualTerm.snd (h : EqualTerm D Γ (.Sigma T S) (A.SigmaTy B) f s g t)
    (u : StableConv D Γ (.Sort .zero) (S.subst [.Fst g]) (S.subst [.Fst f]))
    (r : Full D Γ g (.Sigma T S) (.tm (A.SigmaTy B) t)) :
    StableConv D Γ (S.subst [.Fst f]) (.Snd f) (.Snd g) ∧ HEq (A.snd B s) (A.snd B t)

theorem EqualTerm.sigmaEta (l : Full D Γ f (.Sigma T S) (.tm (A.SigmaTy B) s))
    (r : Full D Γ g (.Sigma T S) (.tm (A.SigmaTy B) t))
    (h : EqualTerm D Γ T A (.Fst f) (A.fst B s) (.Fst g) (A.fst B t))
    (k : StableConv D Γ (S.subst [.Fst f]) (.Snd f) (.Snd g))
    (e : HEq (A.snd B s) (A.snd B t)) :
    EqualTerm D Γ (.Sigma T S) (A.SigmaTy B) f s g t

theorem Full.recover (r : Ready D Γ e) (h : HasType D Γ.raw e T) :
    Recovered D Γ e T

theorem Full.recoverAt {A} (r : Ready D Γ e) (h : HasType D Γ.raw e T)
    (k : InFamily D Γ e T A) : ∃ a, Full D Γ e T (.tm A a)

theorem exclude_k_ready
    (reduce : HasType D loops.raw (fresh (fresh (fresh f))) kGoal →
      ∃ t, HasType D loops.raw t kGoal ∧ Ready D loops t ∧ InFamily D loops t kGoal KFam) :
    ¬ HasType D [] f kSchema

theorem exclude_uip_ready
    (reduce : HasType D twice.raw (fresh (atLoops f)) uipGoal →
      ∃ t, HasType D twice.raw t uipGoal ∧ Ready D twice t ∧ InFamily D twice t uipGoal UIPFam) :
    ¬ HasType D [] f uipSchema
```

### Raw typing and the forcing spine

`K1.GpdSpine` works directly with the mutual recursor for `HasType`.
In `Test.Spine`, a tower has only sort, variable and variable-based
identity domains. Both test contexts and their tails are towers.
`classify` follows the operand inspected by each eliminator. It uses no
induction hypothesis for an uninspected argument, motive or branch.
For `freshApp` it inspects the function in the tail and lifts the result
through the shift. No general weakening lemma is assumed.

```lean
theorem k_spine (h : HasType D loops.raw e kGoal) :
    Obstacle D loops.raw ∨ Advance D e ∨ Blocked e

theorem uip_spine (h : HasType D twice.raw e uipGoal) :
    Obstacle D twice.raw ∨ Advance D e ∨ Blocked e
```

These are unconditional. An `Obstacle` supplies an opaque global instance
or a `Clash` in a context tail (possibly the whole context). A clash
records a conversion between incompatible types or two conversions from
one pair annotation, potentially at different universes. `Advance` records
a `Step` anywhere along the forcing spine, including below either empty
eliminator where ordinary `Step` stops. `Blocked` starts at J on a variable
and allows arbitrary outer elimination frames.

`typed_blocked` uses `Full.pathRec` with the generic loop, constant Nat
motive and zero branch. This gives a typed normal term outside `Ready`
even for an empty signature. Indeed `blocked_not_ready` rules out every
blocked spine. Thus a normal `Ready` witness of either goal already yields
an obstruction by `ready_obstacle`, without any `InFamily` assumption.

`conv_tests` transports seven weak-head observations across arbitrary
sort conversion zigzags given `Local`. The higher identity test inspects
the base and endpoints for the two configurations used here, distinct
variables or a variable versus reflexivity. Mere syntactic inequality
would admit convertible endpoints. Determinism of `Step` and `Whnf`
handles computation in both directions and prevents a diagonal from
passing this test. `no_clash` also handles the two-universe pair case.

### Normal representatives and the remaining J case

`k_normal` and `uip_normal` prove `HasNormalRepresentative` for **every**
term at the corresponding open goal, for any signature. Given a witness
`e : T`, use J on the newest loop with constant motive T and branch
`(λ z : T, z) e`. The identity application supplies a direct typing rule
even if e was typed by conversion. Two typed beta steps compare the
motive application with T at both reflexivity and the loop. The scrutinee
is a variable, so the result admits no `Advance`. This proves existence
at the same type. It gives no reduction from e and no normalization of
the branch. In fact the representative is always `Blocked`.

For the empty signature D, a single open obligation now suffices for
both closed syntactic refutations. It is `RootCoverage D`:

```lean
∀ m b, HasType D loops.raw (.J m b (.Var 0)) kGoal →
  Covers D loops (.J m b (.Var 0)) kGoal KFam
```

`root_iff` proves this is equivalent to `∀ f, ¬ HasType D [] f kSchema`.
In one direction, specialize f and use `k_root` to get the displayed J.
Coverage would give a section of KFam after change, contradicting
`no_k_full`. Conversely, `abstract_k` turns any such J into a closed K
by three lambdas. Thus the reverse implication gives coverage by
contradiction alone. `blocked_k_iff` establishes the same equivalence
between the original blocked K coverage premise and root coverage.

`specialize_uip_k` supplies reflexivity as the second loop in UIP.
Consequently `exclude_uip_root` uses the same K premise without a
separate UIP interpretation. Neither unconditional refutation is proved.
Even the one-frame case can contain an arbitrary witness in the branch.
A semantic proof still needs to justify the canonical family for such
terms, including changes of type.

On the original `exclude_k_spine` and `exclude_uip_spine` route,
`Transparent` is immediate for an empty signature. Two obligations remain:

1. Prove `StableTails` in the test contexts by transporting `Sees` on
   each tail across the typed `Pending` edges (change, application, both
   projections, and identity congruence for the higher test).
2. Supply `Covers` for blocked terms at KFam and UIPFam respectively.

The root argument bypasses the first obligation and the UIP instance of
the second. It does not establish those properties.

### Descending into the branch

`Spine.Need D G T` starts at `loops.raw, kGoal` and records a sequence
of typing rules with one missing premise. Any term of type T in G can
fill that premise. Each step records the optional final `TypeMatch`
of **one** direct rule. This matters because `HasType.change` requires a
direct derivation and conversions can occur at different universes.

For J the step is

```lean
Need D G T → TypeMatch D G (.App (.App m y) p) T →
HasType D G p (.Id A x y) → JScope G A x H →
HasType D H (fresh (fresh m)) (.Sort v) →
Need D G (.App (.App m x) (.Refl A x))
```

The branch is absent from the step. In the forward search, `descend`
recurses on its strictly smaller typing derivation. This handles arbitrary
motives, scrutinees and nested J frames. For the constant suspension used
in `k_root` it goes inside the suspension. At applications it follows the
function, at lambdas the body, at pairs the second component, and at Nat
and squash elimination the branch. The other premises stay as raw
judgments. In particular an application argument can still contain an
arbitrary witness.

For a second projection, `independent` proves that if `B.subst [.Fst p]`
contains no first projection, replacing p by any q gives the same type.
This lets the search descend to the pair in that case. A result that
contains a first projection may still be independent of p. The search
conservatively stops there.

`Seed` lists the terminal types. They come from slots, globals, sorts,
unit, Nat, diagonal identities and strict equalities, the remaining second
projections and the two empty eliminators. `seed_direct` produces a direct
witness for each seed. `fill` reconstructs an open K term from any filled
demand. Consequently the following equivalences hold for every signature.

```lean
def Hit (D : Signature) :=
  ∃ G T S, Need D G T ∧ TypeMatch D G S T ∧ Seed D G S

theorem hit_iff : Hit D ↔ ∃ f, HasType D [] f kSchema
theorem root_iff_no_hit : RootCoverage D ↔ ¬ Hit D
```

With no declared globals, `no_goal_seed` proves `¬ Seed D loops.raw kGoal`.
This closes the initial case with no change of type. **Open** is separation
of all reachable demands from seeds up to the final type match, including
under binders. The search is
finite for a supplied typing derivation. There is no bound on derivations
to search. `exclude_k_no_hit` and `exclude_uip_no_hit` both require `¬ Hit D`.

### Finite rejection tests and the remaining invariant

`K1.GpdReject` adds two results in `K1.Gpd.Interp.Test.Spine`.
The first concerns a fragment of search and needs no model hypothesis.
The second covers all search rules conditionally.

**Computation and descent.** `CompEq` permits finite zigzags of raw
`Step` and comparison under a common Pi domain. It supplements the
original `TypeMatch` checks in `ComputeNeed`. The allowed frames are
`freshFn`, `body`, and J or Nat descent when the two motive applications
are also related by `CompEq`. `compute_need` embeds this search in `Need`.
`loop_branch` exhibits a real descent on the generic loop with a constant
motive. The two applications beta-reduce to K, and the typed comparison
back to the branch type permits the same step again.

For signatures without globals, `compute_boundary` shows that any seed
computationally related to such a demand must be a dependent second
projection or an empty elimination (ordinary or strict). Moreover the
seed **type** must take a step, possibly after opening Pi binders.
Thus `no_normal_seed` excludes every seed with no such computation.
This says nothing about normalization of the witness term. A projection
inside an argument can disappear in a beta step, so absence of `Fst`
from the final goal alone does not settle the remaining cases.

**General search.** `Reject D R G T` has finite evidence. The starting
failure at K comes from `no_k_section` at the nonidentity BZ₂ loop.
Other atomic failures are supplied by a relation `R : Ctx → Expr → Prop`.
A Pi test opens its binder. `reject_schema` opens all three binders of K.
This is a test result. Soundness for raw typing needs a separate proof.

* `reject_step` uses determinism to transport failure in both directions,
  including beta and all forcing positions. `reject_whnf` and
  `reject_compEq` iterate this without a normalization assumption.
* `reject_conv` handles finite typed zigzags and recurses on the
  codomain in Pi congruence. `Stable` still requires transport across a
  domain change and the eight `Residual` cases (change, application,
  both projections, Sigma, Id, SEq and squash).
* `reject_branch` pulls failure back along J using `depJ` and reindexing.
  `reject_zero` uses dependent Nat recursion. The diagrams require
  agreement of the raw tests with absence of sections for the two
  instances of a shared semantic motive. The next module characterizes
  exactly when such diagrams exist.
* `reject_need` propagates failure down a demand with a typed hole under
  the local hypotheses in `Frames`. `rejected_seed` and `hit_boundary`
  reduce terminal cases to slots, dependent projections and the two
  empty eliminators. `reject_sound` descends into their actual operands
  by mutual induction on typing, with the slot and empty rules of
  `Invariant`. This gives `no_hit_of_invariant`.

### The least closed test

`K1.GpdInvariant` works in the same namespace. The following statement
remains **open** for signatures without globals.

```lean
theorem invariant_exists {D : Signature} (ng : ∀ i, D.arity i = none) :
    ∃ R : TestRel, Invariant D R
```

**Diagrams.** Both `pathDiagram_iff` and `natDiagram_iff` characterize
their diagram by `PullbackTest s t`. Each endpoint must be stable under
double negation, and target rejection must imply source rejection.
Necessity follows from the section tests and the elimination laws.
For sufficiency use discrete fibres of proofs of `¬ s` at zero and
`¬ t` at every successor. The Nat step uses the contrapositive of
`t → s` at zero and identity thereafter. For J the base already carries
the natural number. Pull the family back along the map forgetting the
based path. The target functor selects index one, while a source section
must also cover index zero. This uses the arbitrary functor permitted by
`PathDiagram`. It does not reconstruct a denotation of a raw motive.

**Concrete relation.** `forced D G T` means that every predicate satisfying
`ClosedTests D` holds at `G,T`. The rules include the loop, computation,
opening Pi, conversion, the guarded frame implications and the two
propositional diagram conditions. They impose no slot exclusion or
finite observation. The intersection itself satisfies the rules
(`forced_closed`), and every invariant's rejection predicate contains it
(`forced_le`). The key distinction is proved in `reject_forced`.

```lean
Reject D (forced D) G T ↔ forced D G T ∧ Observable D T
```

An observation follows finitely many head steps and Pi openings to an
`Atomic` expression. It depends only on syntax and the signature.
Consequently changing a binder preserves the observation, and Sigma,
squash, the squash branch and both empty types have immediate observations.

| Fields of the original invariant for `forced D` | Proof status |
| --- | --- |
| `binder`, `fst`, `snd`, `unpack`, `squashCase`, `empty`, `sempty` | Proved unconditionally |
| `residual`, `app`, `pair`, `pack`, `path`, `nat` | Proved under `Exposure D` in `forced_frames` |
| `slot` | Follows from `SlotFree D` by `reject_forced` |

For example, `forced_residual_observable` already covers a residual edge
with two observable endpoints, including every Sigma or squash edge.
A conversion to a diagonal identity type needs more work because the
diagonal is never atomic.

**Exact remaining obligations.** `invariant_exists_iff` proves both
directions of the equivalence below, even before assuming no globals.

```lean
(∃ R : TestRel, Invariant D R) ↔ Exposure D ∧ SlotFree D
```

1. Show that each forced demand has a finite observation. This includes
   proving that a forced computation cannot diverge or end at a canonical
   type such as Nat. There is no general normalization assumption.
2. Exclude forced demands at every shifted lookup type, including in
   contexts with no well-formedness hypothesis.

Both facts are necessary for an invariant of this form. Together they give
`forced_invariant` and, with no globals, `no_hit_of_forced`.

**Direct route to both exclusions.** For signatures without globals,
`clash_of_hit` reduces a hit to `TerminalClash D`, a forced demand at
a shifted slot, a sort with a formation witness, a valid unit type,
Nat, or a typed Id or SEq diagonal. The induction in `forced_terminal`
follows actual operands of projections and empty eliminations. It never
needs termination of intermediate computations. These six cases can now be reduced to lookup alone.
`exclude_both_of_no_clash` proves both exclusions conditional on this
separation. Neither unconditional syntax theorem has been established.

### One slot in the loop context

`K1.GpdSlot` works in `K1.Gpd.Interp.Test.Spine`. For a signature with
`ng : ∀ i, D.arity i = none`, `no_clash_iff_slotFree ng` proves

```lean
¬ TerminalClash D ↔ SlotFree D
```

**How five cases reduce to lookup.** Given a forced type T, a formation
derivation for T and a term x of T, form the pair (x, 0) in Σ T Nat.
The first projection rule forces the sum, then the pair rule forces Nat
(`forced_nat_of_inhabited`). Apply the identity function on Nat to zero.
The application rule forces Nat under a new Nat binder (`forced_nat_slot`),
contradicting lookup exclusion at index zero (`SlotFree.no_nat`).
Unit and both typed diagonals supply their own formation and inhabitants.

The sort case supplies a term at Sort u, but a raw context need not
validate u. `ClosedTests.levels` pulls all closure rules back along level
substitution, so `forced_levels` transports demands forward. With no
globals we can substitute zero for every parameter. The resulting level
is valid even for an arbitrary input u, giving the missing formation
derivation in the substituted context (`SlotFree.no_sort`).
`no_hit_of_slotFree` and `exclude_both_of_slotFree` therefore need no
`Exposure` premise. These results leave lookup exclusion open.

**Finite witnesses.** `Trace` starts at the generic loop goal and follows
the individual implications in `ClosedTests`, with all their typing guards.
`Trace.forces` embeds each finite path into the intersection. Conversely,
double negation of trace existence satisfies every closure rule, including
stability at both endpoints of J and Nat. Thus `not_forced_iff` proves
`¬ forced D G T ↔ ¬ Trace D G T` constructively. This gives
`slotFree_iff_no_trace` without extracting paths from double negations.

**Exact open lemma sufficient for the two syntax theorems**

```lean
theorem no_point_trace {D : Signature} (ng : ∀ i, D.arity i = none) :
    ¬ Trace D loops.raw (.Var 2)
```

This is one instance of slot exclusion. The point at index 1 has stored
type `Var 0` and shifted type `Var 2`. Both schemas specialize to a witness
of `kGoal`. Pairing that witness with the point gives a trace from
`kGoal` through `Sigma kGoal (Var 3)` to `Var 2` by `fst` and `pair`
(`point_trace_of_k`). Hence `exclude_both_of_no_point_trace` needs only
the displayed exclusion. It does not assert the reverse implication.
A proof must handle paths of arbitrary finite length, including conversions
and changes of motive instance. Ruling out head computation alone leaves
these rules untreated.

### Equivalent closed goal and shorter traces

In the same namespace, `no_point_trace_iff_bare` proves

```lean
(∀ {E : Signature}, (∀ i, E.arity i = none) → ¬ Trace E loops.raw (.Var 2)) ↔
  ¬ Trace bare [] .Nat
```

The right side **remains open**. The signature `bare` has no universe
parameters or globals. The start of the trace is still the generic loop
goal. Only its destination has changed to Nat in the empty context.

* `Trace.closed_nat` abstracts a traced, formed, inhabited type over a
  well-formed telescope. Pair the resulting function with zero and use
  `fst` and `pair` to reach closed Nat. Conversely, from closed Nat pair
  zero with the function returning the generic point, then open its three
  binders. This gives `point_trace_iff_closed_nat` for each signature and
  `point_trace_iff_inhabited` for the existential over well-formed contexts.
* To transfer **exclusion** from `bare`, substitute zero for all level
  parameters in a forced demand for closed Nat. Use `not_forced_iff` to
  contradict exclusion. No extraction of a trace from double negation is
  required.

**Where a trace can first reach an inhabited type.** `Descent` follows
head steps and opens Pi binders. Two states `Meet` if finite descents
reach the same context and expression. Determinism gives `Meet.trans`,
so arbitrarily many forward and backward moves require only a single
common descendant. `no_point_meet` excludes the point for these moves.

A `Route` alternates such comparisons with residual edges, binder changes
or changes of J or Nat motive instance. `route_conv` handles arbitrary
sort conversions via `conv_of_residual`. The other nine trace rules each
supply a term at their input type. For example, the application rule
supplies both the function and its argument. `Trace.cut` stops at the
first such input and reverses any final type conversion to obtain a
`RouteHit`, a route ending at the type of a direct typing derivation.
If no such rule occurs, the whole trace is a route.

The point itself has a direct inhabitant, so `routeHit_of_point_trace`
applies in either case. With no globals, `slotFree_iff_no_routeHit`
identifies exclusion of all such hits with the stronger slot condition.
A route may pass through raw contexts. Applying `Trace.closed_nat` to
an arbitrary hit would require context validity and type formation.

### Entering closed Nat

`K1.GpdNat` works backwards from the destination in
`K1.Gpd.Interp.Test.Spine`. Write `ToNat D T` for a finite sequence of
zero or more weak-head steps from T to Nat. The exact remaining lemma is

```lean
theorem no_nat_entry : ¬ NatEntry bare
```

This is **open**. Unfolding the statement gives

```lean
¬ ∃ S T, Trace bare [] S ∧ IntoNat bare S T ∧ ToNat bare T ∧ ¬ ToNat bare S
```

`no_trace_nat_iff_no_entry` proves equivalence with `¬ Trace bare [] .Nat`.
`no_point_trace_iff_no_entry` transfers that equivalence to point exclusion
for every global-free signature. Neither unconditional syntax exclusion
follows until the remaining lemma is proved.

`exclude_both_of_no_nat_entry` combines the two syntax conclusions under
the missing hypothesis. The hypothesis also entails consistency of raw
typing at every valid level in the bare signature. Given a closed term
of `Empty u`, `entry_of_empty` closes the three binders of the loop goal,
expands the resulting schema to a constant motive applied to the term,
and follows `Trace.empty` to the inhabited empty type. The
[raw consistency theorem](#unbounded-raw-interpretation) proves this
consequence independently of trace exclusion.

The five constructors of `IntoNat` retain the typing premises at the
transition. Only the source and target of this transition have to be in
the empty context. The prefix may still traverse arbitrary raw contexts.

| Rule | Source | Target |
| --- | --- | --- |
| `compare` | A type at a sort | Its residual neighbor at that sort, in either direction |
| `pair` | Σ A B | B instantiated at the first component |
| `pack` | Squash A | A |
| `path` | J motive at the given endpoint and path | Motive at the base point and reflexivity |
| `nat` | Nat motive at the given number | Motive at zero |

**Why these suffice.** Determinism makes `ToNat` invariant in both
directions across a head step. Opening a Pi or changing a binder leaves
a nonempty context. Closing a Pi produces a rigid head, as do the
remaining projection, squash and empty rules. For arbitrary sort
conversion, `conv_of_residual` applies the same argument inside the
conversion. Of the eight residual shapes, only change of common type,
application and the two projections survive (`Residual.active`).

**Constructive use.** `Trace.natCut` supplies the reached source, the
transition, a computation from the target and a continuation. A proof
that the source also computes to Nat lets the continuation handle the
earlier part of the trace. Taking the conclusion to be False makes
the continuation exactly the negative premise in `NatEntry`. This proves
the equivalence of exclusions without deciding termination.
`Trace.entry_outside` also gives a positive witness outside any decidable
collection of expressions known to compute to Nat.

The source trace matters. For example, a pair of zeros gives a valid
`IntoNat` from Σ Nat Nat to Nat even though the sum cannot step to Nat.
In fact `natEntry_iff_pair_trace` and `trace_nat_iff_entry` prove

```lean
NatEntry D ↔ Trace D [] (.Sigma .Nat .Nat)
Trace D [] .Nat ↔ NatEntry D
```

Given a trace to Nat, append `fst` using the pair of zeros. The resulting
sum is rigid, and `pair` returns to Nat. This constructs an entry without
deciding termination. It may revisit Nat, so it gives no smaller prefix
for induction. Excluding the fixed sum still requires a reachability proof.

### Using raw soundness at the transition

`K1.RawEntry` proves the following reduction in `K1.Raw`.

```lean
theorem entry_iff_crossing : NatEntry bare ↔ Crossing
```

The raw tree for Nat is rigid. Its root relates zero to itself and
excludes the type Nat as a realizer. A Pi or Sigma with the same tree
would have numbers as its domain relation. Its fiber at the type Nat
would then be empty, whereas the Nat tree relates zero to itself at
every observation. Inverting the remaining codes gives
`toNat_iff_of_universe`, which transfers computation to Nat in both
directions between types related in a raw universe.

* `fundamentalConv` interprets conversion. Applying it to the premises
  of each active residual yields `active_toNat`, excluding comparison.
* `path_toNat` uses `motiveJ` to relate both motive instances, excluding J.
* `nat_toNat` relates instances at equal numerical values. Raw soundness
  supplies a value for the closed index, so the zero case is excluded
  even when the expression is syntactically different from zero.

The open goal is **`¬ K1.Raw.Crossing`**. Its constructors retain the
source trace and typing premises for a pair, a squash introduction, or
Nat induction at a positive index. `exclude_both_of_no_crossing` gives
both syntax conclusions conditional on that exclusion. The pair of zeros
above shows why dropping the trace premise would make exclusion false.

### Why the three cases stand or fall together

The following equivalences are constructive. Each keeps the source trace.

```lean
theorem crossing_iff_pair_trace : Crossing ↔ Trace bare [] (.Sigma .Nat .Nat)
theorem crossing_iff_pack_trace : Crossing ↔ Trace bare [] (.Squash .Nat)
theorem crossing_iff_positive : Crossing ↔ PositiveCrossing
```

From any crossing, follow the target computation to Nat. The pair of
zeros gives the first equivalence. Pair zero with a packed zero to reach
Squash Nat by `fst` and `pair`. For the third equivalence, `PositiveCrossing`
is exactly the existential closure of the premises of `Crossing.succ`.
The witness uses a type family defined by Nat elimination with value Nat
at zero and constant successor value Squash Nat. Its step returns packed
zero. Expand Squash Nat backwards to the family applied to one. This
gives the required positive index, and determinism rules out a second
computation to Nat. These extensions may revisit Nat. Excluding **any**
of the unrestricted cases would prove the entire result.

### Where a closed trace can lose a lambda realizer

`AdmitsLambda T` says that whenever a decoding of T has an inhabited
root, a raw lambda realizes it. This implication also holds for empty
roots. `LambdaRealizer T` requires an actual witness. Its `shape` theorem
gives a weak-head computation to Pi or a root relating every two raw
expressions. Neither predicate asserts syntactic typing of the lambda.

* Closing a Pi establishes the implication by eta expansion. Nat fails
  it because zero realizes Nat and no lambda represents a number.
* A stuck projection of a lambda realizes only types with total root
  relation, by induction on decoding. If a lambda realizes a Sigma,
  its first projection makes the domain total. Its second projection
  makes the selected fiber total. Stability under related arguments
  transfers this to the fiber at the actual first component. Thus
  `Trace.pair` preserves the implication, including for dependent sums.
* A typed pack supplies a realizer of the squash, which a lambda cannot
  realize. Thus `Trace.pack` cannot cause the first loss either.
* Universe comparison, both directions of residual comparison, J and
  induction at numerical zero preserve the test through a shared tree.
  Empty elimination and unpacking an empty squash contradict consistency.

The sufficient condition `¬ K1.Raw.LambdaExit` is **false**. The two projection
rules `Trace.fst` and `Trace.snd` move from a component to a Sigma with
a typed inhabitant. The other possible exit moves from a positive motive
instance to the instance at zero. In all three rules the source has
a trace and an actual lambda realizer, and the target fails
`AdmitsLambda`. For positive induction, `realizeNatMotive` propagates
a raw realizer from zero along the typed step without requiring a
typing derivation for that realizer.

The induction proves double negation of the implication at closed
destinations under exclusion of these exits. This suffices at Nat.
It does not extract a first exit from an arbitrary trace or prove the
converse. The following implications still hold, but their premise
contradicts `lambda_exit`.

```lean
theorem no_crossing_of_no_lambda_exit (h : ¬ LambdaExit) : ¬ Crossing

theorem exclude_both_of_no_lambda_exit {D : Signature} (h : ¬ LambdaExit)
    (ng : ∀ i, D.arity i = none) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema)
```

### A counterexample to lambda exclusion

In `K1.Raw`, `exitMotive` returns `Sigma kSchema Nat` at zero and
`kSchema` at every successor. To type the step, a second induction
builds a function from the instance at each index to `kSchema`.
At zero it takes the first projection. At successors it returns the
identity. The successor result type converts to `kSchema` even for
a variable predecessor.

Closing the three binders of `Trace.loop` reaches `kSchema`.
Conversion reaches the instance at one, and `Trace.nat` then reaches
the instance at zero. The raw model supplies a lambda at one via
`schemas_realized` and Pi eta expansion. At zero the model realizes
the pair using the same schema witness and zero. A lambda there
would have a second projection realizing Nat, which is impossible
because that projection is stuck.

```lean
theorem lambda_exit : LambdaExit
theorem trace_sigma_k_nat : Trace bare [] (.Sigma kSchema .Nat)
theorem exit_zero_iff_k :
    (∃ b, HasType bare [] b (.App exitMotive .Zero)) ↔ ∃ f, HasType bare [] f kSchema
```

The trace alone cannot supply the typed first component required by
`Trace.pair`. Given a typed zero branch, one step of induction yields
K. Conversely a typed K pairs with zero to give that branch.
`exclude_both_of_no_exit_zero` transfers exclusion of this one branch
to both schemas in every signature without globals by specializing
universe parameters to zero.

### A restricted first projection

```lean
theorem crossing_iff_identity_trace : Crossing ↔ Trace bare [] (.Pi .Nat .Nat)
theorem crossing_iff_first_exit : Crossing ↔ FirstExit
theorem exclude_both_of_no_first_exit {D : Signature} (h : ¬ FirstExit)
    (ng : ∀ i, D.arity i = none) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema)
```

`FirstExit` restricts `LambdaExit.fst` to a formed domain and constant
Nat fiber. From a trace to Nat, pair zero with the identity on Nat and
follow the second component to its function type. Pair that identity
with zero to witness the restricted exit. In reverse, the first projection
of the typed pair inhabits the traced domain, so `Trace.closed_nat`
applies. Thus **`¬ Trace bare [] (.Pi .Nat .Nat)`** is a single open
goal sufficient for both exclusions. The positive exit above supplies
neither a typed pair for this argument nor a trace to this function type.

### Reconstructing a term from a route

`K1.RawTrace` proves the following in `K1.Raw`.

```lean
theorem trace_formed (r : Trace bare G T) : Formed G T
theorem routeHit_iff_replay : RouteHit bare ↔ ∃ f, Replay [] f kSchema
theorem Replay.sound (r : Replay G x T) (t : Trace bare G T) : Sound G x T
theorem replay_of_identity_trace (t : Trace bare [] (.Pi .Nat .Nat)) :
    ∃ f, Replay [] f kSchema ∧ Sound [] f kSchema
theorem replay_of_first_exit (h : FirstExit) :
    ∃ f, Replay [] f kSchema ∧ Sound [] f kSchema
```

Every traced context is a telescope of semantically formed domains, and
its target is sound at some sort. `Telescope.bound` gives a uniform rank
for substitutions into the context. This lets `Sound.formed` recover a
single sort from the rank bounds in term soundness. Inverting the two
Pi trees then justifies opening a binder even after untyped computation.

`Replay` starts with a direct typing derivation. It builds a term by
abstracting, applying to a fresh variable, or filling the base case of J
or Nat induction. Computation, residual comparison and changes of binder
leave the term unchanged. A route to a direct typing can be read backwards
using these operations. Conversely, start a trace at the closed K schema
and follow the replay down to its direct leaf, then use `Trace.cut`.
This proves the equivalence with `RouteHit`. The implication from the
identity trace uses the closed Nat and point equivalences. The converse
from an arbitrary route hit to an identity trace remains open.

**Why replay does not immediately give a typing derivation.** Let
`discard T` be the application of the constant lambda with body T to
`0 0`. In the empty context the argument cannot type-check. Inverting
its typing would require zero to have a Pi type, contradicting Nat
rigidity. Yet `discard kSchema` contracts to the schema in one step, so
it is traced and has no type at all (`trace_untyped`). Similarly zero
replays and realizes `discard Nat` but cannot be typed at it
(`replay_untyped`). Neither example supplies a trace to Nat → Nat.

A sufficient next target is to exclude `Replay [] f kSchema` for every f.
A groupoid interpretation of replay would need to validate direct
leaves, then respect type computation and binder changes on traced
states. At J and Nat it could reuse the typed motive and step while
interpreting only the reconstructed base case recursively. The raw
interpretation establishes those operations but identifies all parallel
paths. It cannot refute K by soundness alone.

### Groupoids of raw realizers

`K1.GpdRaw.Space` equips each object of a groupoid with a head-stable
PER. An object of `realized` pairs a semantic object with a raw self-related
expression. An arrow retains the semantic arrow and witnesses the raw
relation between the expressions. The identity space is discrete on those
arrows. Its realizers reduce to reflexivity based at the source class.

For example, the code `circleCode 0` pairs a raw Unit tree with BZ₂.
`twist` and `stay` have the same raw expression. The motive in `j_twist`
transports the identity arrow to the loop even as the raw J computes to
the branch. A further identity between the two points has no realizer
(`separate`). This explains why an argument using just `Raw.Sound` loses
the distinction.

A `Display` assigns PERs invariant under arrows in the total groupoid.
The Π relation tests applications at related inputs and the Σ relation
tests projections. Their semantic carriers use sections and the
Grothendieck construction. The local rules also cover strict equality,
squash, Empty and natural number recursion. `universeAt n` pairs a raw
tree checked by `Raw.Decodes n` with a space. The raw rank is a natural
number. The Lean universe of the decoration is a separate parameter.
`sortCode` raises that parameter. These constructions do not yet give
a coherent interpretation of arbitrary type formers and conversions
through the entire universe hierarchy.

`K1.GpdRawTest` works directly with open `Direct` judgments. An
`Assigned` telescope contains type variables, points and iterated paths.
A type variable's decoration must agree with its raw tree at every
object. `Domain.covers` propagates this agreement through identity
formation, and `Assigned.fits` gives a raw substitution. With these
facts, `lift_iff` reduces lifting an identity realizer to producing a
semantic arrow. The remaining obligation is the following proposition.

```lean
def ArrowSound : Prop :=
  ∀ {G σ T p q f} {A : Space.{0}} {x y : A.Point},
    K1.Context bare G → Assigned G σ →
    Domain σ T A → Value σ p A x → Value σ q A y →
    Direct bare G f (.Id T p q) → Elimination f →
    Nonempty (A.carrier.Id x.obj y.obj)
```

The restriction is on the test context, endpoints and final rule.
The premises of the elimination can use arbitrary K1 typing and
conversion. In particular `freshApp` can start from a function typed
by conversion. The local semantic operations alone do not show that
these derivations preserve the assigned arrows. This is a substantial
open soundness problem. `exclude_both_of_arrowSound` proves both
conditional results by applying functions to generic arguments, after
substituting level zero to pass to `bare`. It does not use a trace.

### Which arrows remain open?

`K1.GpdRawSound` splits the problem by the shape of `T`.

* For a variable, `arrow_var` works for arbitrary `HasType`, including
  final conversion. It interprets each free type as Nat. A new point
  gets a fresh label. A path between points identifies their labels
  because its assigned arrow proves that both points reach exactly
  the same objects. Keeping a substitution for every renaming of the
  labels makes this merge possible even late in the telescope. Higher
  paths impose no further constraints on the raw substitution.
  `Raw.fundamental` now forces equal endpoint labels. The construction
  never decides whether two arbitrary objects are connected.
* For an identity of identities or any deeper type, `arrow_higher`
  uses subsingleton arrows in the discrete identity fibre.
* For an identity over a variable, `arrowSound_iff_parallel` leaves
  exactly the following proposition. Both generic schema tests are
  in this case.

```lean
def ParallelSound : Prop :=
  ∀ {G σ i a b p q f} {A : Space.{0}} {x y : A.Point} {u v : (A.ident x y).Point},
    K1.Context bare G → Assigned G σ →
    Domain σ (.Var i) A → Value σ a A x → Value σ b A y →
    Value σ p (A.ident x y) u → Value σ q (A.ident x y) v →
    Direct bare G f (.Id (.Id (.Var i) a b) p q) → Elimination f →
    u.obj.val = v.obj.val
```

`exclude_both_of_parallelSound` passes this law to
`exclude_both_of_arrowSound`. The law is still open.

### Transport in the universe

`K1.GpdRawUniv` proves an obstruction to using the discrete
`universeAt` for general families. Every loop in its realized groupoid
is trivial, so no decoding functor through it can classify the BZ₂
paths family (`discrete_obstruction`).

`Space.universeIso` retains the same code objects and rank checks.
An arrow preserves the raw tree and carries an isomorphism preserving
the PER at each object. A displayed family with an invariant tree
assignment can be classified and decoded (`display_classify`).
Decoding commutes with substitution and with adding raw representatives
(`display_subst`, `display_realize`). In `loop_transport` the raw code
stays Unit while transport sends reflexivity to the nontrivial loop.

### Realizing families and testing transport

`K1.GpdRawUnivConv` builds the tree assignment from typing. A
`Frame Γ G` assigns a raw environment to each object of G and a
`Fits` proof with some bound to each arrow. For a well-typed type T,
`Frame.code` classifies any supplied family over G using the raw tree
of T at each environment. `code_subst` proves equality of the functors,
including the inverse transports. `convert` identifies the displays for
convertible types when the underlying family is the same. `related`
combines conversion with a change of environment. `Frame.term` uses
this to realize a supplied section.

`K1.GpdRawUnivSound` equips sections with raw representatives related
along every context arrow. It constructs dependent products and sums
with their introduction and elimination operations. For small fibres,
`paths` and `elimJ` use the path family and dependent J of `GpdFam`.
The ray preserves the result PER (`j_rel`), and restriction to the
reflexivity branch recovers the original section (`j_beta`).
`K1.GpdRawData` handles constant displays, empty elimination,
numerals, successor, strict equality and squash. Squash elimination
uses a pointwise branch returning a packed representative.

`K1.GpdRawTransport` classifies the paths out of an arbitrary point x
of an assigned free type. Its raw code at y is the actual identity
expression. Transport of reflexivity recovers the input arrow
(`pathCode_transport`), so this code detects all parallel arrows
(`pathCode_faithful`). Thus `ParallelSound` is equivalent to
`TransportSound`, which asks that every realized code family at the
assigned rank act equally on the two arrows of the test.

### Generic arguments and dependent recursion

`Display.points` forms a family whose objects include raw representatives.
Transport moves the semantic object and keeps the representative. A term
lifts to a section of this family. Substituting the lifted section for the
generic variable recovers the entire term (`variable_beta`).

`Frame.bind` extends the frame over this family. In particular the
environment at a point uses that point's own representative. Reindexing
commutes with binding, and substitution into the generic extension gives
`Frame.extend` (`bind_subst`, `bind_beta`). The tree of the body there
is the tree of the substituted expression (`bind_tree`). Given a domain
family and a body family over the extension, `abstractTerm`, `applyTerm`
and `freshTerm` use the corresponding typing rules. The section equations
`apply_abstract` and `fresh_ext` include naturality arrows.

`Display.elimNat` takes a motive over the context extended by Nat and
terms for zero, the dependent step and the scrutinee. It iterates
sections at each numeral and assembles them using discreteness of Nat.
`Number.elimRelated` compares two reductions using their actual predecessor
representatives. `elimNat_zero` and `elimNat_succ` compute on sections.

### Comparing independently constructed J motives

A `Comparison` consists of inverse strict maps of families that preserve
the raw relation. `Frame.compare` derives the relation equation from raw
conversion once the semantic maps and their inverse laws are known.

Over the path telescope of a section a, it suffices to compare the motives
on the reflexivity branch. At (γ, y, p), `extendComparison` transports
back along the inverse ray to (γ, a(γ), refl), applies the branch map,
then transports along the ray in the target motive. Naturality forces
this extension to be unique. The construction preserves inverses and
composition. `Comparison.elimJ` shows that changing the motive this way
commutes with J, including the chosen arrows and raw representative.

For a proposed interpretation F of types in this telescope,
`Frame.convertJ` needs equality of the restrictions of F to reflexivity
for each **typed** edge at the common sort. `Conv.invariant` propagates
this equality along the whole conversion in either direction.
`Frame.convertJ_trans` proves that converting twice gives the same
comparison as converting along the composite. `Frame.changeJ` consumes
a section for the direct judgment and keeps its raw representative.

The restriction hypothesis matters. In `Frame.transport_obstruction`
the same raw type over B decorates two families with identical fibres.
One swaps the two paths on the loop and the other acts trivially. Any
comparison would send the two paths to the same object, contradicting
its inverse law. This rules out inferring a comparison from raw conversion
and fibre equality alone. It leaves open constructing coherent families
by interpreting the derivations themselves.

### Remaining transport obligation

`Space.raiseRank` raises a raw decoding bound while preserving the
decoded display. This lets `transport_iff_probe` test just one family at
rank zero. Its raw code is always Unit. Its semantic fibre consists of
paths out of x, so the action on reflexivity recovers the input arrow.
The remaining goal on this route is exactly

```lean
def ProbeSound : Prop :=
  ∀ {G σ i a b p q f} {A : Space.{0}} {x y : A.Point} {u v : (A.ident x y).Point},
    K1.Context bare G → Assigned G σ →
    Domain σ (.Var i) A → Value σ a A x → Value σ b A y →
    Value σ p (A.ident x y) u → Value σ q (A.ident x y) v →
    Direct bare G f (.Id (.Id (.Var i) a b) p q) → Elimination f →
    ((probe x).map u.obj).val.val.hom.obj (A.realized.refl x) =
      ((probe x).map v.obj).val.val.hom.obj (A.realized.refl x)
```

`exclude_both_of_probeSound` composes all three equivalences with
`exclude_both_of_arrowSound`. The proof of `ProbeSound` is open. In
particular, the frame operations still take semantic families and sections
as inputs. Raw conversion identifies trees, but does not supply equality
of independently constructed families or their transports. Raising the
raw bound also leaves the Lean universe of the carrier unchanged.

### Open weak-head normalization

`K1.GpdRawInterp` constructs a second substitution for every well-formed
assigned telescope. It sends free types to Unit, their points to Triv,
and identity slots to reflexivity. At higher identities, raw soundness of
both endpoints gives membership in the same path relation. This proves
`Fits` without choosing representatives or deciding equality of arrows.

`K1.GpdRawCoherence` reflects the resulting finite raw path computation
back to the open term. No slot can expose a lambda, pair, package or
numeral. The only new contraction enabled by substitution is J at a
variable. `Frozen` records that occurrence and every intervening forcing
position. `Collapse.open_path` gives a weak-head reduction of the original
term to reflexivity, a path slot, or such a frozen J. It covers arbitrary
`HasType` derivations at identity types in these telescopes. It makes no
claim that the reduct has the same type.

`K1.GpdRawMain` proves `ProbeSound ↔ BoundarySound`. The fresh application
of a lambda tests even a final change of type in a nonempty telescope.
Uniqueness and weakening of rigid interpretations handle directly typed
variables and reflexivity. During computation the local obligation allows
either typing the next reduct or proving agreement of the assigned arrows.
At a frozen J or a converted leaf it asks for agreement. Finite induction
suffices, with no decision procedure for typing.

For the closed schemas only, the actual BZ₂ assignment `oneLoop` is a
collapse. The raw witness at `kGoal` reduces to reflexivity on an argument
that itself reduces to reflexivity. No slot has this shape. Consequently
`loop_normal` rules out an open variable head even after untyped reductions.
The remaining proposition `LoopBreak` has three constructors, all at
`bare`, `loops.raw` and `kGoal`.

* A typed term takes a step whose reduct cannot be typed at the goal.
* A typed term forces J on the loop variable, possibly under other eliminations.
* A directly typed reflexivity term changes from a diagonal identity type
  to the goal by sort conversion. Its argument has a finite open path computation.

The following equivalence is checked. The third case is now excluded
by [open conversion](#open-conversion). The first two remain open.

```lean
theorem no_loopBreak_iff_exclusion {D : Signature} (ng : ∀ i, D.arity i = none) :
    ¬ LoopBreak ↔
      (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema)
```

In the forward direction, induction on the finite trace turns any typed
successor into a contradiction. This gives the negative premise of the
first constructor constructively. In reverse, every constructor already
supplies a term that can be abstracted over the three slots to inhabit K.
The equivalence does not identify the closed refutations with the stronger
claim about arbitrary assignments in `ProbeSound`.

### Open conversion

The original raw interpretation realizes the loop by reflexivity.
This gives terminating computations but loses the distinction between
the two endpoints of `kGoal`. The five `RawOpen*` modules adapt the raw
interpretation to keep the three variables unchanged. They use the same
syntax, reduction and substitution operations. Their fundamental theorem
covers the full mutual typing and conversion rules at `bare`.

In this interpretation, an identity proof can reduce to reflexivity
only if its endpoints are related. It can also reduce to a neutral.
Related neutral proofs agree on every variable head. Variable 0
is unrestricted. Variable 2 requires the Nat tree and both endpoints
related to the unknown number represented by variable 1. Every other
positive variable requires unrelated endpoints. These indices refer
to values in the test environment. The usual environment assigns
variable 0 to the loop. JY also tests the loop at variable 2. These
assignments leave the syntax and `HasType` unchanged. Applying J to
a neutral yields a neutral with no variable head. Two such results
are related at every decoded type. In particular a neutral type decodes
to the total relation. Empty and the proof-irrelevant types also use
the total relation, so consistency still relies on the original model.

The identity tree records the domain and both endpoint classes.
`Code.id` requires each endpoint to be related to itself. Accordingly
`Observed.target` takes both endpoint witnesses.
`Observed.target` recovers the target class from the principal argument
of J, even through a change of type. The motive respects that class.
This lets the proof compare J terms when the edge and the typing
derivation use different presentations of the identity type.
Natural numbers include finite successor chains ending in a neutral,
so elimination covers stuck arguments as well as numerals.

In `GpdRawOpen`, `loop_conversion` proves that every type convertible
to `kGoal` reduces to an identity over an identity. Its left endpoint
reduces to variable 0 and its right endpoint reduces to reflexivity.
`loop_j_motive` applies this to the result of a J motive.
`no_diagonal_conversion` rules out the conversion premise of
`LoopBreak.change` alone. More generally, `loop_no_refl` excludes
any trace from a typed candidate to reflexivity, without subject
reduction. Combining this with `loop_normal` gives

```lean
theorem loop_frozen {f} (h : HasType bare loops.raw f kGoal) :
    ∃ g, Whnf bare f g ∧ Frozen (erase oneLoop) g
```

The remaining obligation in `no_frozen_trace_iff_exclusion` is to
exclude a frozen trace starting at a typed candidate. If the trace
preserves typing, its endpoint gives the stuck case. A failure of
preservation can occur earlier. The interpretation permits a neutral
at the goal, so the trace theorem alone cannot discharge either case.

The theorem `loop_no_neutral_branch` excludes one way a root J could
return reflexivity. Suppose the scrutinee has type `Id A x x`, it is
neutral with no variable head, and the applied motive converts to
`kGoal`. Then the branch cannot reduce to reflexivity. To see this,
replace the scrutinee by a J stuck on a fresh variable. The two are
related, so the applied motive still exposes the two identity heads,
variable 0 and reflexivity. Substitute reflexivity for the fresh
variable. This preserves those four computations and leaves the motive
and x unchanged. The substituted J now computes to reflexivity, so the
motive interprets the branch at a type with incompatible endpoints.
The argument requires a nonvariable neutral because the open relation
distinguishes each variable head.

### The final J contraction

`GpdRawRelease` follows the finite trace from `double_path` one step
at a time. Each step either reflects to an ordinary open step or forces
a J on variable 0. In the latter case `Release` replaces just that J
by its branch inside the forcing context. Erasing the loop turns this
operation into one ordinary step. Other occurrences of the variable
stay open. Each earlier release must still lead to a frozen J.
After the last release ordinary steps alone expose reflexivity, and
its argument also has an open weak-head result.

```lean
theorem loop_last_release {f} (h : HasType bare loops.raw f kGoal) : LastRelease f

theorem no_last_release_iff_exclusion {D : Signature} (ng : ∀ i, D.arity i = none) :
    (∀ f, HasType bare loops.raw f kGoal → ¬ LastRelease f) ↔
      (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema)
```

This reduction uses typing only at the initial term. `loop_step`
preserves the open interpretation across ordinary computation. It gives
no syntactic subject reduction theorem. The remaining problem is to
exclude the final release **from a typed start**, including when the
forcing context is nonempty or earlier releases occurred.

`release_counterexample` checks why replacing typing by the open
interpretation loses essential information. The raw expression
`J Nat (Refl Nat (Refl Nat Zero)) (Var 0)` satisfies the open goal
relation and the erased double-path test. Releasing the slot immediately
produces reflexivity and violates the open relation. The theorem
`release_counterexample_untyped` now proves that this expression cannot
have type `kGoal` in `loops.raw`.

### Consecutive root releases

`GpdRawOpen` proves the following statements in `K1.GpdRaw`.

```lean
theorem slotBranch {T m b} (h : HasType bare loops.raw (.J m b (.Var 0)) T)
    (d : LoopTest T) : ∃ S, HasType bare loops.raw b S ∧ LoopTest S

theorem loop_no_slot_chain {f} (h : HasType bare loops.raw f kGoal) : ¬ SlotChain f

theorem loop_no_slot_branch {m b} (h : HasType bare loops.raw (.J m b (.Var 0)) kGoal) :
    ¬ RawOpen.path b
```

`SlotChain` allows zero or more consecutive contractions of a root
`J m b (Var 0)`, then arbitrary ordinary weak head computation to
reflexivity. Neither the argument of reflexivity nor its type annotation
needs to pass a further test. The proof uses each branch at its own
derived type. That type may change at every contraction.

`LoopTest T` interprets the type slot as Nat, the point as the neutral
variable 1 and the loop as variable 0. It requires an identity between
paths whose left endpoint computes to variable 0 and whose right endpoint
computes to reflexivity. Both endpoints inhabit the inner identity relation.
The test accepts `kGoal`. To see why it passes to the branch, apply the
motive with the endpoint and path still free. Instantiating them with
variables 1 and 0 only renames variables. The theorem `sample_progress`
lets the proof reflect the two identity heads and both endpoint computations
through that renaming. There are exactly two possible origins for the left
endpoint.

* If it comes from the path argument, apply the typed motive at Zero
  with a fresh path represented by variable 1. The neutral source and
  Zero are unrelated in the Nat interpretation, so this is a valid
  motive input. The resulting inner identity would have both a proof
  headed by variable 1 and a reflexive proof. The former requires unrelated
  endpoints and the latter requires related endpoints.
* If it comes from the ambient loop, applying the motive at reflexivity
  preserves the two distinct heads. This gives `LoopTest` for the branch.
  The argument uses conversion at the input and output of J, so it also
  covers converted presentations of the loop type.

In `GpdRawRelease`, `K1.GpdRaw.loop_remaining` strips this
initial sequence from the erased computation. In detail, `Remaining f`
provides a reachable `g` with a derivation at some type passing `LoopTest`,
a witness of `LastRelease g`, and proof that `g` is not a root J on
variable 0. The next contraction must therefore be an ordinary step or
a release inside a nonempty forcing context. Either can occur before the
final release. The following argument uses a different descent measure.

### Descent through forcing frames

`K1.GpdRaw.testedDescent` orders typed terms first by the maximum
nesting depth of Nat eliminators (`natDepth`), then by `sizeOf`.
Its consequence in `GpdRawRelease` is conditional.

```lean
theorem exclude_of_no_obstruction {D : Signature} (ng : ∀ i, D.arity i = none)
    (exclude : ∀ f T, ¬ Obstruction f T) :
    (∀ f, ¬ HasType D [] f kSchema) ∧ (∀ f, ¬ HasType D [] f uipSchema)
```

The induction hypothesis `MinimalTest f` excludes every smaller typed
term at **any** type passing `LoopTest`. A decrease in depth permits an
arbitrary increase in size. At equal depth the size must strictly decrease.
This allows descent into a branch
even when the erased computation selects a different branch. To restart
the computation, `inert_progress` permits a slot containing the type Nat.
Substituting Nat and variables cannot create a weak-head contraction.
Thus `testedDoublePath` reflects both identity heads from the test to the
original type, then applies raw soundness after erasure. The argument of
the resulting reflexivity itself computes to reflexivity.
`testedLastRelease` now applies to every tested branch.

For a frozen term, `testedHead` shows that the entire forcing spine is an
open neutral head. This excludes `ElimSquash` and `UnsquashEmpty` at
**any depth** on that spine. `Release.spine` recovers the typing required
by each parent all the way to the slot and records the branch typing.
The `freshApp` rule cannot supply such an application because shifting
the function by one rules out a release on variable zero.

| Outermost frozen form | Descent |
| --- | --- |
| J directly on variable zero | `slotBranch` transfers the test to the branch. |
| ElimNat | `natBranch` transfers the test to the zero case for every frozen target. |
| J on a frozen path | `pathBranch` transfers the test when the input endpoints are related by the open interpretation (`LoopRelated`). |

For Nat, the frozen target represents the unknown number. The typed
motive therefore gives the same decoding at a fresh variable. Substituting
zero for that variable preserves both identity heads, the computation to
slot zero and the computation to reflexivity. For J, related endpoints
allow the target to move to the source. A fresh stuck J represents the
nonvariable neutral path there. Substitution releases that fresh J while
leaving the ambient loop untouched. In both proofs the new decoding
supplies the inner endpoint relation required by the test.

An `Obstruction f T` carries typing, `LoopTest T`, `LastRelease f` and
`MinimalTest f`. Either there is an ordinary step, or the term has a
typed frozen spine with outermost `App`, `Fst`, `Snd` or a J whose
input typing has unrelated endpoints.

**Ordinary steps.** `Obstruction.critical` gives the following restrictions
on a minimal tested term, including when its first step is ordinary.

Here a **smaller input** means strictly smaller in size with no increase
in Nat depth (`LeastInput`). This comparison survives rebuilding the outer
frame, even when a sibling determines the maximum depth.

| Outer form | What remains possible |
| --- | --- |
| `App` | A lambda body cannot be a variable or, for a demanded Sigma domain, a projection of variable zero. No smaller function has the demanded Pi type. For a nonvariable neutral argument, no smaller argument has its domain type either. |
| `freshApp` | A lambda must have a different annotation from the newest domain and a nonvariable body. |
| `Fst` | The input cannot be a pair or reach a pair by `JBranches`. No smaller term has the demanded Sigma type. |
| `Snd` | The input cannot be a pair. For a neutral input, no smaller term has the demanded Sigma type and no J branch can be a pair. Otherwise a smaller typed replacement must fail the new fiber test. |
| `J` | The path is neutral and its identity type fails the test. For a nonvariable head the endpoints are unrelated and no smaller path has the demanded identity type. |

**Nat elimination.** `noMinimalNat` excludes every outer `ElimNat`.
Zero and unknown targets already permit descent to the base case.
For a successor, `unrollSuccessor` counts the observed successors. If
the tail is unknown, the motive at that prefix over a fresh variable
has the same decoding as at the original target. Substituting zero for
the fresh variable preserves the two marked heads. This gives a tested
motive at a concrete numeral in both cases.

Starting with the typed base, `iterateNat` applies the typed step branch
to each predecessor and the previous result. The two applications use
the actual substitutions in `natStep`. This can duplicate the branch
many times, but the maximum Nat depth is bounded by that of the two
branches, strictly below the original eliminator.

**Dependent frames.** `replaceApp`, `replaceSnd` and `replacePath` use
one substitution argument. At any decoded domain, a nonvariable neutral
index is related to a stuck J with a fresh path variable and the desired
replacement as its branch. The family therefore has the same decoding
at both indices. Releasing the fresh variable preserves the marked heads
and gives the test at the replacement. For `Snd`, taking the first
projection of a neutral yields the required nonvariable index. For `J`,
the argument keeps the endpoint fixed, so it works even for unrelated
endpoints.

**Lambda bodies.** Given an application of `Lam C b` to `a`, let
`Pi A B` be the demanded function type. The two domains may differ.
`betaBodyTest` finds a direct typing of `b` at some `E` under `C` and
transfers the test from `B.subst [a]` to `E.subst [a]`. The proof compares
the decoded Pi domains, specializes both fibers at the actual argument
and follows the body's final conversion in that extended environment.

If the body is variable zero, the argument itself passes at `A`.
For variable `i+1`, `dropVarTest` transfers the test to the lookup type
of variable `i` in the original context. Both witnesses are smaller.
For `freshApp`, `freshBodyTest` uses the same comparison at the loop slot.
The slot type lacks the second identity head, and older lookups ignore
the changed annotation. When the annotation matches, `freshLamTest`
still gives a smaller tested body of any shape.

`pairTests` handles conversion of both the pair annotation and the type
used by the projection. For the second projection, stability under the
first projection step identifies the fiber at `Fst (Pair P a b)` with
the fiber at `a`. Thus a projection redex gives a strictly smaller typed
component passing the test. The lemma `jCases` rules out paths
computing to reflexivity. The direct result types of `ElimSquash` and
`UnsquashEmpty` cannot pass the test even after conversion.

**Frozen frames.** Every release strictly decreases size
(`Release.smaller`) and never increases Nat depth (`Release.depth`).
If its result had the original tested type, minimality
would give a contradiction. `Obstruction.boundary` follows this failure
of typing through any sequence of applications and first projections,
reusing each final conversion. At the slot, the typed branch cannot have
the demanded type. At the first dependent frame (`Snd`, `J` or
`ElimNat`), if the released input has the required type, the new result
type must fail `TypeMatch` against the parent's demand. The original
match and the typed input spine are recorded in `ReleaseBoundary`.

`Obstruction.frozenFailure` strengthens this conclusion at the outermost
frame. In each of `App`, `Fst`, `Snd` and `J`, the immediate input is
minimal at the exact type demanded by the frame. Its release must fail
that typing, and `InputFailure` supplies a second `ReleaseBoundary` for
the input itself. In particular, a mismatch of the dependent result type
alone cannot explain a frozen outer `Snd` or `J`. Deeper dependent frames
can still have such a mismatch.

**First projections through J.** Suppose `Fst (J m b (Var 0))` passes
the test via a Sigma type. `sigmaDomain` records the test one domain edge
down the decoded tree. `slotDomain` transfers this `DomainTest` to the
type of `b` at reflexivity. The type can change during this step.

To see why the transfer works, the marked domain must accept slot zero
at its root and reject a particular neutral term one edge deeper.
Inverting the decoding leaves a Pi or Sigma head. Reflecting this head
before identifying the path slots gives a single domain expression
that specializes at every argument of the motive. The same origin
argument as for `slotBranch` now applies to that expression.

`JBranches` allows any nonempty chain of slot releases and J terms
whose paths compute to reflexivity. For the latter, `pathDomain` uses
agreement of the entire motive decoding. At each reachable branch
`q`, `Obstruction.fstBranch` gives a direct typing at some `S` with
`DomainTest S`. This particular `S` cannot match **any** `Sigma A' B'`.
Such a match would type the smaller `Fst q`, and `DomainTest.sigma`
would give `LoopTest A'`. In particular a pair supplies that conversion
in its own typing rule, so `Obstruction.noFstPair` excludes it. This
restriction is part of `Critical.fst` for ordinary and frozen inputs.

**Nested observations.** A `Probe` follows any finite sequence of
domain and fiber edges before checking the two identity heads.
`FocusTest .root` is `LoopTest` and `FocusTest (.domain .root)` is
`DomainTest`. Every binder on the route must accept a fixed closed
nonvariable neutral at its domain. This check rules out an identity
node, whose domain edges instead inspect endpoints. A leaf would
stay constant along the route and cannot pass the final test.

For a fiber, the same neutral serves as an index in every decoded
domain. Its being closed lets the proof specialize the body at that
index before splitting the path slots. Thus `slotFocus` transfers
the whole observation, even when the domain changes. `pathFocus`
uses agreement of decodings. `JBranches.descend` combines both cases.

`FocusedBelow probe p q` records a direct typing of `q` passing the
observation and a strict decrease from `p` in the lexicographic
order on Nat depth and size. Starting with `Obstruction.fstBelow`,
the following descents work without converting the selected type to
a Sigma. Each keeps the original bound.

| Form of `q` | Descent in `FocusedBelow` |
| --- | --- |
| `Fst r` | `fst` adds a domain edge and selects `r`. |
| `Snd r` | `snd` adds a fiber edge for neutral `r`. `sndRedex` selects the second component of an explicit pair. |
| `App g a` | `app` adds a fiber edge for a nonvariable neutral argument. `identity` selects the argument of an identity lambda when the argument differs from slot zero. |
| `J m b r` | `branch` follows mixed J chains. `pathCases` also gives descent to `b` for a nonvariable neutral path with related endpoints. |
| `ElimNat m b s r` | `nat` selects a typed iterate, including the base at zero iterations. A positive iterate decreases Nat depth even if larger in size. |
| `Pair P a b` | `first` or `second` consumes the corresponding edge and selects that component. |

For example, `Obstruction.noFstNatPair` excludes a J chain under
`Fst` ending in a Nat elimination whose target is not a semantic
successor and whose base is a pair. The tested domain descends to the
base and then gives a tested first component smaller than the obstruction.

**Dependent inputs through J.** At a neutral second projection input,
its first projection is a nonvariable neutral. The same argument works
for an application with a nonvariable neutral argument. Such indices
are related to the fixed sample. After following J branches,
`FocusTest.sigmaFiber` and `FocusTest.piFiber` use the fresh stuck J
argument of `replaceIndex` to move from the sample to any typed index
at the new domain.

Consequently `Obstruction.sndBranch` excludes every Sigma match of the
selected direct type. In particular `Obstruction.noSndPair` excludes
a pair at the end of the chain. `Obstruction.appBranch` excludes any
Pi match whose domain still types the original argument.
`Obstruction.noAppMatch` also permits a different argument if the
rebuilt application is smaller.

For identities between paths, `EndpointTest` records a computation to
reflexivity at either chosen endpoint. `InputFailure.pathBranch` finds
a branch type with both identity heads and the same endpoint observation.
The proof reflects the heads and computation before separating the slots.
It leaves the other endpoint free to change.

**Projection bodies in ordinary beta.** When the demanded domain is
`Sigma U V`, `betaProjection` transfers the observation from a body
`Fst (Var 0)` to `U`, or from `Snd (Var 0)` to `V.subst [Fst a]`.
The lookup of slot zero inside the lambda can use a converted Sigma.
The extended environment identifies its decoding with that of the
demanded domain. For the second projection the two fibers agree at
the actual first projection. Applying the projection directly to the
argument now gives a smaller typed term. `Critical.app` records both
exclusions in `BetaLimit`.

**JE — Mixed spines in ordinary beta.** `Rebuild A a b q S` starts
with the parameter at the demanded domain `A` and reconstructs the
body `b` on the argument `a`. It follows either projection and ordinary
applications to arguments weakened from the outer context. A change
of type needs both a type match and a typing at the new type. For example,
when `A = Sigma U V` and `V.subst [Fst a] = Pi W Z`, a typing of `x`
at `W` lets the spine rebuild `App (Snd (Var 0)) (x.shift 1 0)`
as `App (Snd a) x` at `Z.subst [x]`.

`Rebuild.subst` identifies the result with the actual reduct.
`Rebuild.focus` compares the rebuilt type with each typing of the
body in the extended environment. At a second projection it compares
fibers at the actual first projection. At an application the function
spine still contains the parameter, so it cannot be a weakened function
from the fresh application rule. The comparison allows different
lambda annotations and converted intermediate types.
`Rebuild.smaller` proves the strict decrease, `FocusedBelow.beta`
preserves an enclosing observation for an argument distinct from
slot zero, and `Critical.app` excludes every such reconstruction for
the ordinary application rule, including at slot zero.

For arbitrary bodies, `MinimalTest.beta` identifies a direct body type
`E` whose substitution passes the test. Whenever the reduct is smaller,
it cannot be typed at that substituted type. For the argument `Var 0`,
`MinimalTest.slotBeta` removes the size premise. Substitution preserves
Nat depth and never increases size, even for repeated uses under binders.
This does not supply a typing derivation for the reduct.

**JE — Frozen inputs.** `InputFailure.cut` propagates failure through
any number of applications and first projections. It places no
neutrality requirement on application arguments. At the slot,
`InputFailure.noBranchMatch` rules out a match to the demanded type
from every direct typing reached along mixed J branches. At a second
projection, path or Nat target, `InputCut` instead records the exact
result type match that every smaller, depth-bounded typed replacement
must fail. In particular the Nat motive at zero cannot match the
required result type. These restrictions apply off the release trace too.

**JJ — Substitution in application arguments.** `Rebuild.appSub` allows
the argument `x` to mention the parameter. It requires a typing of
`x.subst [a]` at the rebuilt domain, no size increase there, and Nat
depth bounded by the maximum for `x` and `a`. The proof compares the
two instantiated arguments using `Raw.inst_subst`. The function still
contains the parameter, which excludes the binder application rule.

`FitsSlot a` checks that lifting `a` across any number of binders takes
no more space than the variable it replaces and introduces no Nat
eliminator. It holds for `Var 0`, `Zero` and `Nat`. Substitution then
preserves Nat depth and cannot increase size in **any** body.
`Rebuild.both` combines two reconstructions under this condition,
so the parameter may occur repeatedly on both sides of applications.
`MinimalTest.fitsBeta` isolates the missing typing for arbitrary bodies.

For larger arguments, `Rebuild.applyFocus` transfers the result test
without either bound, given a reconstructed function and a typing of
the substituted argument. When both children reconstruct, each saves
at least one variable node (`Rebuild.tightBounds`). Removing the
application and lambda saves two further nodes and the annotation
`C`. Thus a second copy of `a` still gives strict descent when
`sizeOf a ≤ sizeOf C + 3`. `MinimalTest.noBoth` forces the opposite
strict inequality. Separately, for a body `fresh f`, if the argument
also has the annotated type, `MinimalTest.freshBody` rules out a direct
binder application typing as the source of the test. Reapplying `f`
would be smaller for every argument. An ordinary application typing
of the same syntax can still supply the test.

**JJ — Frozen inputs through dependent frames.** `Demand f g U p q T P`
starts at an input failure from `f` to `g` at type `U`. The current
subterm `p` releases to `q` and its parent demands type `T`.
For a replacement `w`, the predicate `P w` records the type matches
needed above the hole. Applications and first projections just pass
the rebuilt expression outward. Second projections, path eliminations
and Nat eliminations each add their own result match. For example,
under a second projection with fiber `B` and enclosing demand `R`,
the replacement must match `B.subst [Fst w]` to `R` and the previous
predicate must hold on `Snd w`.

`Demand.original` proves that the original term passes every guard.
`Demand.least` rules out every strictly smaller, depth-bounded typed
replacement passing them all. This excludes zero at a Nat hole and
any matching descendant along mixed J branches whenever the guards
hold. `Demand.slot` reaches the slot through arbitrarily many dependent
frames without deciding typability of intermediate releases.
`InputFailure.slot` gives an actual input failure at the slot if the
accumulated predicate holds for every replacement. In general, a branch
typed at the slot demand must fail that predicate.
`Obstruction.slot` keeps the outermost frame in the calculation.

**JK — Local failures below dependent frames.** Start with the
immediate input from `FrozenFailure.input`. The semantic test has
already dealt with the outer frame. Inside this input, `Demand.refute`
shows how to prove leastness at a hole without checking the conjunction
of all the guards on a proposed replacement. The new premise
`NoFrameGap` excludes a specific local failure at a dependent frame
along the demand. The proof proceeds by induction from the root.
Given leastness of the parent, try a smaller typed input. If rebuilding
the parent gives *any* typing at the parent demand, leastness gives a
contradiction. Otherwise the parent is itself an `InputFailure`, and
the rebuilt term has a direct type but no typing at the demand.

Applications and first projections preserve their direct result type.
For a second projection the two substituted fibers must differ, which
excludes weakened constant fibers by `cancelBinder`. A path frame
keeps the same endpoints. At a Nat frame the proof always uses
`Zero`, regardless of the proposed replacement. `FrameGap.noMatch`
rules out a match from every direct typing of the rebuilt term.
`FrameGap.noCommon` also rules out typed conversions of its result
and the demand to a common type in one universe.

Under `NoFrameGap`, `InputFailure.slotFailure` yields an actual
`InputFailure` at slot zero. The proof does not decide typability or
assume every replacement passes the guards. A slot failure excludes a
match from Nat, a typing of any of the three context variables at the
demand, and any common typed conversion of a direct branch type and
the demand. `InputFailure.noConstantMotive` closes the constant
two-lambda case given the direct branch typing, typed intermediate
beta steps and final conversion at a common universe.

**JK — Converted annotations.** `Rebuild.alternateFocus` allows the
spine to start at any type `U` available on the argument whose weakening
types the parameter inside the lambda. In particular, a rebuild at the
annotation excludes any typing of the argument there, even if the
demanded Pi domain differs. `MinimalTest.convertedDomain` handles
conversions from the direct argument type and the annotation to the
demanded domain in one universe. Both application rules also admit
eta contraction when the original function's direct type matches
the demanded Pi.

For a lambda applied to slot zero, `betaSlotChain` and
`freshSlotChain` exclude any body consisting of consecutive root
slot releases ending in ordinary computation to reflexivity. The
extended environment fixes slot zero and decodes every type assigned
to it as the same loop. This lets the slot argument run inside the
annotated context even when the annotation differs, without typing
the substituted body.

**JL — Following the loop through beta and projection.** The theorem
`noLoopRoute` excludes a `LoopRoute p f` for every typed term `f` whose
type passes `FocusTest p`. The route records the outstanding observation
as it follows the syntax. It can finish at a computation to reflexivity
for the root observation, or at the loop variable for any observation.
It can pass through a J on the loop and a J whose path computes to
reflexivity. These steps can alternate with beta and projection.

For example, start at `Fst (J m b (Var 0))`. Inspecting the first
projection puts a domain observation on the J. Releasing the slot
transfers that observation to the branch. If the branch is an application
of a lambda, continue into the body. If a pair is exposed there, follow
its first component with the original observation. This requires no
Sigma match on the branch and no typing of the released projection.
`Obstruction.noFstRoute` also allows a whole sequence of J branches
before this descent.

**Beta.** The proof of `betaRoute` uses two environments. One supplies
the semantic values used for decoding. The other replaces variables by
variable tags. A zero tag identifies the loop, and `Tracks` ensures
that its context entry decodes as the loop identity. On entering a
lambda the semantic environment receives the actual argument value.
The syntax receives tag zero if the argument is already tagged zero,
and tag one otherwise. Tag one carries no information about the
argument. The proof compares the two Pi fibers at the actual value
and obtains a typing of the original body in its annotated context.
For the binder application rule it first recovers the tail environment.
`freshRoute` cancels the shift so that the test applies to the original
body. Neither rule places a size bound on the argument or limits how
often it occurs. Ordinary computations to reflexivity in the tagged
syntax lift back through the variable renaming and then instantiate
in the semantic environment.

**Dependent frames.** A second projection of a pair follows its second
component using stability of the fiber under the first projection step.
A second projection of a slot J instead puts a fiber observation on the
J. An application to a slot J puts the same observation on its function.
A fiber observation can enter a pair's second component or a lambda
body using the neutral sample. At the outer frame, `Obstruction.noSndRoute`
allows any neutral input and `Obstruction.noAppRoute` allows any
nonvariable neutral argument. In particular, a lambda reached through
J branches need not accept the original argument at its annotation.

**JM — Neutral spines and Nat inside a route.** A `RouteHead` can
start at the loop and pass through applications, either projection, J
and Nat elimination. Empty and strict Empty eliminations are also
heads. Tag one alone cannot justify neutrality. A `RouteNeutral` term
can take ordinary weak-head steps before reaching such a head.
`LoopRoute.sndNeutral` follows the fiber through any such input.
`LoopRoute.appNeutral` does the same for an argument that also passes
`NoVar`. Reflecting the trace through the tags and replaying it in the
semantic environment preserves both required conditions.

For example, a second projection can now inspect a first projection
of a slot J inside a beta body. The outer projection requests the
fiber, the inner projection requests its domain, and the slot passes
both requests to the branch. Arguments of a neutral spine may contain
forgotten tags, since only its head must survive instantiation.

`RouteCount q n` counts successors through ordinary steps, literals and
explicit constructors. A stable neutral tail counts as zero. The
`nat` route continues at exactly `iterateNat s b n` for the tagged
branches. This works inside a beta body because the proof builds the
typed iterate in the source context and commutes tagging with iteration.
For an unknown tail it tests the motive at a fresh variable and then
maps that variable to zero. This does not assert that a stuck Nat
computes to zero.

**Dependent demands.** `Demand.reject` follows a typed neutral release
with its current probe and all accumulated guards. First and second
projections transfer the probe without any new hypothesis. In the
second case the release itself supplies neutrality. `DemandCover`
asks for a route on the branch at a slot, a usable neutral sample at
an application, related endpoints and a branch route at a J frame,
and a route on the base branch at a Nat frame. The last case uses
`Release.routeHead` and the zero count. None of these steps requires
the released term to satisfy the original dependent result matches.

**Open obligation.** The exact sufficient lemma for
`exclude_of_no_critical` in `K1.GpdRaw` is

```lean
∀ f T, Obstruction f T → Critical f →
  (∀ g, Release f g → ReleaseBoundary f g T) → False
```

`exclude_of_no_input_failure` separates this into ordinary steps and
frozen frames with `FrozenFailure`. The theorem `exclude_of_slot_repair`
suffices if ordinary steps are excluded and each resulting frozen
slot has a smaller replacement of no greater Nat depth at the demanded
type satisfying all the accumulated matches. The replacement may be
off the trace. Finding it, or independently contradicting the slot
mismatch, remains open. Alternatively, `exclude_of_local_gaps`
reduces the frozen case to excluding local frame gaps and ruling out
least typed slot failures below the outer frame. General dependent
motives need not come with the typed intermediate comparisons used
in the constant case.

The alternative criterion `exclude_of_routes` asks for a root route
from every remaining ordinary or frozen obstruction. Coverage is open.
For instance, when a nonvariable argument supplies a function used by
the body, tag one forgets the lambda needed for the next contraction.
A general treatment must retain enough of the argument's computation
or obtain the missing typing after substitution. The criterion
`exclude_of_demand_cover` separates ordinary steps, coverage of tested
inputs in the frozen case, outer applications lacking a usable neutral
sample, and outer J frames with unrelated endpoints. General coverage
is open. In particular, a forgotten tag can hide the head needed for
a Nat count, and the accumulated dependent guards alone do not supply
the required branch routes. Neither unconditional `no_last_release` nor
the full raw `no_K` and `no_UIP` has been proved.

**JO — Following a test from the outer frame.** The theorem
`exclude_of_demand_gaps` gives another sufficient criterion. Its two
premises are

```lean
∀ f T g, Obstruction f T → Critical f → Step bare f g → False
∀ f T g, Obstruction f T → FrozenFailure f g → ¬ DemandGap f g T
```

`TestedDemand` starts at the whole obstruction with the root test.
It records each projection and application, the current probe, and
the dependent matches required of any replacement. Thus the same
argument handles the outer frame and frames inside its input.
`Obstruction.demandGap` proves double negation of a gap for any
release. The proof uses a proposed refutation of all gaps to continue
descent, without deciding semantic tests.

* At an application, a test on the Pi fiber suffices to continue.
  Any nonvariable neutral sample that passes the codomain test supplies
  it, even if the actual argument is canonical. A surviving `SampleGap`
  rules out every such sample. In particular, the codomain cannot be
  a weakening, and no sampled instance can match the actual instance
  in the direction of `SampleGap.noMatch`.
* At J, a tested branch suffices even without related endpoints.
  A path gap requires unrelated endpoints, a failed test on the
  branch type and failure of the root test on the input identity.
* At a slot, a J with a tested branch, or a Nat frame with frozen
  target, the selected branch must have a `BranchGap`. For Nat this
  is the zero case. The branch is smaller, has the current observation,
  and cannot satisfy both the demanded typing and the accumulated guards.

`FocusExit` lets a smaller term stop at the root test, even if it
has no known `LoopRoute`. It also permits descent through pairs,
projections, rebuilt beta bodies, J branches and Nat iterations.
`Replug.transfer` consumes any prefix of the probe with newly typed
frames. A fiber may use either a second projection or an application
to any argument of the new domain. If the resulting term stays below
the original bound, `MinimalTest.noReplug` excludes every such exit.
For example, with one pending domain or fiber probe, a projection
always fits. `BranchGap.noSigma` therefore supplies a tested direct
type of the branch that cannot match any Sigma.

The ordinary step premise remains open. In the frozen case one still
has to exclude failed samples, the residual J path case, and tested
J or Nat branches where neither guard repair nor a smaller return to
the root test is known. The proof does not establish unconditional
`no_last_release`, `no_K` or `no_UIP`.

**JP — Ordinary contractions and frozen demands.** The new criterion
`exclude_of_forcing_gaps` has one premise after the no-globals hypothesis.

```lean
∀ f T, Obstruction f T → Critical f → ¬ ForcingGap f
```

`Obstruction.forcingGap` proves double negation of a gap. The frozen
case uses JO's `Obstruction.demandGap` and `DemandGap.forcing`. In the
ordinary case, `MinimalTest.ordinary` follows the actual step through
the tested frames. A first projection always descends. An application
or second projection can descend when the fiber passes the neutral
sample. A pair projection redex selects its component and a reflexive
J selects its branch. Nat selects the base or a typed iteration, which
can grow in size because it decreases Nat depth. Squash and unpack
cannot pass any probe.

**Which computations are lost?** `ProbeTrace` describes a sequence of
weak-head computations. A domain or fiber probe must expose Pi or
Sigma. Follow the domain or substitute the closed neutral sample in
the fiber, respectively. At the root two nested identities must appear,
with the left outer endpoint computing to slot zero and the right to
reflexivity. `FocusTest.trace` and `LoopTrace.focus` give the two
directions for an inhabited type in the loop context. The Pi and Sigma
sampling lemmas use the decoding of the binder itself, so the neutral
sample needs no typing derivation.

`ProbeTrace.instantiate` preserves the computations under any substitution
fixing slot zero. Thus a successful computation with a fresh argument
suffices for a dependent fiber. A motive computing successfully on two
fresh variables suffices even for unrelated J endpoints. Neither
argument requires a semantic test at the fresh variables.

**Where can reconstruction stop?** `Within` records the traversed frames.
Its bounds reserve one unit of size per pending projection. After
selecting a smaller term, `MinimalTest.frontier` tries to consume the
probe with newly typed projections or applications. A projection
always fits. An application must leave room for the remaining probes
or stay strictly below the original Nat depth. The proof works by
refuting every possible stopping point, without deciding conversion
or searching for an inhabitant of a domain.

Before JQ, the remaining cases of `ForcingGap` were as follows.

* At a regular beta redex, no `Rebuild` is available and a substituted
  body that fits lacks typing at its tested substituted direct type.
  The separate binder application rule (`freshApp`) still needs descent
  for a step of the weakened application.
* An application or second projection loses the trace at both the
  neutral sample and a fresh variable. A second projection also
  requires a nonneutral input. A J loses the trace at its branch
  and at the generic motive. Its path is neutral, and a nonvariable
  path forces unrelated endpoints.
* A selected term can reach a `Frontier` after a typed `Replug`.
  It admits no `FocusExit`, no Sigma match and, at a fiber, no Pi
  match with a typed argument that leaves room. This includes the
  remaining tested J and Nat branches.

**JQ — Which tests can still fail?** The premise of
`exclude_of_forcing_gaps` has the same form as in JP. The constructors of
`ForcingGap` now require more evidence. The same premise gives
`no_last_release_of_forcing_gaps` directly in the bare loop context.

**Comparing indices.** `Sampled A a` means that the open interpretation
of `A` relates `a` to the closed neutral sample. By `sampledFocus`, this
suffices to move a test from the actual fiber to the sample for both
Pi and Sigma. In particular, a fiber loss cannot occur over Unit,
Empty, strict Empty, strict equality or Squash. `DistinctSample.head`
reflects a weak-head computation back to the raw domain. After applying
the loop environment to the resulting head, only a universe, Pi, Sigma,
Id or Nat is possible. In the Nat case even a variable neutral has the
same unknown number as the sample.

For J on a nonvariable neutral path, `sampledJ` handles a target related
to the sample even when the two endpoints are unrelated. Compare the
target and path with two stuck J terms on the same fresh slot. Their
branches are the source and a reflexivity proof. Substituting reflexivity
for that slot releases both computations while fixing the motive,
source and loop slot. The resulting test transfers to the typed branch.
`DemandGap.path` now retains the motive scope and typing so this argument
also applies on the frozen route.

**Returning from a binder.** `Joins` records steps from two types to a
common reduct. `Joins.focus` transfers any probe along these steps without
requiring sort judgments for the intermediate types. Both ordinary and
fresh beta can use a replacement type joining either the direct body
type or the demanded fiber, after substitution for ordinary beta.
Variable bodies always return a smaller tested term. Ordinary beta can
also rebuild at any domain shared by the argument and the bound variable,
or remove an eta wrapper if its function has the demanded Pi type.
A matching fresh lambda returns its body by `freshBodyFocus`. A step under
weakening reflects to a step of the original function by `unshiftStep`.

**Reconstruction.** `FocusTest.binderTrace` shows that a pending probe
exposes a raw Pi or Sigma. `Frontier.binderStop` proves double negation
of a classified stop. If that binder cannot be matched by conversion,
`BinderLoss` records the trace. For every universe in which the initial
type is typed, the proof rules out the absence of a first step that
loses typing in that universe. `CheckedPrefix.conv` converts the prefix
up to that step. The initial type need not have a known sort.

**JT — Which slot supplied the loop?** `ProbeRead k i T` records the
same computations as `ProbeTrace i T`, with the left endpoint reducing
to variable `k`. The original trace takes `k = 0`. Weak-head determinism
makes this index unique, even under nested domain and fiber probes.
`ProbeEnv.reflect` lifts the trace through an environment of variables
and Nat. It returns the source slot that mapped to zero, even if
several slots had that image.

For an `InertIndex`, the loop environment gives a variable or Nat.
`InertIndex.fiber` replaces that index by a fresh variable and reflects
the successful test. If the reflected probe still read zero, it would
give the missing generic test. So it must read the fresh argument,
and the actual index must supply slot zero. `InertIndex.motive` repeats
this argument with separate fresh slots for the target and path of J.
These conclusions apply to both ordinary and frozen descent.

**Changing the type along a probe.** `LoopMap` compares types after
installing the loop environment. `Joins.loopMap` covers the previous
common-reduct case. `ProbeMap` also permits substitutions fixing zero
and changes between Pi and Sigma. A domain probe ignores the fiber.
A fiber probe compares only the fibers at the closed neutral sample.
At the root, two nested Id types can have different point types and
points if the corresponding outer endpoints join. These comparisons
compose. `LoopMap.focus` uses the typing of the replacement to recover
a semantic test from the transferred trace.

**JY — Computed loop paths.** The variable-headed case of a failed J
branch is closed. This includes a path that takes arbitrarily many
ordinary steps to reach a variable. The proof does not require typing
of any intermediate reduct.

* In one environment, the point and the loose slots are Zero. The
  type slot is Nat. Neither Zero nor Nat can be an identity proof.
  Reflecting the variable head therefore leaves only raw slot 0
  (`pathVariable`).
* In a second environment the loop is variable 2. The revised
  `RawOpen.ident` permits that head only at the Nat tree with both
  endpoints in the unknown number class. The guard is stable under
  changing either endpoint within its class. The full mutual
  interpretation still applies to this environment.
* A code for the Nat tree must compute to Nat. Reflecting that
  computation and the neutral point computations back to the usual
  loop environment recovers the loop's path type. The computed path
  is related to variable 0 there. `computedSlotFocus` now transfers the
  test to the typed branch by applying `slotTestAt`.

**Which indices can lose a probe?** A `QuietIndex` cannot compute to a
head that fires a forcing frame or supplies a constructor inspected by the
probe. This includes every neutral, even one that takes steps.
`QuietEnv.reflect` identifies the slot read by a successful probe. A step
inside a quiet substitution can neither expose a constructor nor return
a variable through a pending frame.

Reading a generic argument or target rules out admitting variable 1
in its domain. Otherwise the same probe would read variable 1 in a
decoded type, where the reflexive endpoint requires related endpoints
and variable 1 requires unrelated ones. Only an identity can reject
that variable. The two environments above then give `FiberLoss.slot`
and `MotiveLoss.slot`. In a loss, a quiet index must reduce to
raw variable 0 and its domain must decode to the loop's path tree (`LoopCode`).

**Returns and reconstruction.** `LoopRelated.beta` retests the demanded
and direct fibers for every semantically related replacement argument,
including untyped replacements. `FailedReturn` checks every affordable
term joining the selected result at every type reachable by `LoopMap`
from either test. Only the final term needs a typing. In particular,
`SubstitutionLoss.fits` removes the size alternative when the argument
joins a `FitsSlot` representative such as variable 0, Zero or Nat.
`freshAnnotation` forces a mismatched annotation to compute to an
identity with both endpoints in the unknown number class.

`Replug.component` can switch to an independently typed term at the
exposed domain, sample fiber or fiber at a typed argument. This works
even with `BinderLoss`. The new term can use any type reached by
`LoopMap` from the component. Each switch consumes one probe edge.
The new selection and reconstruction rules allow additional routes
to a frontier. Every such stop has to satisfy `Frontier.missing`.

**JZ — Exact slot reads and independent returns.** The same conditional
criterion applies to the strengthened `ForcingGap`. Both ordinary and
frozen descent can now select an independently typed term at a
`ReturnSite`. At a failed return, `Missing f i T` excludes every term
that fits the remaining depth and size budget (`Room f i`) at every
type reached from `T` by `LoopMap i`. The term need not join the
contractum. A successful selection can still stop at a frontier.

* `ProbeRead.specialization` gives both directions. Once a generic
  computation reads slot k, the specialized probe succeeds exactly
  when the replacement for k computes to variable 0. Determinism
  identifies the same nested binders and endpoints even when the
  substitution enables new steps. `ReadsArgument.exactly` and
  `ReadsMotive.exactly` apply to arbitrary raw replacements. In the
  latter theorem the path argument is unrestricted.
* `uniformBeta` chooses a single direct body type E before the argument
  or probe. For every semantically self-related argument, all probes
  agree on the demanded and direct fibers. `UniformLoss.related`
  therefore uses the same E throughout the original argument class.
  `UniformLoss.fits` tests substitution by any self-related `FitsSlot`
  with a successful demanded trace. No join to the original argument
  is required.
* `freshForm` computes the annotation to an identity, its point type
  to variable 1 and each endpoint to variable 0. The Nat interpretation
  restricts the point type. Interpreting the type slot as an identity
  rules out literal Nat and distinguishes the point from loose slots.
  `inert_progress_id` reflects computation in that environment. These
  are separate weak-head computations. They do not establish conversion
  of the annotation or transport typing between contexts.
* `LoopTrace.allFibers` specializes a successful closed sample at any
  raw argument. `Component.follow` can cross several Pi or Sigma
  binders, with type changes along the way. Only the final replacement
  needs typing. `Component.decreases` justifies induction on probe cost.

**JZ obligations at a minimal obstruction.** Both
`no_last_release_of_forcing_gaps` and `exclude_of_forcing_gaps` still
require excluding the following cases under `Obstruction` and `Critical`.

* Application or second projection loses the sample at a `DistinctSample`
  index. `MissingFiber` holds at every raw argument whose fiber passes
  the trace. A quiet index computes to slot 0 at a `LoopCode` domain.
  For application, if slot 0 itself has that domain typing, the argument
  must literally be slot 0 (`MissingFiber.canonical`). The decoded code
  alone does not supply that typing. For second projection the input
  must be nonneutral.
* J loses the branch on a nonvariable neutral path with unrelated
  endpoints and a `DistinctSample` target. `MissingMotive` covers every
  target and path passing the trace. A quiet target computes to slot 0
  at a `LoopCode` domain. In that case `MotiveLoss.source` rules out
  every variable head for the source and puts it in either the sample
  class or the reflexivity class. Nonquiet targets remain possible.
* Beta has no original rebuild or eta return and satisfies `UniformLoss`.
  Both families lack independent returns at every successful raw
  instance. No typed replacement with a tested demanded fiber gives
  an affordable rebuild. At a typed, tested slot 0 the size condition
  is automatic (`UniformLoss.noSlotRebuild`).
* A fresh lambda has a syntactically mismatched `TailForm` annotation,
  a nonvariable body and missing returns at both tested types.
  Alternatively the original function steps and the demanded fresh
  type has no affordable return.
* Reconstruction stops at a `BinderLoss` or a matched Pi. No affordable
  independent component is available even after multiple probe edges.
  At a matched Pi a domain probe lacks an affordable typed argument
  and a fiber probe lacks an affordable typed application.

Unconditional `no_last_release`, `no_K` and `no_UIP` remain open.

**KJ — Projection prefixes and J path replacement.** In both ordinary
and frozen descent, all six failure cases of `ForcingGap` now require
`Projected f i p`. The original term f consists of p under zero or more
first and second projections. The restriction concerns the frames
*above* p. The failing term p can itself be an application.

* `Within.split` shows why. Descending through an application saves
  the entire size of its argument after paying one unit of probe cost.
  Every further projection preserves the saving. The current typed
  term then fits `Room f i` and witnesses its own return, contradicting
  `Missing`. Along a projection-only prefix the depth is unchanged and
  the size difference equals the probe cost. Thus `Projected.room`
  identifies the exact local bound with `Smaller q p`.
* `ProbeTrace.replaceQuiet` reflects a successful computation through a
  fresh slot. If a quiet argument cannot supply variable 0, the probe
  succeeds with every replacement. In the J case, `PathSeparation`
  accepts every raw path at every target related to y, even if y is
  nonquiet. At every target related to x it rejects every quiet path
  that cannot supply the loop. Success there would transfer to the
  reflexive branch by `LoopRelated.branchTrace`. These are statements
  about traces. They do not type arbitrary replacements.

**Remaining KJ obligations.** The premise of both
`no_last_release_of_forcing_gaps` and `exclude_of_forcing_gaps` is still
to exclude `ForcingGap f` under `Obstruction f T` and `Critical f`.
The JZ restrictions above continue to apply.

* Application and second projection can still lose the sample at a
  `DistinctSample` index. At no greater depth, a typed application
  with the same family and a successful fiber cannot be smaller, even
  if the function, domain and argument change (`MissingFiber.appBound`).
  A replacement pair with the same family and related first projection
  obeys the corresponding bound (`MissingFiber.sndBound`).
* J still admits a nonvariable neutral path with unrelated endpoints
  satisfying `PathSeparation`. With the same motive, point type and
  source, a typed branch and typed path to a related target cannot
  have smaller combined size at no greater combined depth
  (`MissingMotive.noShorter`).
* Beta still requires excluding `UniformLoss`. If the argument checks
  at annotation C and the body is `fresh p` with direct type E,
  p cannot check at `Pi C E` (`UniformLoss.noFreshBody`).
  Fresh application still allows a mismatched `TailForm` annotation
  or a stepping function. `Missing.freshBound` rules out a shorter
  weakened function at a mapped codomain within the depth bound.
* The frontier case allows application frames. A successful return can
  still encounter `BinderLoss` or a matched Pi with no affordable next
  step. Even a different typed pair at a mapped Sigma is unaffordable
  (`Frontier.noPair`), as is a typed application at a mapped Pi for a
  fiber probe (`Frontier.noApplication`).

Unconditional `no_last_release`, `no_K` and `no_UIP` remain open.

**KK — Identity endpoints and beta expansion.** Both ordinary and
frozen J descent now require `IdentityCrossing A x y` whenever A
reduces to an identity. There are three remaining directions.

| Source class | Possible target classes |
| --- | --- |
| Nonvariable neutral (sample) | Reflexivity or loop slot |
| Reflexivity | Loop slot |
| Loop slot | None |

* `identityClasses` uses the open interpretation for arbitrary sound
  indices. A variable head must come from raw slot 0 and the domain
  must decode to the loop code. In particular, a distinct application
  or second-projection index at an identity must be in the slot or
  reflexivity class. For J, related endpoints and sample targets were
  already excluded. A slot source and reflexive target make the path
  itself a smaller root witness, even under projections
  (`MinimalTest.identityPath`).
* At **every** point type, `PathSeparation.sound` now rejects all
  semantically sound paths from x to a target related to x. The sample
  case uses quiet replacement, the slot case uses the tagged code and
  the reflexive case transfers directly through the motive. The target
  class of y still accepts every raw path. Soundness here means
  `RawOpen.Sound`, which follows from typing.
* `Rebuild.Expansion` permits growth at any number of nested
  applications, including in both children and before further
  projections. It requires the substituted arguments to check, and
  proves typing and test transfer independently of size. For every
  typed replacement z with a tested fiber, `UniformLoss.expand`
  excludes an affordable final result, including at a common alternate
  starting type. For trees built from the parameter, weakened terms,
  projections and applications, `UniformLoss.copyBound` requires
  `sizeOf C + sizeOf a + n + 2 ≤ n * sizeOf z` for n parameter uses
  when z fits the original redex's Nat depth. With z = a and two uses,
  this requires `sizeOf a ≥ sizeOf C + 4`.

**KO — Replacement terms and beta costs.** Ordinary descent
now uses `Rebuild.Replay` for beta and for a fresh lambda with a
mismatched annotation. A replay supplies a typed replacement and proves
that its type has the same open interpretation as every typing of the
original body in the specified environment. The replacement term itself
can be unrelated to the body.

* `Replay.direct` checks a common reduct of the interpreted types for
  every direct typing. Variables, annotated pairs and Nat eliminators
  give starting cases. A first projection needs only the pair type
  comparison. A second projection also requires equal interpreted
  subjects. For ordinary applications outside the fresh syntax, the
  function can change and the arguments need only join after
  interpretation. Only the replacement argument has to check at the
  replacement domain.
* `Replay.path` transfers through J when the interpreted motives agree
  and the interpreted paths join. The identity codes relate the
  targets. A new branch just has to check at the new base case.
  This is a reconstruction rule, and leaves KK's failed J tests open.
* `UniformLoss.replay` excludes every affordable replay at every typed
  replacement index with a tested fiber. The annotation case excludes
  every affordable tail replay. Both conclusions are local to those
  gap constructors. A successful replacement can still lead to the
  separate reconstruction frontier.
* `usesAt` counts all occurrences, including under binders and in
  annotations. If lifting z costs at most k extra units per occurrence
  and `natDepth b + natDepth z` fits the redex depth, a typed expansion
  at a tested z requires
  `sizeOf C + sizeOf a + 2 ≤ usesAt 0 b * k`.
  This also holds for a replay no larger than the substitution when
  the replay itself fits the depth bound. For a closed z with no Nat
  eliminator and `sizeOf z ≤ sizeOf a`, an expansion needs at least
  two uses. Below the size threshold, `UniformLoss.typingLoss` excludes
  typing the substitution at any type reached by `LoopMap` from either
  fiber, for arbitrary body syntax.

**KQ — Open and erased computations under projections.** For an
`Obstruction f T`, `Obstruction.splitRun` follows any `Projected f i p`.
This covers the six non-frontier cases. The two computations in
`SplitRun i p` use the same stack of first and second projections.

* Open computation must freeze on the loop, possibly before exhausting
  the stack. `testedReductHead` gives a neutral head at that stop without
  assuming a typing for the reduct. At a pair the computation continues
  in the selected field. Erasure must consume the whole stack and reach
  reflexivity with a path argument.
* `SplitRun.after` preserves both requirements through ordinary steps.
  In particular they apply to the actual beta substitution and the
  mismatched fresh body, regardless of size or typing. `ProbeRun.noShift`
  excludes every weakening from the shorter context, including after
  further reduction. `SplitRun.head` rules out every ordinary endpoint
  except a frozen term or a pair with the required continuation.
* `SplitRun.snd` forces the non-neutral input to compute to a pair.
  `PairLoss.endpoint` shows that if the second field fits, the pair
  cannot retain the original Sigma typing in this gap. The proof moves
  the fiber test along the two first projections. Only the second field
  is charged against the budget.
* `SplitRun.freshLambda` rules out a stuck function in the shorter
  context. `LambdaLoss.endpoint` follows a fresh step all the way to
  a lambda. At any typing with the required domain and a tested
  codomain, a matching annotation forces the body over budget. For
  either annotation, every affordable tail replay is excluded.
* `SplitRun.app` allows an open neutral function or a lambda whose
  instantiated body continues both computations. `ApplicationLoss`
  excludes affordable beta replays at any typed lambda endpoint and
  tested argument. `SplitRun.path` forces a release inside the J path
  and an erased computation through the branch.

The new endpoint exclusions are local to their gap constructors.
A successful return can lead to the separate reconstruction frontier.
For example, proving that a computed pair keeps its Sigma typing and
that its second field fits would remove the second-projection case
from the remaining premise.

**Remaining KQ obligations.** Both `no_last_release_of_forcing_gaps`
and `exclude_of_forcing_gaps` still require
`∀ f T, Obstruction f T → Critical f → ¬ ForcingGap f`.
All seven cases remain open under KO's restrictions and the additional
conditions below.

| Case | What still needs to be ruled out |
| --- | --- |
| Application | A lost sample with a neutral function or a computed lambda without an affordable replay. The erased function must reach a lambda. |
| Second projection | A lost sample with a computed pair whose second field is too large or whose original Sigma typing is lost |
| J | A separated motive with a releasing path and a successful erased branch, including KK's identity crossings |
| Fresh function step | A computed lambda lacking a suitable typing or affordable return, including mismatched annotations |
| Mismatched annotation | A body that uses the slot and continues both computations without an affordable tail replay or return |
| Beta | A substitution that uses the slot and continues both computations despite failed reconstruction or excessive growth |
| Frontier | A blocked binder match or a matched Pi without an affordable domain witness or application. `Frontier.notPair` excludes a syntactic pair at the stop. |

Unconditional `no_last_release`, `no_K` and `no_UIP` remain open.

**KW — Descent by erased computation time.** `Timed n i e` counts two
ticks per weak-head step and one per field selected by the probe. A final
reflexivity with a path argument costs zero. `ProbeRun.timed` and
`Timed.run` relate this count to KQ's erased computation. The weights
make both moving a projection onto the probe and selecting a field
strictly cheaper. An ordinary step or a release saves two ticks.

`ErasedTime.descent` uses strong induction on this count. At a
`ShortestRun n i p`, no typed term passing its own focus test can have
a shorter erased run, even at a different probe or type. The starting
typing and test are supplied separately. This removes the size and Nat
depth limits on a return with fewer ticks. It also bypasses the
reconstruction frontier, since a tested return with a shorter run
needs no typed outer projections. A return without such a run may
still be useful to KQ.

`ShortestRun.gap` excludes first projections, pairs, neutral second
projections, direct Nat contractions and all J cases with a tested
branch. In particular, a computed pair retaining the original Sigma
typing is impossible regardless of field size. After a nonempty
ordinary function computation, `appInput` and `freshInput` exclude
the original Pi typing at the endpoint even if intermediate typings
are lost. At beta and fresh endpoints a tested replay with the same
erasure as the returned term is excluded at any size.

**KX — Eliminating Nat typing loss.** `ShortestRun.noNat` rules out
every directly typed Nat elimination passing its focus test at a shortest
run. The immediate target reduct may still lose its typing. Instead,
`NumEval.exists_of_typed` uses raw soundness to normalize the entire
erased number, preserving literals and successor constructors. This
closed result has an open Nat typing. To prove `NumEval.focus`, follow
the open number through its known prefix. If the observation ends in
an unknown tail, give the motive a fresh variable there and specialize
it to the remaining erased suffix. This preserves the test even when
the suffix contains further successors.

`Ahead p q` allows weak-head steps inside any subterm, including under
binders. `Ahead.beta` handles duplication and deletion by substitution.
`Ahead.step` matches a source step with zero or one steps, and
`Ahead.timed` preserves a successful probe with no increase in ticks.
KW already handles a direct Nat contraction. Otherwise the first
target step or release spends two ticks. Precomputing the rest of the
number gives a strictly shorter typed, tested elimination, contradicting
minimality. This argument needs no typing of the intermediate target.

**KY — Weakening and the three remaining cases.** `Weakening.typed`
inserts a context prefix below any number of binders in the bare
signature. The proof transports typing, direct typing, conversion and
elementary edges together. In the delicate `freshApp` case, inserting
a prefix of length r at the front moves the old variable to index r.
Weaken the function by r + 1 slots, then use ordinary application at
that index. Substitution gives exactly the shifted result type.

Consequently `freshOrdinary` lets `ShortestRun.gap` apply
`ShortestRun.appGap` to the identical term at the identical time and
probe. This removes the separate fresh constructor. It does not rule
out a shortest application whose argument is the newest variable.

`StrictAhead p q` requires one erased head step followed by arbitrary
precomputation to the erasure of q. The first step saves two ticks.
`StrictAhead.release` includes an ordinary prefix followed by a release.
The intermediate terms need no typing. `ShortestRun.strict` excludes any
typed, tested replacement of this form. The three repair lemmas
lift the saving through the outer elimination.

**LB — Shortest runs after KY.** `FiberLoss.noRelease` eliminates the
release alternative of `ErasedTime.secondInput` at a shortest tested run.
If the input reached a release, its first projection would be stuck
after installing `natLoop`, even on a spine containing squash elimination.
That makes the projection quiet. By `FiberLoss.slot`, the raw projection
would then compute to variable zero, contradicting uniqueness of its
stuck head. A literal pair already contradicts `pairEndpoint`. Thus
`ShortestRun.secondPair` forces at least one ordinary step to a pair.

At a lambda retaining its Pi typing, `lambdaStart` rules out a nonempty
function computation. At direct beta, `betaMap` tests a precomputed
return against both the direct body type and the demanded fiber at
any related argument. The replacement argument needs no typing of its own.
`fieldMap` gives the analogous test for second fields. Both lemmas
allow a change of result type along a `LoopMap`.

For J, `LoopNeutral.releaseHead` forces the open release endpoint to
satisfy `Head`. `StrictAhead.pathTime` saves time before the outer J
contracts. Consequently `PathBudget` rules out any typed, tested J on
that quicker path whose branch fits the original branch time, even
with a different motive, identity type and probe.

**LC — Direct substitution and the path clock.** `Substitution.direct`
preserves direct typing in the bare signature. Its environment must
directly type each variable image at its instantiated lookup type
under every additional context prefix. This lets the proof extend
the environment under binders. For `freshApp`, the tail environment
types the function, and the image of slot zero supplies an ordinary
argument. Instantiating first with a shift proves `Substitution.weaken`.
This discharges the prefix condition for `Substitution.single`.

At a tested beta redex, `uniformBeta` supplies a direct body type.
`ShortestRun.noDirectArgument` rules out any representative that is
related to the original argument at the requested domain, can be
precomputed after erasure, and has **direct** typing at the lambda
annotation. Substitution types the return, and precomputing every
copy of the argument preserves the time saved by beta. In particular,
the original argument cannot have this direct typing. A derivation
ending in `HasType.change` alone does not meet the premise.

`BetaPrefix T p` allows any number of ordinary head steps from p
before a beta redex whose argument and body have direct typings
at the annotation and in the extended context respectively. The
substituted body type must match T by equality or conversion.
`BetaPrefix.result` recovers a typed strict precomputation and joining
first projections. This excludes such prefixes in the function at
the requested Pi, in the pair input at the requested Sigma, and in
the J path at the requested identity with any related target.

`PathTime.root` uses `testedDoublePath` to check the argument of the
final reflexivity without adding ticks. Thus even a non-strict
precomputation of the J path cannot have a root-tested type. When
the point type computes to an identity, `ShortestRun.identityPath`
excludes the slot-to-reflexivity direction. The remaining endpoint
classes are sample to slot, sample to reflexivity, and reflexivity
to slot.

**Wave 12 — Recovery through ordinary evaluation.** `Recovery.Checked p R`
means that some typing of p decodes to R in `natLoop`. Recovery follows
the actual first field of a pair and the actual argument of a function.
It descends by ordinary step count, then by term size when a forcing
frame stays frozen. It handles nested projections, ordinary and fresh
applications, J on a computed reflexivity and Nat recursion.

`Recovery.Visit` follows head steps and forced operands. A `BetaFault`
is a visited typed application whose function computes to a typed
lambda with the caller's Pi tree. The argument lacks direct typing at
the annotation, and **no typing of the substituted body** has the
requested fiber tree. A `SlotSite` is a visited directly typed J whose
path computes to variable zero. Every focus test on its direct type
transfers to its branch. Both sites require a result tree different
from the constant true tree.

The new witnesses are double-negated. A contradiction from each
alternative suffices constructively. A slot site alone can occur in
well-typed terms. The open question is how to exclude it together
with the outer test and shortest-run constraints.

**Remaining Wave 12 obligations.** `no_last_release_of_timed_gaps` and
`exclude_of_timed_gaps` still require
`∀ n i p, ShortestRun n i p → ¬ TimedGap n i p`.
All three constructors remain.

| Case | What still needs to be ruled out |
| --- | --- |
| Application | If the function reaches a lambda, `ShortestRun.applicationFault` requires a `BetaFault` in the application. If it reaches a release, `Recovery.function` requires a `BetaFault` or `SlotSite` in the function. The LC restrictions on Pi repair and beta replay still apply. |
| Second projection | `ShortestRun.secondFault` requires a `BetaFault` inside the computed pair input. Otherwise `Recovery.second` recovers a tested typing of the second field on its shorter run, even if the pair lost its original Sigma typing. |
| J | `Recovery.path` requires a `BetaFault` or `SlotSite` inside the neutral nonvariable path. The outer motive separates the endpoint classes, the branch fails its test, and the LC path clock and repair exclusions still apply. |

`Timed.splitJ` gives the exact cost of J as the path time plus two ticks
for contraction plus the branch time. `PathTime` ends at any reflexivity.
Only the final root probe requires its argument to be a path.

`Obstruction.timedGap` starts this descent at any typed tested
`Projected` site in KQ. It gives a double-negated witness bounded
by that site's erased time. `exclude_of_joint_gaps` suffices if the
KQ and LC gaps can be ruled out together. Their subjects may differ.
KW does not discharge the seven original constructors individually.
Unconditional `no_last_release`, `no_K` and `no_UIP` remain open.

### Remaining work on independence

The unconditional syntax-only refutations cover `Core.Deriv`. The
`Full` refutations still need the canonical semantic families. The closed
`HasType` results are conditional. Arbitrary signatures can declare
inhabitants of the schemas.

For an empty or suitably sound signature, one can either prove `¬ Hit D`
or produce a covered representative from each specialized raw judgment. The earlier
`Ready` route needs a change of representative or a larger grammar.
A general reconstruction proof must align independently reconstructed meanings, handle noncanonical
annotations and fresh application, and interpret the last `TypeMatch`.
The edge premise of `StableConv.ofConv` remains open for unrestricted
`Edge`, including forcing positions. General contexts, levels, large
types, globals, strict equality and squash still need a sound interpretation.

## Reading the judgments

`K1.Typing` defines weak-head steps and the mutual inductive judgments for
the non-nominal core. Read `HasType D G e A` in a valid signature and a
well-formed context (`Context D G`, newest domain first). `Direct` records
the syntax rule before a possible change of type. `freshApp` includes the
binder form of application as a rule. General weakening remains open.
`JScope` binds a fresh endpoint followed by a fresh path. The negative result
excludes the fixed-endpoint telescope from that rule, without claiming a
semantic independence proof for K. Strict equality has no eliminator.

`Conv D G A a b` is a finite path at a common type. Every vertex carries
typing evidence. `Edge` alone is only a candidate step. `K1.Conv` proves
equivalence on the subtype of typed terms by reversing and appending paths.
Dependent congruences expose typing obligations for the changed domain or
tail. In particular `snd` checks the right projection at the left fiber.
For functions into Unit, eta compares applications at Unit even for two
neutral functions. `unit_triangle` also takes the path through the constant
lambda. Sigma eta observes both projections. There is no coinductive eta.

`Whnf` and `Check.Equal`, `Check.Types`, `Check.Rigid` describe finite
comparison traces with an abstract synthesis graph. Neutral prefixes stay
rigid. Forcing can reduce a stuck eliminator's operand where Rust retains
the original. Linking these traces to typed conversion and proving executable
Rust checker refinement remain open.

## A checker that runs

`check` is a program that checks real declarations of the library, data types included. What it accepts follows
the rules, by a proof. Both Rust kernels lack that.

```sh
heather-k1 check lib/std/core/range.hthr --root lib --wire-out range.k1   # from the root of the repository
lake build check                                                       # here
.lake/build/bin/check range.k1
```

The last command prints `1069 declarations, 1201 globals. Part 0 of 1: 0 refused, 0 not finished, all others accepted`.
It takes about a second. A second argument limits the steps for each declaration (1,000,000 if there is none).
Large files need a large stack: `ulimit -s 1000000`.

**What is proved.** Each function returns its answer together with a proof, and the compiler erases the proof:

| Function | What its answer proves |
| --- | --- |
| `infer G e` | a type `A`, and `Direct D G e A` |
| `verify G e A` | `HasType D G e A` |
| `sameType G A B` | `Conv D G (.Sort u) A B`, for some `u` |
| `sameTerm G T a b` | `Conv D G T a b` |
| `accept budget d x` | if the declarations `d` are `Checked`, then so are `d` and `x` together |

`good_all` puts the last one together for a whole file, in any order, so several processes can share a file. Then `Checked.empty_needs`
([one check for all levels](#one-check-for-all-levels)) says that a proof of `Empty` in it would need `Sort(3)`.

**What isn't proved.**

* That it finds an answer when there is one. A refusal can be a gap in the search.
* That it ends. That's why there is a limit on steps.
* That `Read.lean` reads the file correctly. But `Write.lean` writes what was read in the same format, and `check` stops unless that is the
  same file, byte by byte. So nothing in the file is left out or exchanged. A mistake that both have in common would stay.
* That the elaborator wrote what the source says.
* You also trust Lean's kernel and its compiler, which makes the program from the proved functions.

**How it works.** `Checker.lean` has typing and comparison, `Accept.lean` has declarations. A term computes only as far as
a question needs, and a definition unfolds when nothing else is left. When two calls have the same head, their arguments are compared first.
Each term on the way is typed again, because nobody has proved for these rules that computation keeps
types. That is most of the work. `Memo` keeps the types and comparisons that are known already.

**A machine that doesn't type each term again** (`Machine.lean`). Compute `f (2 + 3)` with `f = λ x. x * x + x`. The checker used to write `(2+3) * (2+3) + (2+3)` and type
all of it anew, at every step, and for tables of thousands of entries that never ended. The machine keeps the body `x * x + x`, which was typed once with an unknown `x`, together
with a note that `x` stands for `2 + 3`, and computes `2 + 3` at most once. The typing of the filled-in term follows from the two by a theorem (`Good.typed`), and each step of the
machine is a theorem as well (`enter` for a call, `graft_app` for a recursor, `plus` for an addition that is written out). One thing isn't known in general: that the function that comes out of a computation
takes the type that the argument has. So the machine compares these two types when it runs. Mostly they are the same text.

* **When it is used.** First the checker without it gets the number of steps that you give, since that is quicker for most declarations. What isn't finished then goes to the machine, with 20 times as many of its short steps.
* **What is kept for later declarations** (`Grow.lean`). What was found out about the inside of a definition holds after more declarations, too. So the decoder of x86 is typed once for a whole run, not once for each test.
* **Large terms that are equal** (`Expr.same`). Two terms can be equal, with parts that are used many times, and be built apart. Comparing them part by part takes a time that doubles with each level. For terms with 256 parts or more, the
  checker remembers by their addresses which pairs were equal. The result can't depend on an address, by a proof.

**Short contexts** (`Rename.lean`, `Thin.lean`). The same comparison often comes up at many places inside a proof, each with other
variables around it. For `x + 0 = x` under `λ (A: Type) (x: Nat) (h: P(A)) => …`, only `x` matters. So the checker first drops the variables
that a question doesn't use, answers it there, and keeps that answer for all such places. `Conv.rename` proves that the answer holds in the long
context too: a derivation stays one when its variables get other names, if the declarations are closed. `Tidy.add` checks that for each
declaration. If one weren't closed, the checker would work as before, with long contexts.

**Known numbers** (`Count.lean`). By the rules, `1000 * 2345` takes 1000 steps, each with an addition. The checker does it in one, where the
definition has the right equations. For multiplication they are `f 0 y = 0` and `f (x+1) y = y + f x y`. It checks them once in each declaration that needs
them, on unknown `x` and `y`. `Conv.put` proves that they then hold for all numbers, and `Count.mul` concludes `f 1000 2345 = 2345000` by induction.
There are theorems for `+`, `*`, `-`, powers, `≤`, `=`, division with remainder, and halving. The fast Rust kernel uses equations of this
kind too, but there the last conclusion is an argument on paper. Here it is a proof, so it adds nothing to trust.

**Known machine words** (`Word.lean`). Adding two words of 64 bits goes through the bits one by one. The checker does this in one step, too, for
any data type that is built like `BitVec`. A few equations on unknown words are enough. For the bitwise "and" one of them is
`and (cons 1 x) (cons 0 y) = cons 0 (and x y)`. The checker finds such a small table for the first bit and what is carried over, and the theorems
conclude what the function gives for all known words. They cover functions of each bit (`not`), of two words bit by bit (`and`, `xor`), with a carry
(`+`, `-`), shifts, reading a bit, and the way from a word to a number and back. Inside the checker a known word is written `ofNat n a`,
which is short. The fast Rust kernel does the same with an argument on paper.

**Compared with the small Rust kernel.** On 19,000 damaged declarations of `std/core` the two gave the same answer, except for 17 where the
Rust kernel ran out of steps and this one refused. On 18,000 damaged declarations of `std/number/words` and its imports, five are accepted here
where the Rust kernel reached its limit of nested calls, and 34 are refused or not finished here where it ran out of steps. The rest is the same.

**On the library** (2026-12-24). `std/core` with its imports (2,003 declarations) is accepted in 3 seconds. The full test suite does that where Lean
is installed (`crates/k1-cli/tests/lean_checker.rs`), and says so where it isn't. All of `std` had 20,498 declarations at `622ac901a`:

| Steps for each | Accepted | Not finished | Refused | Rest only on accepted ones |
| ---: | ---: | ---: | ---: | ---: |
| 100,000 | 20,404 | 94 | 0 | 20,207 |
| 1,000,000 for those 94 | 20,444 | 54 | 0 | 20,388 |

The first row takes 14 minutes of computing time, or 5 minutes with 3 processes of up to 4.5 GB each. With long contexts 920 didn't finish, 214 before
the theorems about numbers, and 126 before those about words. The 54 are examples that compute a lot, most of them ciphers and graphs. Of `x86` it accepts 14,424 of 15,903, and of `native` 11,058 of 11,575, and refuses none: [the list by cause](../../issues/k1-lean-checker-too-slow.md).

The `#guard` examples at the end of these files run during the build. They include declarations that it has to refuse.

## Scope

`Canonical` requires strictly increasing keys and offsets bounded by the floor.
Order completeness assumes a canonical right side. Equality assumes both
sides canonical. Level substitution takes a total parameter assignment.
`looseBvars_sound` characterizes scoping in both directions. Expression
substitution takes outermost-first arguments and lifts them under binders.

The original judgments are unbounded. Global lookup supplies instantiated
types and transparent bodies at checked arity. Executable signature validation, sharing,
Rust's sorted scan, radix table, machine bounds and fuel remain open.
See the [K1 proof plan](../../docs/kernel/k1-metatheory.md).

## Unbounded raw interpretation

`K1.RawConv` proves `Raw.fundamental` for the original mutually inductive
`HasType`, `Direct`, `Conv` and `Edge` rules at the bare signature.
`Raw.pathCoherence` proves the original `Raw.PathCoherence` statement.
`Raw.consistent_no_globals` excludes every closed term of `Empty u` in
any signature without globals. It specializes universe parameters to
zero and needs no validity premise on u. Neither result assumes coherence.

* `Raw` interprets a type by a tree of partial equivalence relations
  on raw expressions. The root compares inhabitants. A domain edge or
  a realized argument selects a subtree for a dependent elimination.
  `universeRel n` compares types by equality of their trees. Only Sort
  refers to a smaller universe. `liftCode`, `unique` and `stable` prove
  cumulativity of the interpretation, independence of the decoding
  level and closure under head computation.
* `RawSubst` proves that instantiating an environment commutes with
  substitution and preserves head steps without globals. `RawSound`
  interprets open terms in related environments. The bound on stored
  types is universally quantified. Lambda uses a uniform bound for
  the body, and `readTree` obtains the family without choice.
* `RawElim` checks J, squash and natural number elimination.
  `natComparison` recovers compatibility of the motive from the step
  type alone, including comparisons between literals and constructors.
* `RawObserve` tests a tree with the raw expression `Refl Nat a` on
  trails ending in a domain edge. At an inhabited identity leaf the
  test succeeds exactly when a belongs to the base point’s class.
  `Based` ignores the annotation, so Nat works for every domain. At a
  universe leaf the test always fails because Refl has no decoding.
  This makes the answer independent of the universe rank.
* `RawConv` proves soundness and `Observed` together. The latter says
  the test agrees with a function of the term, context and realizing
  environment. Application and projections extend the trail. Lambda
  consumes an edge, and weakening gives the same answer for `freshApp`
  as for ordinary application. For a typed J, `motiveJ` identifies the
  result tree with the tree at the reflexivity branch.

In `Link.j`, the edge compares p and q at `Id A x y`, while the original
J uses p at `Id C z w`. The conversion induction supplies the observation
for the first typing of p. `Origin` retains the second observation and the
original motive telescope across changes of type. Both observations agree
because they inspect the same p. In the first tree, the probes for x and
y succeed by soundness. In the second, inversion of the same reflexivity
witnesses gives precisely the relations from z to x and z to y.
`Observed.coherent` thus suffices without proving the stronger inclusion
`PathDomains`.

The interpretation validates proof irrelevance for realized paths and
does not separate the groupoid loop from reflexivity. In fact,
`Raw.Sound.pathIrrel` realizes equality between arbitrary realizers of
the same identity type. Abstracting over the binders gives

```lean
theorem schemas_realized : (∃ f, Sound [] f kSchema) ∧ (∃ f, Sound [] f uipSchema)
```

These are witnesses for the conclusion of `Raw.fundamental`. Obtaining
a syntax derivation would require a converse to soundness. To derive
`¬ NatEntry bare` from consistency, a sufficient converse to
`entry_of_empty` would be

```lean
NatEntry bare → ∃ u t, HasType bare [] t (.Empty u)
```

This bridge remains open. With it, `Raw.consistent` would rule out the
witness and `exclude_both_of_no_nat_entry` would give ¬K and ¬UIP for
every signature without globals.

## Bounded consistency

`K1.Model.consistent ok l e` proves `¬ K1.Model.HasType v d [] e (.Empty l)`
given `ok : SigValid v n d γ`. Here `v : Nat → Nat` interprets level parameters
and `γ : Nat → List Level → ZFSet.{4}` interprets global instances. Both
typing and conversion use the same tables throughout a derivation.
The sort rule requires `u.eval v ≤ 2` so its successor fits in U₃.
Universe lookups use `min (u.eval v) 3`, which preserves max.
The bound applies throughout, including conversion and declaration premises.

### Global declarations

`SigValid` starts with an empty table and a fixed number of ambient level
parameters. The `SigValid.add` rule checks slot `n` against the
first `n` slots. For **every** list of valid levels of the declared arity that is in use,
the instantiated type must be closed, refer only to older slots
(`Nominal.Raw`) and have a sort in the bounded judgment. Only instances in the
signature's set `usable` need this, and terms can only use those: `Sort 3` has no type here, so
a declaration with `Sort u` can't pass at `u = 3`. The `Entry`
evidence for that instance determines the interpretation.

* An axiom requires a semantic inhabitant of the interpreted type. An
  axiom of Empty cannot pass this check.
* A transparent definition requires a closed term of the declared type
  in the old prefix. Its denotation supplies the value and δ exposes the term.
* An opaque theorem has the same typing and scope requirements. Its proof
  supplies the value and lookup exposes no body.

`SigValid.env` proves membership and agreement with any exposed body in
every local environment. The induction allows arbitrary future globals
that agree on the prefix. Closedness makes the choice of local environment
irrelevant. `Direct.const` and `Step.delta` use the original `InstanceOf`
check. The examples in `Signatures.lean` install all three kinds at arity one
and derive a typed δ path after a further extension.

### Schematic transparent definitions

`eval_substLevel` holds for every expression, environment and total level
substitution σ. Evaluating the substituted syntax amounts to interpreting
parameter i by `(σ i).eval v` and looking up each global at
`ls.map (·.subst σ)`. Keeping the same global table on unmodified argument
lists would fail for arbitrary syntax-indexed values.

`SigValid.of_schematic` installs a transparent definition after any valid
prefix. One `Scheme k ty e` proves that both expressions are closed with
k level parameters and no globals, and gives formation and typing proofs
for all numeric valuations with a property `P`, in the empty global signature. `P` must
hold for the instances in use. No typing
proof over lists of actual level expressions is required. `instantiate`
uses zero-based arguments with zero for missing slots. `poly_def_valid`
proves semantic formation at a rank ≤ 3, membership and δ agreement for
every list, even across different environments. Lookup still checks arity
and validity. The example installs the polymorphic identity at all levels up to 2 with one proof.

A definition that mentions earlier globals, an opaque proof and a data type go through
[`Once`](#one-check-for-all-levels). Schematic axioms and validation of Rust tables remain open.

### One check for all levels

`Checked n D` (`Finite.lean`) says what the kernel accepts, in the kernel's own rules (`K1.HasType`): `n`
globals, each checked once with its level parameters `0 … k-1` after the earlier ones. `Checked.empty_needs`
is the theorem about it. If a closed `e : Empty` exists in `D`, then

* for every bound `top` that is large enough, `e` is a proof in the bounded rules, and
* no such bound is 2 or less.

So a proof of false needs `Sort u` with `u ≥ 3` as a term, in its own typing, in that of a declaration, or
at an instance of one that it uses. Three steps lead there.

* `Natural`: the types and reductions that a data type adds commute with putting in levels
  (`Signature.Natural`). That gives `LevelSubst` for all signatures that a development builds.
* `Once`: a bounded check with level parameters, read at the values of the levels `ls`, gives the check at the
  instance `ls` (`IndOnce.checked`, `CoIndOnce.checked`, `Once.valid`). So `SigValid` follows from one check of
  each declaration.
* `Finite`: a derivation is finite, so it has a highest `Sort` and uses finitely many instances (`Ev`,
  `ev_typed`). Going from the last declaration to the first collects the instances of the whole development
  (`Checked.bounded`).

An example has the polymorphic identity, `List.{u}`, the natural numbers, a structure and a record, with one check for
each.

### Syntactic level substitution

In `Model.lean`, `K1.LevelSubst D E σ` requires every value of the total
assignment σ to be valid in E. For each legal instance in D, the mapped
level list must give a legal instance in E at the same index. Type lookup
must commute with substitution and any transparent body must map to the
substituted body. When D has no arities these lookup premises are vacuous.
`Level.subst_bound` bounds parameter indices in substituted levels.

Under these hypotheses `Step.substLevel`, `Conv.substLevel` and
`HasType.substLevel` transport the unrestricted K1 judgments from D to E,
mapping every context entry, term and type by `Expr.substLevel σ`.
This covers β and δ, the J telescope and all conversion edges. `K1.Model.HasType.substLevel`
in `Once.lean` does the same for the bounded judgments, and `lift` has the lookup laws for the signature
of any development.

### Local rules and interpretation

The rules are those of `K1.Typing` with one more premise, the bound on `Sort`.
Reductions are K1's own `Step`, which asks for no types. The erasure theorems
embed both judgments into `K1.Typing`.

A reduction of a typed term is sound although nothing gives types to the
parts of its redex. In `(λ x: A. b) a` the whole has a type, so the λ has some
type `Π A' B` with `a : A'`. In sets Π isn't injective, but a function determines its
domain (`piSet_domain`), so the values of A and A' agree. The induction therefore carries
`Fits` next to membership: every part that a reduction can reach has a value of the
right shape. `step_sound` needs that of the terms before and after the step.

`Raw.consistent_no_globals` covers unrestricted `K1.HasType` for
signatures without globals.

`K1.Sets` adapts the pure set library in sections 1–2 of
[K0 consistency](../../crates/core-kernel/lean/CoreKernel/Spec/Consistency.lean)
to Nat ranks and Lean 4.19.0. U₀ through U₃ live in `ZFSet.{4}`.
In every satisfying environment, typing gives set membership and conversion
gives equality of denotations. Functions are graphs, pairs are ordered
pairs and Nat uses an injective encoding of Lean naturals. Both empties
denote the empty set. Id and SEq denote a singleton exactly on equality,
and Squash denotes a singleton exactly on nonemptiness. This model
validates UIP and does not establish independence or head injectivity.

### Data types

`SigValid.ind`, `struct` and `coind` add a mutual indexed block, a structure with η and a coinductive
record. `IndChecked` and `CoIndChecked` are the kernel's checks: `Positive` or `CoPositive`, and the
typing of parameters, indices and fields, at each instance in use. `Declare.lean` has the types and
reductions that this adds.

* `Telescope`, `Family`, `Block` and `Values` give telescopes, fields and blocks their sets.
* `low_valid` in `Admit` is a first model, where each family is a universe. It shows that the fields
  are small.
* `Recursor` and `Admit` prove that a block's constants are in their types and that ι holds
  (`ind_valid`). `Structures` does it for η (`struct_valid`), `Records` and `Corec` for
  records (`co_valid`).
* `Signatures` has `consistent`. The last example puts the polymorphic identity, `List.{u}`,
  the natural numbers, a structure and a record in one signature.

The [plan](../../docs/kernel/k1-metatheory.md#plan-data-types-keep-the-logic-consistent) explains the ideas
and says what the theorem leaves out.

### Finite lists

`listSet A` collects finite lists of representatives of elements of A.
`list_nil` and `list_cons` type the empty set and ordered pair constructors.
`listSet_mem_ULevel` preserves each supported rank, including rank zero.
For any set family B, base z in B(nil) and step s taking a head, tail and
recursive result to the corresponding cons fiber, `list_initial` gives a
unique graph f in `piSet (listSet A) B`. Its `IsListRec` equations are

* `appSet f emptySet = z`
* `appSet f (pairSet a t) = s a t (appSet f t)` for a in A and t in `listSet A`.

Constant B and a step ignoring t give initiality for 1 + A × X. The step
and family are Lean functions on sets. The result does not interpret
general inductive blocks or connect `Nominal.list_positive` to a generated
recursor, typing rule or syntactic ι step.

### Well-founded trees

`wSet A B` collects encodings of well-founded trees for Σ a : A, (B a → X).
Each node is `pairSet a f` with f a graph from B(a) to trees (`w_sup`).
Small representatives allow empty and infinitely branching arities.
`wSet_mem_ULevel` proves closure when A and each B(a) for a in A belong
to the same supported universe, including level zero.

In `ZFSet.{4}`, `w_initial` gives a unique graph r in `piSet (wSet A B) C`
for any family C and step s taking a, f and a graph of results in
C(f(b)) to an element of C(pairSet a f). For each typed node, `IsWRec`
requires the equation

```lean
appSet r (pairSet a f) = s a f (lamSet (B a) fun b => appSet r (appSet f b))
```

Constant C and a step ignoring f give ordinary initiality. B, C and s
are Lean functions on sets. Translation from nominal declarations and
syntactic W rules remain open.

### Streams

The separate stream section of `K1.Sets` models streams over A as graphs
from the natural numbers to A. It proves closure at each supported rank,
typed head and tail, and a unique unfold satisfying both observation
equations for any Lean state type and transition with outputs in A.
Connecting this finality result to nominal checking, syntax and projection
reduction remains open.

### Mutual indexed families and records

These are the sets that `IndBlock` and `CoIndDecl` need. [Data types](#data-types) connects them to
the syntax.

`treeSet A B o t z` is a whole mutual block at once. A label in A is a constructor with
its plain fields, B(a) are its recursive positions, `o a` is the member and the indices
that it builds, and `t a b` those of the child at b. So z is a member with its indices.

* `tree_sup` is the constructor. `tree_rec` is the recursor with its ι equation, for a
  motive in any universe.
* `tree_inv` and `tree_index_unique` say that a tree determines its label, its children
  and its index.
* `tree_restrict` drops the labels that no tree at z can reach. With it
  `treeSet_mem_ULevel` puts each member in its own universe, also when another
  member of the block is larger. It asks nothing of the size of the indices.
* `piSet_domain` and `lamSet_domain` say that a function determines its domain.

`recordSet O B t z` is a coinductive record at index z, with its plain observations in
O(z) and a child at index `t z b` for each b in B(z). An element gives an answer at every
finite depth. `record_observe` types the projections, and `record_corec` gives `Corec` with
its computation rules, for states in any universe. K1 has no rule that makes two
producers equal, so nothing here says that the producer is unique.

## Nominal declarations

`K1.Nominal.Positive` and `CoPositive` check declaration structure with
the old prefix size and universe arity supplied by `Prefix`. Domain and
field annotations supply the inferred sorts. Checking those annotations,
typing indices and validating the generated signatures remain separate.
Parameters have no smallness bound. Index domains and fields do.
Only `Rec` supplies a recursive codomain. `fieldTy` inserts the parameters
in order. Recursive children stay forbidden in later domains and indices.
Coinductive observations share only parameters and indices.

`observe` models one projection on a decoded producer. `only_proj` requires
an in-range field and step for every successful observation. Decoding,
ID checks and the link to Rust reduction remain open.


### Checked η structures

`Checked p b eta` keeps the flag separate from the existing `IndBlock`
literals. The true branch requires positivity and a successful
`etaShape` check. It accepts one member, one constructor, no indices
and only plain fields, with the Rust width limits on the field count
and the parameters plus two declarations. `StructDesc.emit` produces
a primitive projection for each field. The constructor is at base + 1
and the projections start at base + 2. No recursor is emitted by this
branch. `dependent_projection` checks the simultaneous replacement of
previous fields under the target binder.

`only_struct_proj` characterizes successful reduction on a decoded
constructor spine. `EqualAt` requires the saturated structure type and
instantiates field types at the supplied levels, parameters and earlier
left projections. The recursive field comparison is a parameter.
`struct_eta` uses right projection contraction, and `eta_rebuild` proves
reconstruction for the comparison extended by that rule. These are
local nominal rules. Integration with the core `Edge` judgment and a
proof that the Rust checker implements them remain open.
