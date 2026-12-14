import CoreKernel.Check
import CoreKernel.FastArena
import CoreKernel.FastSubst
import CoreKernel.FastReduce

/-!
Arena-backed, DAG-memoized, total type checker (`FastCheck`) for `K0`.

Mirrors `CoreKernel/Check.lean` and Rust `crates/core-kernel/src/{check,conv}.rs` over flat
`NodeId` (`UInt32`) arenas with:
- Zero-copy read-only `BaseArena` + per-declaration `Arena` overlay (zero MT RC contention).
- DAG-memoized `sameNode` (O(1) ID hit, O(1) hash reject, unbounded exact DAG walk).
- `WhnfMemo`, `closedInferMemo` (shared across all binder scopes via empty-ctx weakening),
  `openInferMemo` (keyed by `(ctx.id, nodeId)`), `convTyMemo` (keyed by `(ctx.id, a, b)`),
  and `lookupMemo` (keyed by `(ctx.id, varIdx)`).
- O(m) batched application-spine type synthesis (`inferAppSpineFast`) and lockstep neutral
  application-spine comparison (`eqNeutralAppSpineFast`) via `substManyFast`.

Every function is 100% total (`termination_by fuel`, zero `partial`, zero `unsafe`, zero `sorry`).
-/

namespace CoreKernel

open Arena

/-- Typing context of `NodeId` types with a unique scope identifier for memo keying. -/
structure FastCtx where
  entries : Array NodeId := #[]
  id : Nat := 0
  deriving Inhabited

namespace FastCtx

@[inline] def empty : FastCtx := { entries := #[], id := 0 }

@[inline] def size (ctx : FastCtx) : Nat := ctx.entries.size

end FastCtx

/-- Mutable-by-threading checker state for one declaration check. -/
structure FastState where
  arena : Arena
  whnfMemo : WhnfMemo := {}
  closedInferMemo : Std.HashMap UInt64 (UInt32 × UInt32) := {}
  openInferMemo : Std.HashMap (Nat × UInt64) (UInt32 × UInt32) := {}
  convTyMemo : Std.HashMap (Nat × UInt64 × UInt64) (UInt32 × UInt32) := {}
  lookupMemo : Std.HashMap (Nat × Nat) UInt32 := {}
  nextCtxId : Nat := 1

namespace FastState

@[inline] def ofBase (base : BaseArena) : FastState :=
  { arena := Arena.ofBase base }

@[inline] def pushCtx (ctx : FastCtx) (st : FastState) (ty : NodeId) : FastCtx × FastState :=
  ({ entries := ctx.entries.push ty, id := st.nextCtxId },
   { st with nextCtxId := st.nextCtxId + 1 })

@[inline] def withArena (st : FastState) (a : Arena) : FastState :=
  { st with arena := a }

@[inline] def withWhnf (st : FastState) (a : Arena) (wm : WhnfMemo) : FastState :=
  { st with arena := a, whnfMemo := wm }

@[inline] def maybeClearOpen (st : FastState) : FastState :=
  if st.openInferMemo.size ≥ 8192 then
    let ⟨ar, wm, cim, _oim, _ctm, _lm, cid⟩ := st
    ⟨ar, wm, cim, {}, {}, {}, cid⟩
  else st

@[inline] def maybeClearClosed (st : FastState) : FastState :=
  if st.closedInferMemo.size ≥ 65536 then
    let ⟨ar, wm, _cim, oim, ctm, lm, cid⟩ := st
    ⟨ar, wm, {}, oim, ctm, lm, cid⟩
  else st

@[inline] def convTyHit (st : FastState) (scope : Nat) (a b : NodeId) : Bool :=
  let ha := st.arena.hashAt a.toNat
  let hb := st.arena.hashAt b.toNat
  let (k1, k2, p1, p2) := if ha ≤ hb then (ha, hb, a, b) else (hb, ha, b, a)
  match st.convTyMemo[(scope, k1, k2)]? with
  | some (oa, ob) => sameNode st.arena oa p1 && sameNode st.arena ob p2
  | none => false

@[inline] def recordConvTy (st : FastState) (scope : Nat) (a b : NodeId) : FastState :=
  if st.convTyMemo.size ≥ 16384 then st
  else
    let ha := st.arena.hashAt a.toNat
    let hb := st.arena.hashAt b.toNat
    let (k1, k2, p1, p2) := if ha ≤ hb then (ha, hb, a, b) else (hb, ha, b, a)
    let ⟨ar, wm, cim, oim, ctm, lm, cid⟩ := st
    ⟨ar, wm, cim, oim, ctm.insert (scope, k1, k2) (p1, p2), lm, cid⟩

end FastState

/-- Context variable lookup with per-scope memoization (`lookupMemo`). -/
def lookupFast (ctx : FastCtx) (st : FastState) (i : Nat) :
    Except Error (Option NodeId × FastState) :=
  match st.lookupMemo[(ctx.id, i)]? with
  | some ty => .ok (some ty, st)
  | none =>
    if h : i < ctx.entries.size then
      let raw := ctx.entries[ctx.entries.size - 1 - i]'(by omega)
      let ⟨ar, wm, cim, oim, ctm, lm, cid⟩ := st
      match liftFast ar raw (i + 1) 0 with
      | .error err => .error err
      | .ok (a', ty) =>
        .ok (some ty, ⟨a', wm, cim, oim, ctm, lm.insert (ctx.id, i) ty, cid⟩)
    else
      .ok (none, st)

/-- True when any `IsType` / `SemIsType` judgment for `e` guarantees a small `Sort l`
    (i.e. `e` is neither a top `Sort` nor a top-level `Pi`). -/
@[inline] def isSmallTypeHeadFast (a : Arena) (e : NodeId) : Bool :=
  let t := (a.nodeAt e.toNat).tag
  t != tagSort && t != tagPi

/-- True when `e` is an intro form for an η-expanded type (`Lam` or `Pair`). -/
@[inline] def isEtaIntroFast (a : Arena) (e : NodeId) : Bool :=
  let t := (a.nodeAt e.toNat).tag
  t == tagLam || t == tagPair

/-- True for canonical type formers and value constructors. -/
@[inline] def isCanonicalHeadFast (a : Arena) (e : NodeId) : Bool :=
  let t := (a.nodeAt e.toNat).tag
  t == tagSort || t == tagPi || t == tagLam || t == tagSigma || t == tagPair ||
  t == tagUnit || t == tagTriv || t == tagEmpty || t == tagSum || t == tagInl || t == tagInr ||
  t == tagNat || t == tagZero || t == tagNatLit || t == tagSucc ||
  t == tagId || t == tagRefl || t == tagSEq || t == tagSRefl || t == tagSEmpty ||
  t == tagSquash || t == tagMkSquash ||
  t == tagW || t == tagSup || t == tagWf || t == tagSupf

/-- True for O(1)-inferrable atomic leaf nodes (not worth inserting into `inferMemo`). -/
@[inline] def isAtomicLeafFast (a : Arena) (e : NodeId) : Bool :=
  let t := (a.nodeAt e.toNat).tag
  t == tagVar || t == tagConst || t == tagSort || t == tagNat || t == tagZero ||
  t == tagNatLit || t == tagUnit || t == tagTriv || t == tagEmpty || t == tagSEmpty

/-- Given a defined δ-head, look through applications for a projection or recursor. -/
def underEliminatorFast (a : Arena) (e : NodeId) : Bool :=
  let n := a.nodeAt e.toNat
  if n.tag == tagApp then
    if _h : n.c0.toNat < e.toNat then underEliminatorFast a n.c0 else true
  else if n.tag == tagConst then
    false
  else
    true
termination_by e.toNat

/-- Choose which side takes one δ-step. -/
@[inline] def unfoldLeftFast (a : Arena) (e1 e2 : NodeId) (ca cb : UInt32) : Bool :=
  let left := underEliminatorFast a e1
  if left == underEliminatorFast a e2 then decide (ca > cb) else left

/-- Unroll two matching `app` spines in lockstep into `(h1, h2, argPairs)` outermost-first. -/
def unrollAppPairSpine (a : Arena) (e1 e2 : NodeId) (acc : List (NodeId × NodeId)) :
    NodeId × NodeId × List (NodeId × NodeId) :=
  let n1 := a.nodeAt e1.toNat
  let n2 := a.nodeAt e2.toNat
  if n1.tag == tagApp && n2.tag == tagApp then
    if _h : n1.c0.toNat < e1.toNat then
      unrollAppPairSpine a n1.c0 n2.c0 ((n1.c1, n2.c1) :: acc)
    else
      (e1, e2, acc)
  else
    (e1, e2, acc)
termination_by e1.toNat

/-- Unroll a `snd` projection spine `Snd^k(base)` into `(base, [base, Snd(base), ..., Snd^(k-1)(base)])`. -/
def unrollSndSpine (a : Arena) (e : NodeId) (acc : List NodeId) : NodeId × List NodeId :=
  let n := a.nodeAt e.toNat
  if n.tag == tagSnd then
    if _h : n.c0.toNat < e.toNat then
      unrollSndSpine a n.c0 (n.c0 :: acc)
    else
      (e, acc)
  else
    (e, acc)
termination_by e.toNat

/-- Unroll two matching `snd` spines in lockstep into `(b1, b2, leftProjBases)`. -/
def unrollSndPairSpine (a : Arena) (e1 e2 : NodeId) (acc : List NodeId) :
    NodeId × NodeId × List NodeId :=
  let n1 := a.nodeAt e1.toNat
  let n2 := a.nodeAt e2.toNat
  if n1.tag == tagSnd && n2.tag == tagSnd then
    if _h : n1.c0.toNat < e1.toNat then
      unrollSndPairSpine a n1.c0 n2.c0 (n1.c0 :: acc)
    else
      (e1, e2, acc)
  else
    (e1, e2, acc)
termination_by e1.toNat

/-- Helper macro: run an `Except Error` arena builder inside a `FuelRes` function. -/
macro "bindE " pat:term " ← " e:term "; " rest:term : term =>
  `(match ($e) with
    | .error err => .error err
    | .ok $pat => $rest)

/-- Helper macro: run `whnfFast` threading `st.arena` and `st.whnfMemo`. -/
macro "bindW " w:ident ", " st':ident ", " r:ident " ← " env:term ", " st:term ", " e:term ", " ud:term ", " f:term "; " rest:term : term =>
  `(match whnfFast $env ($st).arena ($st).whnfMemo $e $ud $f with
    | .error err => .error err
    | .ok ((aW, $w, wmW), ⟨$r, _⟩) =>
      let $st' := ($st).withWhnf aW wmW
      liftRes ($rest) (by omega))

/-- Batched Sigma-spine peeling for `Snd^k(base)` / `Fst(Snd^k(base))` (O(k) instead of O(k²)). -/
def peelSndSpineFast (env : FastEnv) (st : FastState)
    (curTy : NodeId) (pending : Array NodeId) (bases : List NodeId)
    (fuel : Nat) : FuelRes (Option (NodeId × Array NodeId) × FastState) fuel :=
  match bases with
  | [] => okFuel (some (curTy, pending), st) fuel
  | projBase :: rest =>
    match fuel with
    | 0 => .error .outOfFuel
    | fuel' + 1 =>
      let flushAndWhnf : FuelRes (NodeId × Array NodeId × FastState) fuel' :=
        if (st.arena.nodeAt curTy.toNat).tag == tagSigma then
          okFuel (curTy, pending, st) fuel'
        else
          bindE (a0, cur0) ← (if pending.isEmpty then .ok (st.arena, curTy) else substManyFast st.arena curTy pending);
          bindW curW, stW, rW ← env, st.withArena a0, cur0, true, fuel';
          okFuel (curW, #[], stW) rW
      bindF (curTy1, pend1, st1), r1 ← flushAndWhnf;
      let cn := st1.arena.nodeAt curTy1.toNat
      if cn.tag != tagSigma then okFuel (none, st1) r1
      else
        bindE (aF, fstProj) ← st1.arena.mkFst projBase;
        peelSndSpineFast env (st1.withArena aF) cn.c1 (pend1.push fstProj) rest r1
termination_by fuel

/-- Linear (RC=1, closure-free) η-expansion builder for `Pi` in `isDefEqFast`. -/
def buildPiEta (ar : Arena) (a0 b0 : NodeId) : Except Error (Arena × NodeId × NodeId) :=
  let na0 := ar.nodeAt a0.toNat
  let nb0 := ar.nodeAt b0.toNat
  let step1 : Except Error (Arena × NodeId) :=
    if na0.tag == tagLam then .ok (ar, na0.c1)
    else
      match liftFast ar a0 1 0 with
      | .error err => .error err
      | .ok (aL, al) =>
        match aL.mkVar 0 with
        | .error err => .error err
        | .ok (aV, v0) => aV.mkApp al v0
  match step1 with
  | .error err => .error err
  | .ok (a1, lhs) =>
    let step2 : Except Error (Arena × NodeId) :=
      if nb0.tag == tagLam then .ok (a1, nb0.c1)
      else
        match liftFast a1 b0 1 0 with
        | .error err => .error err
        | .ok (aL, bl) =>
          match aL.mkVar 0 with
          | .error err => .error err
          | .ok (aV, v0) => aV.mkApp bl v0
    match step2 with
    | .error err => .error err
    | .ok (a2, rhs) => .ok (a2, lhs, rhs)

/-- Linear (RC=1, closure-free) first-projection η builder for `Sigma` in `isDefEqFast`. -/
def buildSigmaFst (ar : Arena) (a0 b0 : NodeId) : Except Error (Arena × NodeId × NodeId) :=
  let na0 := ar.nodeAt a0.toNat
  let nb0 := ar.nodeAt b0.toNat
  match (if na0.tag == tagPair then .ok (ar, na0.c2) else ar.mkFst a0) with
  | .error err => .error err
  | .ok (a1, fa) =>
    match (if nb0.tag == tagPair then .ok (a1, nb0.c2) else a1.mkFst b0) with
    | .error err => .error err
    | .ok (a2, fb) => .ok (a2, fa, fb)

/-- Linear (RC=1, closure-free) second-projection η builder for `Sigma` in `isDefEqFast`. -/
def buildSigmaSnd (ar : Arena) (a0 b0 sndTy fa : NodeId) : Except Error (Arena × NodeId × NodeId × NodeId) :=
  let na0 := ar.nodeAt a0.toNat
  let nb0 := ar.nodeAt b0.toNat
  match (if na0.tag == tagPair then .ok (ar, na0.c3) else ar.mkSnd a0) with
  | .error err => .error err
  | .ok (a1, sa) =>
    match (if nb0.tag == tagPair then .ok (a1, nb0.c3) else a1.mkSnd b0) with
    | .error err => .error err
    | .ok (a2, sb) =>
      match substFast a2 sndTy fa with
      | .error err => .error err
      | .ok (a3, sTy) => .ok (a3, sa, sb, sTy)

set_option maxHeartbeats 1600000 in
mutual

/-- O(1) read-only check that closed node `e` is already known to have a `Sort l` type
    in the empty context (either a `Const` whose declared type is `Sort l`, or cached in
    `closedInferMemo` with a `Sort l` type). Guarantees `IsType #[] e` without spending fuel
    or cloning `st`. -/
@[inline] def isClosedSortTypeFast (env : FastEnv) (st : FastState) (e : NodeId) : Bool :=
  let n := st.arena.nodeAt e.toNat
  if n.tag == tagConst then
    match env.get n.aux.toUInt32 with
    | some d => (st.arena.nodeAt d.ty.toNat).tag == tagSort
    | none => false
  else
    let h := st.arena.hashAt e.toNat
    match st.closedInferMemo[h]? with
    | some (orig, ty) => sameNode st.arena orig e && (st.arena.nodeAt ty.toNat).tag == tagSort
    | none => false

/-- Compare two well-typed types `a` and `b` for definitional equality, with `convTyMemo`. -/
def isDefEqTyFast (env : FastEnv) (ctx : FastCtx) (st : FastState) (a b : NodeId)
    (fuel : Nat) : FuelRes (Bool × FastState) fuel :=
  if sameNode st.arena a b then okFuel (true, st) fuel
  else
    let bothClosed := st.arena.isClosed a && st.arena.isClosed b
    if (bothClosed && st.convTyHit 0 a b) || st.convTyHit ctx.id a b then okFuel (true, st) fuel
    else
      match fuel with
      | 0 => .error .outOfFuel
      | fuel' + 1 =>
        if bothClosed && ctx.id != 0 && isClosedSortTypeFast env st a && isClosedSortTypeFast env st b then
          bindF (eq, st1), r1 ← isDefEqTyInnerFast env FastCtx.empty st a b fuel';
          if eq then okFuel (true, st1.recordConvTy 0 a b) r1
          else okFuel (false, st1) r1
        else
          bindF (eq, st1), r1 ← isDefEqTyInnerFast env ctx st a b fuel';
          if eq then okFuel (true, st1.recordConvTy ctx.id a b) r1
          else okFuel (false, st1) r1
termination_by fuel

def isDefEqTyInnerFast (env : FastEnv) (ctx : FastCtx) (st : FastState) (a b : NodeId)
    (fuel : Nat) : FuelRes (Bool × FastState) fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    if sameNode st.arena a b then okFuel (true, st) fuel' else
    bindF (red, st1), r1 ← reduceForEqFast env ctx st a b fuel';
    match red with
    | none => okFuel (true, st1) r1
    | some (a, b) =>
      let na := st1.arena.nodeAt a.toNat
      let nb := st1.arena.nodeAt b.toNat
      let ta := na.tag
      let tb := nb.tag
      if ta != tb then
        bindF (ne, st2), r2 ← eqNeutralFast env ctx st1 a b r1;
        okFuel (ne.isSome, st2) r2
      else if ta == tagSort || ta == tagUnit || ta == tagEmpty || ta == tagSEmpty then
        okFuel (na.aux == nb.aux, st1) r1
      else if ta == tagNat then
        okFuel (true, st1) r1
      else if ta == tagPi || ta == tagSigma || ta == tagW then
        bindF (eqD, st2), r2 ← isDefEqTyFast env ctx st1 na.c0 nb.c0 r1;
        if !eqD then okFuel (false, st2) r2
        else
          let (ctx1, st2') := st2.pushCtx ctx na.c0
          isDefEqTyFast env ctx1 st2' na.c1 nb.c1 r2
      else if ta == tagSum then
        bindF (eqA, st2), r2 ← isDefEqTyFast env ctx st1 na.c0 nb.c0 r1;
        if !eqA then okFuel (false, st2) r2
        else isDefEqTyFast env ctx st2 na.c1 nb.c1 r2
      else if ta == tagId || ta == tagSEq then
        bindF (eqT, st2), r2 ← isDefEqTyFast env ctx st1 na.c0 nb.c0 r1;
        if !eqT then okFuel (false, st2) r2 else
        bindF (eqL, st3), r3 ← isDefEqFast env ctx st2 na.c1 nb.c1 na.c0 r2;
        if !eqL then okFuel (false, st3) r3 else
        isDefEqFast env ctx st3 na.c2 nb.c2 na.c0 r3
      else if ta == tagSquash then
        isDefEqTyFast env ctx st1 na.c0 nb.c0 r1
      else if ta == tagWf then
        if na.aux != nb.aux then okFuel (false, st1) r1 else
        bindF (eqS, st2), r2 ← isDefEqTyFast env ctx st1 na.c0 nb.c0 r1;
        if !eqS then okFuel (false, st2) r2 else
        bindE (a3, natN) ← st2.arena.mkNat;
        let (ctx1, st3) := (st2.withArena a3).pushCtx ctx na.c0
        isDefEqFast env ctx1 st3 na.c1 nb.c1 natN r2
      else
        bindF (ne, st2), r2 ← eqNeutralFast env ctx st1 a b r1;
        okFuel (ne.isSome, st2) r2
termination_by fuel

/-- Compare two well-typed terms `a` and `b` at their common type `ty`. -/
def isDefEqFast (env : FastEnv) (ctx : FastCtx) (st : FastState) (a b ty : NodeId)
    (fuel : Nat) : FuelRes (Bool × FastState) fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    if sameNode st.arena a b then okFuel (true, st) fuel' else
    bindW tyW, st1, r1 ← env, st, ty, true, fuel';
    let tyn := st1.arena.nodeAt tyW.toNat
    let tyt := tyn.tag
    if tyt == tagUnit || tyt == tagSEq || tyt == tagSEmpty || tyt == tagSquash then
      okFuel (true, st1) r1
    else if tyt == tagSort then
      isDefEqTyFast env ctx st1 a b r1
    else if tyt == tagPi then
      let dom := tyn.c0
      let cod := tyn.c1
      bindF (m, st2), r2 ← tryMeetBeforeEtaFast env ctx st1 a b r1;
      match m with
      | none => okFuel (true, st2) r2
      | some (a0, b0) =>
        bindE (a3, lhs, rhs) ← buildPiEta st2.arena a0 b0;
        let (ctx1, st3) := (st2.withArena a3).pushCtx ctx dom
        isDefEqFast env ctx1 st3 lhs rhs cod r2
    else if tyt == tagSigma then
      let fstTy := tyn.c0
      let sndTy := tyn.c1
      bindF (m, st2), r2 ← tryMeetBeforeEtaFast env ctx st1 a b r1;
      match m with
      | none => okFuel (true, st2) r2
      | some (a0, b0) =>
        bindE (a3, fa, fb) ← buildSigmaFst st2.arena a0 b0;
        bindF (eqF, st3), r3 ← isDefEqFast env ctx (st2.withArena a3) fa fb fstTy r2;
        if !eqF then okFuel (false, st3) r3 else
        bindE (a4, sa, sb, sTy) ← buildSigmaSnd st3.arena a0 b0 sndTy fa;
        isDefEqFast env ctx (st3.withArena a4) sa sb sTy r3
    else
      bindF (red, st2), r2 ← reduceForEqFast env ctx st1 a b r1;
      match red with
      | none => okFuel (true, st2) r2
      | some (a, b) =>
        let na := st2.arena.nodeAt a.toNat
        let nb := st2.arena.nodeAt b.toNat
        if tyt == tagNat then
          if na.tag == tagZero && nb.tag == tagZero then okFuel (true, st2) r2
          else if (na.tag == tagZero && nb.tag == tagNatLit && nb.aux == 0) ||
                  (na.tag == tagNatLit && na.aux == 0 && nb.tag == tagZero) then
            okFuel (true, st2) r2
          else if na.tag == tagNatLit && nb.tag == tagNatLit then
            okFuel (na.aux == nb.aux, st2) r2
          else if na.tag == tagSucc && nb.tag == tagSucc then
            isDefEqFast env ctx st2 na.c0 nb.c0 tyW r2
          else if na.tag == tagNatLit && nb.tag == tagSucc then
            if na.aux > 0 then
              bindE (a3, pred) ← (if na.aux == 1 then st2.arena.mkZero else st2.arena.mkNatLit (na.aux - 1));
              isDefEqFast env ctx (st2.withArena a3) pred nb.c0 tyW r2
            else okFuel (false, st2) r2
          else if na.tag == tagSucc && nb.tag == tagNatLit then
            if nb.aux > 0 then
              bindE (a3, pred) ← (if nb.aux == 1 then st2.arena.mkZero else st2.arena.mkNatLit (nb.aux - 1));
              isDefEqFast env ctx (st2.withArena a3) pred na.c0 tyW r2
            else okFuel (false, st2) r2
          else
            bindF (ne, st3), r3 ← eqNeutralFast env ctx st2 a b r2;
            okFuel (ne.isSome, st3) r3
        else if tyt == tagSum then
          if na.tag == tagInl && nb.tag == tagInl then
            isDefEqFast env ctx st2 na.c2 nb.c2 tyn.c0 r2
          else if na.tag == tagInr && nb.tag == tagInr then
            isDefEqFast env ctx st2 na.c2 nb.c2 tyn.c1 r2
          else
            bindF (ne, st3), r3 ← eqNeutralFast env ctx st2 a b r2;
            okFuel (ne.isSome, st3) r3
        else if tyt == tagId then
          if na.tag == tagRefl && nb.tag == tagRefl then
            isDefEqFast env ctx st2 na.c1 nb.c1 tyn.c0 r2
          else
            bindF (ne, st3), r3 ← eqNeutralFast env ctx st2 a b r2;
            okFuel (ne.isSome, st3) r3
        else if tyt == tagW then
          if na.tag == tagSup && nb.tag == tagSup then
            bindF (eqA, st3), r3 ← isDefEqFast env ctx st2 na.c2 nb.c2 tyn.c0 r2;
            if !eqA then okFuel (false, st3) r3 else
            let build : Except Error (Arena × NodeId) := do
              let (a1, pA) ← substFast st3.arena tyn.c1 na.c2
              let (a2, tyL) ← liftFast a1 tyW 1 0
              a2.mkPi pA tyL
            bindE (a4, fTy) ← build;
            isDefEqFast env ctx (st3.withArena a4) na.c3 nb.c3 fTy r3
          else
            bindF (ne, st3), r3 ← eqNeutralFast env ctx st2 a b r2;
            okFuel (ne.isSome, st3) r3
        else if tyt == tagWf then
          if na.tag == tagSupf && nb.tag == tagSupf then
            bindF (eqA, st3), r3 ← isDefEqFast env ctx st2 na.c2 nb.c2 tyn.c0 r2;
            if !eqA then okFuel (false, st3) r3 else
            let build : Except Error (Arena × NodeId) := do
              let (a1, nA) ← substFast st3.arena tyn.c1 na.c2
              mkVecFast a1 tyn.aux tyW nA
            bindE (a4, csTy) ← build;
            isDefEqFast env ctx (st3.withArena a4) na.c3 nb.c3 csTy r3
          else
            bindF (ne, st3), r3 ← eqNeutralFast env ctx st2 a b r2;
            okFuel (ne.isSome, st3) r3
        else
          bindF (ne, st3), r3 ← eqNeutralFast env ctx st2 a b r2;
          okFuel (ne.isSome, st3) r3
termination_by fuel

/-- Chase defined heads before η-expanding `Pi` or `Sigma`. -/
def tryMeetBeforeEtaFast (env : FastEnv) (ctx : FastCtx) (st : FastState) (a b : NodeId)
    (fuel : Nat) : FuelRes (Option (NodeId × NodeId) × FastState) fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    bindW a0, st1, r1 ← env, st, a, false, fuel';
    bindW b0, st2, r2 ← env, st1, b, false, r1;
    tryMeetLoopFast env ctx st2 a0 b0 r2
termination_by fuel

def tryMeetLoopFast (env : FastEnv) (ctx : FastCtx) (st : FastState) (a b : NodeId)
    (fuel : Nat) : FuelRes (Option (NodeId × NodeId) × FastState) fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    if sameNode st.arena a b then okFuel (none, st) fuel' else
    match deltaHeadFast env st.arena a, deltaHeadFast env st.arena b with
    | some ca, some cb =>
      if ca == cb then
        bindF (ne, st1), r1 ← eqNeutralFast env ctx st a b fuel';
        if ne.isSome then okFuel (none, st1) r1 else
        bindE (a1, aOpt) ← unfoldHeadOnceFast env st1.arena a;
        bindE (a2, bOpt) ← unfoldHeadOnceFast env a1 b;
        let st2 := st1.withArena a2
        match aOpt, bOpt with
        | some aNext, some bNext =>
          bindW aW, st3, r2 ← env, st2, aNext, false, r1;
          bindW bW, st4, r3 ← env, st3, bNext, false, r2;
          tryMeetLoopFast env ctx st4 aW bW r3
        | _, _ => okFuel (some (a, b), st2) r1
      else if unfoldLeftFast st.arena a b ca cb then
        bindE (a1, aOpt) ← unfoldHeadOnceFast env st.arena a;
        let st1 := st.withArena a1
        match aOpt with
        | some aNext =>
          bindW aW, st2, r1 ← env, st1, aNext, false, fuel';
          tryMeetLoopFast env ctx st2 aW b r1
        | none => okFuel (some (a, b), st1) fuel'
      else
        bindE (a1, bOpt) ← unfoldHeadOnceFast env st.arena b;
        let st1 := st.withArena a1
        match bOpt with
        | some bNext =>
          bindW bW, st2, r1 ← env, st1, bNext, false, fuel';
          tryMeetLoopFast env ctx st2 a bW r1
        | none => okFuel (some (a, b), st1) fuel'
    | some _, none =>
      if !isEtaIntroFast st.arena b then
        bindE (a1, aOpt) ← unfoldHeadOnceFast env st.arena a;
        let st1 := st.withArena a1
        match aOpt with
        | some aNext =>
          bindW aW, st2, r1 ← env, st1, aNext, false, fuel';
          tryMeetLoopFast env ctx st2 aW b r1
        | none => okFuel (some (a, b), st1) fuel'
      else okFuel (some (a, b), st) fuel'
    | none, some _ =>
      if !isEtaIntroFast st.arena a then
        bindE (a1, bOpt) ← unfoldHeadOnceFast env st.arena b;
        let st1 := st.withArena a1
        match bOpt with
        | some bNext =>
          bindW bW, st2, r1 ← env, st1, bNext, false, fuel';
          tryMeetLoopFast env ctx st2 a bW r1
        | none => okFuel (some (a, b), st1) fuel'
      else okFuel (some (a, b), st) fuel'
    | none, none =>
      if !isEtaIntroFast st.arena a && !isEtaIntroFast st.arena b then
        bindF (ne, st1), r1 ← eqNeutralFast env ctx st a b fuel';
        if ne.isSome then okFuel (none, st1) r1 else okFuel (some (a, b), st1) r1
      else okFuel (some (a, b), st) fuel'
termination_by fuel

/-- δ-lazy reduction loop: attempts same-head structural meets before unfolding. -/
def reduceForEqFast (env : FastEnv) (ctx : FastCtx) (st : FastState) (a b : NodeId)
    (fuel : Nat) : FuelRes (Option (NodeId × NodeId) × FastState) fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    bindW a0, st1, r1 ← env, st, a, false, fuel';
    bindW b0, st2, r2 ← env, st1, b, false, r1;
    reduceLoopFast env ctx st2 a0 b0 r2
termination_by fuel

def reduceLoopFast (env : FastEnv) (ctx : FastCtx) (st : FastState) (a b : NodeId)
    (fuel : Nat) : FuelRes (Option (NodeId × NodeId) × FastState) fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    if sameNode st.arena a b then okFuel (none, st) fuel' else
    match deltaHeadFast env st.arena a, deltaHeadFast env st.arena b with
    | some ca, some cb =>
      if ca == cb then
        bindF (ne, st1), r1 ← eqNeutralFast env ctx st a b fuel';
        if ne.isSome then okFuel (none, st1) r1 else
        bindE (a1, aOpt) ← unfoldHeadOnceFast env st1.arena a;
        bindE (a2, bOpt) ← unfoldHeadOnceFast env a1 b;
        let st2 := st1.withArena a2
        match aOpt, bOpt with
        | some aNext, some bNext =>
          bindW aW, st3, r2 ← env, st2, aNext, false, r1;
          bindW bW, st4, r3 ← env, st3, bNext, false, r2;
          reduceLoopFast env ctx st4 aW bW r3
        | _, _ => okFuel (some (a, b), st2) r1
      else if ca > cb then
        bindE (a1, aOpt) ← unfoldHeadOnceFast env st.arena a;
        let st1 := st.withArena a1
        match aOpt with
        | some aNext =>
          bindW aW, st2, r1 ← env, st1, aNext, false, fuel';
          reduceLoopFast env ctx st2 aW b r1
        | none => okFuel (some (a, b), st1) fuel'
      else
        bindE (a1, bOpt) ← unfoldHeadOnceFast env st.arena b;
        let st1 := st.withArena a1
        match bOpt with
        | some bNext =>
          bindW bW, st2, r1 ← env, st1, bNext, false, fuel';
          reduceLoopFast env ctx st2 a bW r1
        | none => okFuel (some (a, b), st1) fuel'
    | some _, none =>
      if isCanonicalHeadFast st.arena b then
        bindW a1, st1, r1 ← env, st, a, true, fuel';
        if sameNode st1.arena a1 b then okFuel (none, st1) r1 else okFuel (some (a1, b), st1) r1
      else
        bindE (a1, aOpt) ← unfoldHeadOnceFast env st.arena a;
        let st1 := st.withArena a1
        match aOpt with
        | some aNext =>
          bindW aW, st2, r1 ← env, st1, aNext, false, fuel';
          reduceLoopFast env ctx st2 aW b r1
        | none => okFuel (some (a, b), st1) fuel'
    | none, some _ =>
      if isCanonicalHeadFast st.arena a then
        bindW b1, st1, r1 ← env, st, b, true, fuel';
        if sameNode st1.arena a b1 then okFuel (none, st1) r1 else okFuel (some (a, b1), st1) r1
      else
        bindE (a1, bOpt) ← unfoldHeadOnceFast env st.arena b;
        let st1 := st.withArena a1
        match bOpt with
        | some bNext =>
          bindW bW, st2, r1 ← env, st1, bNext, false, fuel';
          reduceLoopFast env ctx st2 a bW r1
        | none => okFuel (some (a, b), st1) fuel'
    | none, none => okFuel (some (a, b), st) fuel'
termination_by fuel

/-- Lockstep comparison of neutral application-spine argument pairs with batched
    `substManyFast` on Pi codomains (skipping `dom` substitution on identical args). -/
def eqNeutralAppSpineFast (env : FastEnv) (ctx : FastCtx) (st : FastState)
    (curTy : NodeId) (pending : Array NodeId) (pairs : List (NodeId × NodeId))
    (fuel : Nat) : FuelRes (Option NodeId × FastState) fuel :=
  match pairs with
  | [] =>
    if pending.isEmpty then okFuel (some curTy, st) fuel
    else
      bindE (a1, ty') ← substManyFast st.arena curTy pending;
      okFuel (some ty', st.withArena a1) fuel
  | (a1, a2) :: rest =>
    match fuel with
    | 0 => .error .outOfFuel
    | fuel' + 1 =>
      let flushAndWhnf : FuelRes (NodeId × Array NodeId × FastState) fuel' :=
        if (st.arena.nodeAt curTy.toNat).tag == tagPi then
          okFuel (curTy, pending, st) fuel'
        else
          bindE (a0, cur0) ← (if pending.isEmpty then .ok (st.arena, curTy) else substManyFast st.arena curTy pending);
          bindW curW, stW, rW ← env, st.withArena a0, cur0, true, fuel';
          okFuel (curW, #[], stW) rW
      bindF (curTy1, pend1, st1), r1 ← flushAndWhnf;
      let cn := st1.arena.nodeAt curTy1.toNat
      if cn.tag != tagPi then okFuel (none, st1) r1
      else
        let dom := cn.c0
        let cod := cn.c1
        if sameNode st1.arena a1 a2 then
          eqNeutralAppSpineFast env ctx st1 cod (pend1.push a1) rest r1
        else
          bindE (aD, domInst) ← (if pend1.isEmpty then .ok (st1.arena, dom) else substManyFast st1.arena dom pend1);
          bindF (eqA, st2), r2 ← isDefEqFast env ctx (st1.withArena aD) a1 a2 domInst r1;
          if !eqA then okFuel (none, st2) r2
          else eqNeutralAppSpineFast env ctx st2 cod (pend1.push a1) rest r2
termination_by fuel

/-- Structural comparison of two neutral terms, returning their inferred type on success. -/
def eqNeutralFast (env : FastEnv) (ctx : FastCtx) (st : FastState) (a b : NodeId)
    (fuel : Nat) : FuelRes (Option NodeId × FastState) fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    let na := st.arena.nodeAt a.toNat
    let nb := st.arena.nodeAt b.toNat
    let ta := na.tag
    if ta != nb.tag then okFuel (none, st) fuel'
    else if ta == tagVar then
      if na.aux == nb.aux then
        bindE (tyOpt, st1) ← lookupFast ctx st na.aux.toNat;
        okFuel (tyOpt, st1) fuel'
      else okFuel (none, st) fuel'
    else if ta == tagConst then
      let c1 := na.aux.toUInt32
      let c2 := nb.aux.toUInt32
      if c1 == c2 then okFuel ((env.get c1).map (·.ty), st) fuel' else okFuel (none, st) fuel'
    else if ta == tagApp then
      let (h1, h2, pairs) := unrollAppPairSpine st.arena a b []
      bindF (hTyOpt, st1), r1 ← eqNeutralFast env ctx st h1 h2 fuel';
      match hTyOpt with
      | none => okFuel (none, st1) r1
      | some hTy => eqNeutralAppSpineFast env ctx st1 hTy #[] pairs r1
    else if ta == tagFst then
      let (b1, b2, bases) := unrollSndPairSpine st.arena na.c0 nb.c0 []
      bindF (bTyOpt, st1), r1 ← eqNeutralFast env ctx st b1 b2 fuel';
      match bTyOpt with
      | none => okFuel (none, st1) r1
      | some bTy =>
        bindF (peelOpt, st2), r2 ← peelSndSpineFast env st1 bTy #[] bases r1;
        match peelOpt with
        | none => okFuel (none, st2) r2
        | some (curTy, pend) =>
          let flushAndWhnf : FuelRes (NodeId × Array NodeId × FastState) r2 :=
            if (st2.arena.nodeAt curTy.toNat).tag == tagSigma then
              okFuel (curTy, pend, st2) r2
            else
              bindE (a0, cur0) ← (if pend.isEmpty then .ok (st2.arena, curTy) else substManyFast st2.arena curTy pend);
              bindW curW, stW, rW ← env, st2.withArena a0, cur0, true, r2;
              okFuel (curW, #[], stW) rW
          bindF (curTy1, pend1, st3), r3 ← flushAndWhnf;
          let pn := st3.arena.nodeAt curTy1.toNat
          if pn.tag == tagSigma then
            if pend1.isEmpty then okFuel (some pn.c0, st3) r3
            else
              bindE (aF, res) ← substManyFast st3.arena pn.c0 pend1;
              okFuel (some res, st3.withArena aF) r3
          else okFuel (none, st3) r3
    else if ta == tagSnd then
      let (b1, b2, bases) := unrollSndPairSpine st.arena a b []
      bindF (bTyOpt, st1), r1 ← eqNeutralFast env ctx st b1 b2 fuel';
      match bTyOpt with
      | none => okFuel (none, st1) r1
      | some bTy =>
        bindF (peelOpt, st2), r2 ← peelSndSpineFast env st1 bTy #[] bases r1;
        match peelOpt with
        | none => okFuel (none, st2) r2
        | some (curTy, pend) =>
          if pend.isEmpty then okFuel (some curTy, st2) r2
          else
            bindE (aF, res) ← substManyFast st2.arena curTy pend;
            okFuel (some res, st2.withArena aF) r2
    else if ta == tagElimEmpty then
      bindF (sTyOpt, st1), r1 ← eqNeutralFast env ctx st na.c1 nb.c1 fuel';
      match sTyOpt with
      | none => okFuel (none, st1) r1
      | some sTy =>
        bindW sTyW, st2, r2 ← env, st1, sTy, true, r1;
        if (st2.arena.nodeAt sTyW.toNat).tag == tagEmpty then
          let (ctx1, st2') := st2.pushCtx ctx sTyW
          bindF (eqM, st3), r3 ← isDefEqTyFast env ctx1 st2' na.c0 nb.c0 r2;
          if eqM then
            bindE (a4, res) ← substFast st3.arena na.c0 na.c1;
            okFuel (some res, st3.withArena a4) r3
          else okFuel (none, st3) r3
        else okFuel (none, st2) r2
    else if ta == tagElimSEmpty then
      bindF (t1, st1), r1 ← inferFast env ctx st na.c1 fuel';
      bindW t1W, st2, r2 ← env, st1, t1, true, r1;
      bindF (t2, st3), r3 ← inferFast env ctx st2 nb.c1 r2;
      bindW t2W, st4, r4 ← env, st3, t2, true, r3;
      let n1 := st4.arena.nodeAt t1W.toNat
      let n2 := st4.arena.nodeAt t2W.toNat
      if n1.tag == tagSEmpty && n2.tag == tagSEmpty && n1.aux == n2.aux then
        let (ctx1, st4') := st4.pushCtx ctx t1W
        bindF (eqM, st5), r5 ← isDefEqTyFast env ctx1 st4' na.c0 nb.c0 r4;
        if eqM then
          bindE (a6, res) ← substFast st5.arena na.c0 na.c1;
          okFuel (some res, st5.withArena a6) r5
        else okFuel (none, st5) r5
      else okFuel (none, st4) r4
    else if ta == tagElimSquash then
      bindF (t1, st1), r1 ← inferFast env ctx st na.c2 fuel';
      bindW t1W, st2, r2 ← env, st1, t1, true, r1;
      bindF (t2, st3), r3 ← inferFast env ctx st2 nb.c2 r2;
      bindW t2W, st4, r4 ← env, st3, t2, true, r3;
      let n1 := st4.arena.nodeAt t1W.toNat
      let n2 := st4.arena.nodeAt t2W.toNat
      if n1.tag == tagSquash && n2.tag == tagSquash then
        bindF (eqA, st5), r5 ← isDefEqTyFast env ctx st4 n1.c0 n2.c0 r4;
        if !eqA then okFuel (none, st5) r5 else
        let (ctx1, st5') := st5.pushCtx ctx t1W
        bindF (eqM, st6), r6 ← isDefEqTyFast env ctx1 st5' na.c0 nb.c0 r5;
        if eqM then
          let build : Except Error (Arena × NodeId) := do
            let (a1, ms) ← substFast st6.arena na.c0 na.c2
            a1.mkSquash ms
          bindE (a7, res) ← build;
          okFuel (some res, st6.withArena a7) r6
        else okFuel (none, st6) r6
      else okFuel (none, st4) r4
    else if ta == tagUnsquashEmpty then
      bindF (t1, st1), r1 ← inferFast env ctx st na.c0 fuel';
      bindW t1W, st2, r2 ← env, st1, t1, true, r1;
      bindF (t2, st3), r3 ← inferFast env ctx st2 nb.c0 r2;
      bindW t2W, st4, r4 ← env, st3, t2, true, r3;
      let n1 := st4.arena.nodeAt t1W.toNat
      let n2 := st4.arena.nodeAt t2W.toNat
      if n1.tag == tagSquash && n2.tag == tagSquash then
        bindW e1W, st5, r5 ← env, st4, n1.c0, true, r4;
        bindW e2W, st6, r6 ← env, st5, n2.c0, true, r5;
        let en1 := st6.arena.nodeAt e1W.toNat
        let en2 := st6.arena.nodeAt e2W.toNat
        if en1.tag == tagEmpty && en2.tag == tagEmpty && en1.aux == en2.aux then
          okFuel (some e1W, st6) r6
        else okFuel (none, st6) r6
      else okFuel (none, st4) r4
    else if ta == tagCase then
      bindF (sTyOpt, st1), r1 ← eqNeutralFast env ctx st na.c3 nb.c3 fuel';
      match sTyOpt with
      | none => okFuel (none, st1) r1
      | some sTy =>
        bindW sTyW, st2, r2 ← env, st1, sTy, true, r1;
        let sn := st2.arena.nodeAt sTyW.toNat
        if sn.tag == tagSum then
          let lTy := sn.c0
          let rTy := sn.c1
          let (ctxM, st2') := st2.pushCtx ctx sTyW
          bindF (eqM, st3), r3 ← isDefEqTyFast env ctxM st2' na.c0 nb.c0 r2;
          if !eqM then okFuel (none, st3) r3 else
          let buildL : Except Error (Arena × NodeId) := do
            let (a1, lL) ← liftFast st3.arena lTy 1 0
            let (a2, rL) ← liftFast a1 rTy 1 0
            let (a3, v0) ← a2.mkVar 0
            let (a4, inlX) ← a3.mkInl lL rL v0
            let (a5, mL) ← liftFast a4 na.c0 1 1
            substFast a5 mL inlX
          bindE (aL, ml) ← buildL;
          let (ctxL, st3') := (st3.withArena aL).pushCtx ctx lTy
          bindF (eqL, st4), r4 ← isDefEqFast env ctxL st3' na.c1 nb.c1 ml r3;
          if !eqL then okFuel (none, st4) r4 else
          let buildR : Except Error (Arena × NodeId) := do
            let (a1, lL) ← liftFast st4.arena lTy 1 0
            let (a2, rL) ← liftFast a1 rTy 1 0
            let (a3, v0) ← a2.mkVar 0
            let (a4, inrY) ← a3.mkInr lL rL v0
            let (a5, mL) ← liftFast a4 na.c0 1 1
            substFast a5 mL inrY
          bindE (aR, mr) ← buildR;
          let (ctxR, st4') := (st4.withArena aR).pushCtx ctx rTy
          bindF (eqR, st5), r5 ← isDefEqFast env ctxR st4' na.c2 nb.c2 mr r4;
          if eqR then
            bindE (aF, res) ← substFast st5.arena na.c0 na.c3;
            okFuel (some res, st5.withArena aF) r5
          else okFuel (none, st5) r5
        else okFuel (none, st2) r2
    else if ta == tagElimNat then
      bindF (sTyOpt, st1), r1 ← eqNeutralFast env ctx st na.c3 nb.c3 fuel';
      match sTyOpt with
      | none => okFuel (none, st1) r1
      | some sTy =>
        bindW sTyW, st2, r2 ← env, st1, sTy, true, r1;
        if (st2.arena.nodeAt sTyW.toNat).tag == tagNat then
          bindE (aN, natN) ← st2.arena.mkNat;
          let (ctxN, st2') := (st2.withArena aN).pushCtx ctx natN
          bindF (eqM, st3), r3 ← isDefEqTyFast env ctxN st2' na.c0 nb.c0 r2;
          if !eqM then okFuel (none, st3) r3 else
          let buildB : Except Error (Arena × NodeId) := do
            let (a1, z) ← st3.arena.mkZero
            substFast a1 na.c0 z
          bindE (aB, bTy) ← buildB;
          bindF (eqB, st4), r4 ← isDefEqFast env ctx (st3.withArena aB) na.c1 nb.c1 bTy r3;
          if !eqB then okFuel (none, st4) r4 else
          let buildSt : Except Error (Arena × NodeId) := do
            let (a1, mL) ← liftFast st4.arena na.c0 2 1
            let (a2, v1) ← a1.mkVar 1
            let (a3, sv1) ← a2.mkSucc v1
            substFast a3 mL sv1
          bindE (aSt, stepTy) ← buildSt;
          let (ctx1, st4a) := (st4.withArena aSt).pushCtx ctx natN
          let (ctx2, st4b) := st4a.pushCtx ctx1 na.c0
          bindF (eqSt, st5), r5 ← isDefEqFast env ctx2 st4b na.c2 nb.c2 stepTy r4;
          if eqSt then
            bindE (aF, res) ← substFast st5.arena na.c0 na.c3;
            okFuel (some res, st5.withArena aF) r5
          else okFuel (none, st5) r5
        else okFuel (none, st2) r2
    else if ta == tagJ then
      bindF (eqTyOpt, st1), r1 ← eqNeutralFast env ctx st na.c2 nb.c2 fuel';
      match eqTyOpt with
      | none => okFuel (none, st1) r1
      | some eqTy =>
        bindW eqTyW, st2, r2 ← env, st1, eqTy, true, r1;
        let en := st2.arena.nodeAt eqTyW.toNat
        if en.tag == tagId then
          let aTy := en.c0; let lhs := en.c1; let rhs := en.c2
          let buildId : Except Error (Arena × NodeId) := do
            let (a1, aL) ← liftFast st2.arena aTy 1 0
            let (a2, lL) ← liftFast a1 lhs 1 0
            let (a3, v0) ← a2.mkVar 0
            a3.mkId aL lL v0
          bindE (aI, idAY) ← buildId;
          let (ctx1, st2a) := (st2.withArena aI).pushCtx ctx aTy
          let (ctx2, st2b) := st2a.pushCtx ctx1 idAY
          bindF (eqM, st3), r3 ← isDefEqTyFast env ctx2 st2b na.c0 nb.c0 r2;
          if !eqM then okFuel (none, st3) r3 else
          let buildB : Except Error (Arena × NodeId) := do
            let (a1, rf) ← st3.arena.mkRefl aTy lhs
            subst2Fast a1 na.c0 lhs rf
          bindE (aB, baseTy) ← buildB;
          bindF (eqC, st4), r4 ← isDefEqFast env ctx (st3.withArena aB) na.c1 nb.c1 baseTy r3;
          if eqC then
            bindE (aF, res) ← subst2Fast st4.arena na.c0 rhs na.c2;
            okFuel (some res, st4.withArena aF) r4
          else okFuel (none, st4) r4
        else okFuel (none, st2) r2
    else if ta == tagElimW then
      bindF (sTyOpt, st1), r1 ← eqNeutralFast env ctx st na.c2 nb.c2 fuel';
      match sTyOpt with
      | none => okFuel (none, st1) r1
      | some sTy =>
        bindW sTyW, st2, r2 ← env, st1, sTy, true, r1;
        let sn := st2.arena.nodeAt sTyW.toNat
        if sn.tag == tagW then
          let shape := sn.c0; let pos := sn.c1
          let (ctxM, st2') := st2.pushCtx ctx sTyW
          bindF (eqM, st3), r3 ← isDefEqTyFast env ctxM st2' na.c0 nb.c0 r2;
          if !eqM then okFuel (none, st3) r3 else
          let build : Except Error (Arena × NodeId × NodeId × NodeId) := do
            let (a1, sL2) ← liftFast st3.arena sTyW 2 0
            let (a2, fTy) ← a1.mkPi pos sL2
            let (a3, mL3) ← liftFast a2 na.c0 3 1
            let (a4, v1) ← a3.mkVar 1
            let (a5, v0) ← a4.mkVar 0
            let (a6, app10) ← a5.mkApp v1 v0
            let (a7, ihCod) ← substFast a6 mL3 app10
            let (a8, posL1) ← liftFast a7 pos 1 0
            let (a9, ihTy) ← a8.mkPi posL1 ihCod
            let (a10, shL3) ← liftFast a9 shape 3 0
            let (a11, posL3) ← liftFast a10 pos 3 1
            let (a12, v2) ← a11.mkVar 2
            let (a13, supAf) ← a12.mkSup shL3 posL3 v2 v1
            let (a14, stTy) ← substFast a13 mL3 supAf
            .ok (a14, fTy, ihTy, stTy)
          bindE (aB, fTy, ihTy, stTy) ← build;
          let (ctx1, st3a) := (st3.withArena aB).pushCtx ctx shape
          let (ctx2, st3b) := st3a.pushCtx ctx1 fTy
          let (ctx3, st3c) := st3b.pushCtx ctx2 ihTy
          bindF (eqSt, st4), r4 ← isDefEqFast env ctx3 st3c na.c1 nb.c1 stTy r3;
          if eqSt then
            bindE (aF, res) ← substFast st4.arena na.c0 na.c2;
            okFuel (some res, st4.withArena aF) r4
          else okFuel (none, st4) r4
        else okFuel (none, st2) r2
    else if ta == tagElimWf then
      bindF (sTyOpt, st1), r1 ← eqNeutralFast env ctx st na.c2 nb.c2 fuel';
      match sTyOpt with
      | none => okFuel (none, st1) r1
      | some sTy =>
        bindW sTyW, st2, r2 ← env, st1, sTy, true, r1;
        let sn := st2.arena.nodeAt sTyW.toNat
        if sn.tag == tagWf then
          let l := sn.aux; let shape := sn.c0; let arity := sn.c1
          let (ctxM, st2') := st2.pushCtx ctx sTyW
          bindF (eqM, st3), r3 ← isDefEqTyFast env ctxM st2' na.c0 nb.c0 r2;
          if !eqM then okFuel (none, st3) r3 else
          let build : Except Error (Arena × NodeId × NodeId × NodeId) := do
            let (a1, sL1) ← liftFast st3.arena sTyW 1 0
            let (a2, csTy) ← mkVecFast a1 l sL1 arity
            let (a3, sL3) ← liftFast a2 sTyW 3 0
            let (a4, arL2) ← liftFast a3 arity 2 0
            let (a5, v1) ← a4.mkVar 1
            let (a6, v0) ← a5.mkVar 0
            let (a7, nthCall) ← mkNthFast a6 l sL3 arL2 v1 v0
            let (a8, mL3) ← liftFast a7 na.c0 3 1
            let (a9, ihCod) ← substFast a8 mL3 nthCall
            let (a10, arL1) ← liftFast a9 arity 1 0
            let (a11, finAr) ← mkFinFast a10 arL1
            let (a12, ihTy) ← a11.mkPi finAr ihCod
            let (a13, shL3) ← liftFast a12 shape 3 0
            let (a14, arL3) ← liftFast a13 arity 3 1
            let (a15, v2) ← a14.mkVar 2
            let (a16, supfAcs) ← a15.mkSupf l shL3 arL3 v2 v1
            let (a17, stTy) ← substFast a16 mL3 supfAcs
            .ok (a17, csTy, ihTy, stTy)
          bindE (aB, csTy, ihTy, stTy) ← build;
          let (ctx1, st3a) := (st3.withArena aB).pushCtx ctx shape
          let (ctx2, st3b) := st3a.pushCtx ctx1 csTy
          let (ctx3, st3c) := st3b.pushCtx ctx2 ihTy
          bindF (eqSt, st4), r4 ← isDefEqFast env ctx3 st3c na.c1 nb.c1 stTy r3;
          if eqSt then
            bindE (aF, res) ← substFast st4.arena na.c0 na.c2;
            okFuel (some res, st4.withArena aF) r4
          else okFuel (none, st4) r4
        else okFuel (none, st2) r2
    else
      okFuel (none, st) fuel'
termination_by fuel

/-- Infer the universe level of a type expression (`e : sort l`). -/
def inferSortFast (env : FastEnv) (ctx : FastCtx) (st : FastState) (e : NodeId)
    (fuel : Nat) : FuelRes (Level × FastState) fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    bindF (ty, st1), r1 ← inferFast env ctx st e fuel';
    bindW tyW, st2, r2 ← env, st1, ty, true, r1;
    let tyn := st2.arena.nodeAt tyW.toNat
    if tyn.tag == tagSort then okFuel (tyn.aux, st2) r2
    else .error .expectedSort
termination_by fuel

/-- Check that `e` has type `expected` (already well-formed). -/
def checkFast (env : FastEnv) (ctx : FastCtx) (st : FastState) (e expected : NodeId)
    (fuel : Nat) : FuelRes (Unit × FastState) fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    bindF (got, st1), r1 ← inferFast env ctx st e fuel';
    bindF (eq, st2), r2 ← isDefEqTyFast env ctx st1 got expected r1;
    if eq then okFuel ((), st2) r2 else .error .typeMismatch
termination_by fuel

/-- Memoized type synthesis with closed-term empty-context sharing (`closedInferMemo`)
    and per-scope open-term caching (`openInferMemo`), keyed by structural hash. -/
def inferFast (env : FastEnv) (ctx : FastCtx) (st : FastState) (e : NodeId)
    (fuel : Nat) : FuelRes (NodeId × FastState) fuel :=
  let h := st.arena.hashAt e.toNat
  if st.arena.isClosed e then
    let hit : Option NodeId :=
      match st.closedInferMemo[h]? with
      | some (orig, ty) => if sameNode st.arena orig e then some ty else none
      | none => none
    match hit with
    | some ty => okFuel (ty, st) fuel
    | none =>
      match fuel with
      | 0 => .error .outOfFuel
      | fuel' + 1 =>
        bindF (ty, st1), r1 ← inferInnerFast env FastCtx.empty st e fuel';
        let st2 :=
          if !isAtomicLeafFast st1.arena e && st1.arena.isClosed ty then
            let ⟨ar, wm, cim, oim, ctm, lm, cid⟩ := st1.maybeClearClosed
            ⟨ar, wm, cim.insert h (e, ty), oim, ctm, lm, cid⟩
          else st1
        okFuel (ty, st2) r1
  else
    let hit : Option NodeId :=
      match st.openInferMemo[(ctx.id, h)]? with
      | some (orig, ty) => if sameNode st.arena orig e then some ty else none
      | none => none
    match hit with
    | some ty => okFuel (ty, st) fuel
    | none =>
      match fuel with
      | 0 => .error .outOfFuel
      | fuel' + 1 =>
        bindF (ty, st1), r1 ← inferInnerFast env ctx st e fuel';
        let st2 :=
          if !isAtomicLeafFast st1.arena e then
            let ⟨ar, wm, cim, oim, ctm, lm, cid⟩ := st1.maybeClearOpen
            ⟨ar, wm, cim, oim.insert (ctx.id, h) (e, ty), ctm, lm, cid⟩
          else st1
        okFuel (ty, st2) r1
termination_by fuel

/-- O(m) batched application-spine type synthesis via `substManyFast`. -/
def inferAppSpineFast (env : FastEnv) (ctx : FastCtx) (st : FastState)
    (curTy : NodeId) (pending : Array NodeId) (args : List NodeId)
    (fuel : Nat) : FuelRes (NodeId × FastState) fuel :=
  match args with
  | [] =>
    if pending.isEmpty then okFuel (curTy, st) fuel
    else
      bindE (a1, res) ← substManyFast st.arena curTy pending;
      okFuel (res, st.withArena a1) fuel
  | arg :: rest =>
    match fuel with
    | 0 => .error .outOfFuel
    | fuel' + 1 =>
      let flushAndWhnf : FuelRes (NodeId × Array NodeId × FastState) fuel' :=
        if (st.arena.nodeAt curTy.toNat).tag == tagPi then
          okFuel (curTy, pending, st) fuel'
        else
          bindE (a0, cur0) ← (if pending.isEmpty then .ok (st.arena, curTy) else substManyFast st.arena curTy pending);
          bindW curW, stW, rW ← env, st.withArena a0, cur0, true, fuel';
          okFuel (curW, #[], stW) rW
      bindF (curTy1, pend1, st1), r1 ← flushAndWhnf;
      let cn := st1.arena.nodeAt curTy1.toNat
      if cn.tag != tagPi then .error (.expectedFormer "Pi")
      else
        let dom := cn.c0
        let cod := cn.c1
        bindE (aD, domInst) ← (if pend1.isEmpty then .ok (st1.arena, dom) else substManyFast st1.arena dom pend1);
        bindF (_, st2), r2 ← checkFast env ctx (st1.withArena aD) arg domInst r1;
        inferAppSpineFast env ctx st2 cod (pend1.push arg) rest r2
termination_by fuel

/-- Core type synthesis rules for `K0`. -/
def inferInnerFast (env : FastEnv) (ctx : FastCtx) (st : FastState) (e : NodeId)
    (fuel : Nat) : FuelRes (NodeId × FastState) fuel :=
  match fuel with
  | 0 => .error .outOfFuel
  | fuel' + 1 =>
    let n := st.arena.nodeAt e.toNat
    let t := n.tag
    if t == tagVar then
      bindE (tyOpt, st1) ← lookupFast ctx st n.aux.toNat;
      match tyOpt with
      | some ty => okFuel (ty, st1) fuel'
      | none => .error (.unboundVar n.aux.toNat)
    else if t == tagConst then
      let id := n.aux.toUInt32
      match env.get id with
      | some d => okFuel (d.ty, st) fuel'
      | none => .error (.unknownConst id)
    else if t == tagSort then
      if n.aux == UInt64.size.toUInt64 - 1 then .error .levelOverflow
      else
        bindE (a1, res) ← st.arena.mkSort (n.aux + 1);
        okFuel (res, st.withArena a1) fuel'
    else if t == tagPi then
      bindF (l1, st1), r1 ← inferSortFast env ctx st n.c0 fuel';
      let (ctx1, st1') := st1.pushCtx ctx n.c0
      bindF (l2, st2), r2 ← inferSortFast env ctx1 st1' n.c1 r1;
      bindE (a3, res) ← st2.arena.mkSort (max l1 l2);
      okFuel (res, st2.withArena a3) r2
    else if t == tagLam then
      bindF (_, st1), r1 ← inferSortFast env ctx st n.c0 fuel';
      let (ctx1, st1') := st1.pushCtx ctx n.c0
      bindF (cod, st2), r2 ← inferFast env ctx1 st1' n.c1 r1;
      bindE (a3, res) ← st2.arena.mkPi n.c0 cod;
      okFuel (res, st2.withArena a3) r2
    else if t == tagApp then
      let (head, args) := unrollAppSpine st.arena e []
      bindF (hTy, st1), r1 ← inferFast env ctx st head fuel';
      inferAppSpineFast env ctx st1 hTy #[] args r1
    else if t == tagSigma then
      bindF (l1, st1), r1 ← inferSortFast env ctx st n.c0 fuel';
      let (ctx1, st1') := st1.pushCtx ctx n.c0
      bindF (l2, st2), r2 ← inferSortFast env ctx1 st1' n.c1 r1;
      bindE (a3, res) ← st2.arena.mkSort (max l1 l2);
      okFuel (res, st2.withArena a3) r2
    else if t == tagPair then
      let fstTy := n.c0; let sndTy := n.c1; let a := n.c2; let b := n.c3
      bindF (gotA, st1), r1 ← inferFast env ctx st a fuel';
      let checkFst : FuelRes (Unit × FastState) r1 :=
        if isSmallTypeHeadFast st1.arena fstTy && sameNode st1.arena gotA fstTy then
          okFuel ((), st1) r1
        else
          bindF (_, st2), r2 ← inferSortFast env ctx st1 fstTy r1;
          bindF (eqA, st3), r3 ← isDefEqTyFast env ctx st2 gotA fstTy r2;
          if !eqA then .error .typeMismatch else okFuel ((), st3) r3
      bindF (_, st2), r2 ← checkFst;
      if st2.arena.isClosed sndTy then
        bindF (gotB, st3), r3 ← inferFast env ctx st2 b r2;
        if isSmallTypeHeadFast st3.arena sndTy && sameNode st3.arena gotB sndTy then
          bindE (a4, res) ← st3.arena.mkSigma fstTy sndTy;
          okFuel (res, st3.withArena a4) r3
        else
          let (ctx1, st3') := st3.pushCtx ctx fstTy
          bindF (_, st4), r4 ← inferSortFast env ctx1 st3' sndTy r3;
          bindF (eqB, st5), r5 ← isDefEqTyFast env ctx st4 gotB sndTy r4;
          if !eqB then .error .typeMismatch else
          bindE (a6, res) ← st5.arena.mkSigma fstTy sndTy;
          okFuel (res, st5.withArena a6) r5
      else
        let (ctx1, st2') := st2.pushCtx ctx fstTy
        bindF (_, st3), r3 ← inferSortFast env ctx1 st2' sndTy r2;
        bindE (a4, bExp) ← substFast st3.arena sndTy a;
        bindF (_, st4), r4 ← checkFast env ctx (st3.withArena a4) b bExp r3;
        bindE (a5, res) ← st4.arena.mkSigma fstTy sndTy;
        okFuel (res, st4.withArena a5) r4
    else if t == tagFst then
      let (base, bases) := unrollSndSpine st.arena n.c0 []
      bindF (bTy, st1), r1 ← inferFast env ctx st base fuel';
      bindF (peelOpt, st2), r2 ← peelSndSpineFast env st1 bTy #[] bases r1;
      match peelOpt with
      | none => .error (.expectedFormer "Sigma")
      | some (curTy, pend) =>
        let flushAndWhnf : FuelRes (NodeId × Array NodeId × FastState) r2 :=
          if (st2.arena.nodeAt curTy.toNat).tag == tagSigma then
            okFuel (curTy, pend, st2) r2
          else
            bindE (a0, cur0) ← (if pend.isEmpty then .ok (st2.arena, curTy) else substManyFast st2.arena curTy pend);
            bindW curW, stW, rW ← env, st2.withArena a0, cur0, true, r2;
            okFuel (curW, #[], stW) rW
        bindF (curTy1, pend1, st3), r3 ← flushAndWhnf;
        let pn := st3.arena.nodeAt curTy1.toNat
        if pn.tag == tagSigma then
          if pend1.isEmpty then okFuel (pn.c0, st3) r3
          else
            bindE (aF, res) ← substManyFast st3.arena pn.c0 pend1;
            okFuel (res, st3.withArena aF) r3
        else .error (.expectedFormer "Sigma")
    else if t == tagSnd then
      let (base, bases) := unrollSndSpine st.arena e []
      bindF (bTy, st1), r1 ← inferFast env ctx st base fuel';
      bindF (peelOpt, st2), r2 ← peelSndSpineFast env st1 bTy #[] bases r1;
      match peelOpt with
      | none => .error (.expectedFormer "Sigma")
      | some (curTy, pend) =>
        if pend.isEmpty then okFuel (curTy, st2) r2
        else
          bindE (aF, res) ← substManyFast st2.arena curTy pend;
          okFuel (res, st2.withArena aF) r2
    else if t == tagUnit then
      bindE (a1, res) ← st.arena.mkSort n.aux;
      okFuel (res, st.withArena a1) fuel'
    else if t == tagTriv then
      bindE (a1, res) ← st.arena.mkUnit n.aux;
      okFuel (res, st.withArena a1) fuel'
    else if t == tagEmpty then
      bindE (a1, res) ← st.arena.mkSort n.aux;
      okFuel (res, st.withArena a1) fuel'
    else if t == tagElimEmpty then
      bindF (sTy, st1), r1 ← inferFast env ctx st n.c1 fuel';
      bindW sTyW, st2, r2 ← env, st1, sTy, true, r1;
      if (st2.arena.nodeAt sTyW.toNat).tag == tagEmpty then
        let (ctx1, st2') := st2.pushCtx ctx sTyW
        bindF (_, st3), r3 ← inferSortFast env ctx1 st2' n.c0 r2;
        bindE (a4, res) ← substFast st3.arena n.c0 n.c1;
        okFuel (res, st3.withArena a4) r3
      else .error (.expectedFormer "Empty")
    else if t == tagSum then
      bindF (l1, st1), r1 ← inferSortFast env ctx st n.c0 fuel';
      bindF (l2, st2), r2 ← inferSortFast env ctx st1 n.c1 r1;
      bindE (a3, res) ← st2.arena.mkSort (max l1 l2);
      okFuel (res, st2.withArena a3) r2
    else if t == tagInl then
      bindF (got, st1), r1 ← inferFast env ctx st n.c2 fuel';
      if isSmallTypeHeadFast st1.arena n.c0 && sameNode st1.arena got n.c0 then
        bindF (_, st2), r2 ← inferSortFast env ctx st1 n.c1 r1;
        bindE (a3, res) ← st2.arena.mkSum n.c0 n.c1;
        okFuel (res, st2.withArena a3) r2
      else
        bindF (_, st2), r2 ← inferSortFast env ctx st1 n.c0 r1;
        bindF (eqA, st3), r3 ← isDefEqTyFast env ctx st2 got n.c0 r2;
        if !eqA then .error .typeMismatch else
        bindF (_, st4), r4 ← inferSortFast env ctx st3 n.c1 r3;
        bindE (a5, res) ← st4.arena.mkSum n.c0 n.c1;
        okFuel (res, st4.withArena a5) r4
    else if t == tagInr then
      bindF (_, st1), r1 ← inferSortFast env ctx st n.c0 fuel';
      bindF (got, st2), r2 ← inferFast env ctx st1 n.c2 r1;
      if isSmallTypeHeadFast st2.arena n.c1 && sameNode st2.arena got n.c1 then
        bindE (a3, res) ← st2.arena.mkSum n.c0 n.c1;
        okFuel (res, st2.withArena a3) r2
      else
        bindF (_, st3), r3 ← inferSortFast env ctx st2 n.c1 r2;
        bindF (eqB, st4), r4 ← isDefEqTyFast env ctx st3 got n.c1 r3;
        if !eqB then .error .typeMismatch else
        bindE (a5, res) ← st4.arena.mkSum n.c0 n.c1;
        okFuel (res, st4.withArena a5) r4
    else if t == tagCase then
      bindF (sTy, st1), r1 ← inferFast env ctx st n.c3 fuel';
      bindW sTyW, st2, r2 ← env, st1, sTy, true, r1;
      let sn := st2.arena.nodeAt sTyW.toNat
      if sn.tag == tagSum then
        let lTy := sn.c0; let rTy := sn.c1
        let (ctxM, st2') := st2.pushCtx ctx sTyW
        bindF (_, st3), r3 ← inferSortFast env ctxM st2' n.c0 r2;
        let buildL : Except Error (Arena × NodeId) := do
          let (a1, lL) ← liftFast st3.arena lTy 1 0
          let (a2, rL) ← liftFast a1 rTy 1 0
          let (a3, v0) ← a2.mkVar 0
          let (a4, inlX) ← a3.mkInl lL rL v0
          let (a5, mL) ← liftFast a4 n.c0 1 1
          substFast a5 mL inlX
        bindE (aL, ml) ← buildL;
        let (ctxL, st3') := (st3.withArena aL).pushCtx ctx lTy
        bindF (_, st4), r4 ← checkFast env ctxL st3' n.c1 ml r3;
        let buildR : Except Error (Arena × NodeId) := do
          let (a1, lL) ← liftFast st4.arena lTy 1 0
          let (a2, rL) ← liftFast a1 rTy 1 0
          let (a3, v0) ← a2.mkVar 0
          let (a4, inrY) ← a3.mkInr lL rL v0
          let (a5, mL) ← liftFast a4 n.c0 1 1
          substFast a5 mL inrY
        bindE (aR, mr) ← buildR;
        let (ctxR, st4') := (st4.withArena aR).pushCtx ctx rTy
        bindF (_, st5), r5 ← checkFast env ctxR st4' n.c2 mr r4;
        bindE (aF, res) ← substFast st5.arena n.c0 n.c3;
        okFuel (res, st5.withArena aF) r5
      else .error (.expectedFormer "Sum")
    else if t == tagNat then
      bindE (a1, res) ← st.arena.mkSort 0;
      okFuel (res, st.withArena a1) fuel'
    else if t == tagZero || t == tagNatLit then
      bindE (a1, res) ← st.arena.mkNat;
      okFuel (res, st.withArena a1) fuel'
    else if t == tagSucc then
      bindE (a1, natN) ← st.arena.mkNat;
      bindF (_, st1), r1 ← checkFast env ctx (st.withArena a1) n.c0 natN fuel';
      okFuel (natN, st1) r1
    else if t == tagElimNat then
      bindE (a0, natN) ← st.arena.mkNat;
      let (ctxN, st0) := (st.withArena a0).pushCtx ctx natN
      bindF (_, st1), r1 ← inferSortFast env ctxN st0 n.c0 fuel';
      let buildB : Except Error (Arena × NodeId) := do
        let (a1, z) ← st1.arena.mkZero
        substFast a1 n.c0 z
      bindE (aB, bTy) ← buildB;
      bindF (_, st2), r2 ← checkFast env ctx (st1.withArena aB) n.c1 bTy r1;
      let buildSt : Except Error (Arena × NodeId) := do
        let (a1, mL) ← liftFast st2.arena n.c0 2 1
        let (a2, v1) ← a1.mkVar 1
        let (a3, sv1) ← a2.mkSucc v1
        substFast a3 mL sv1
      bindE (aSt, stepTy) ← buildSt;
      let (ctx1, st2a) := (st2.withArena aSt).pushCtx ctx natN
      let (ctx2, st2b) := st2a.pushCtx ctx1 n.c0
      bindF (_, st3), r3 ← checkFast env ctx2 st2b n.c2 stepTy r2;
      bindF (_, st4), r4 ← checkFast env ctx st3 n.c3 natN r3;
      bindE (aF, res) ← substFast st4.arena n.c0 n.c3;
      okFuel (res, st4.withArena aF) r4
    else if t == tagId then
      bindF (l, st1), r1 ← inferSortFast env ctx st n.c0 fuel';
      bindF (_, st2), r2 ← checkFast env ctx st1 n.c1 n.c0 r1;
      bindF (_, st3), r3 ← checkFast env ctx st2 n.c2 n.c0 r2;
      bindE (a4, res) ← st3.arena.mkSort l;
      okFuel (res, st3.withArena a4) r3
    else if t == tagRefl then
      bindF (got, st1), r1 ← inferFast env ctx st n.c1 fuel';
      if isSmallTypeHeadFast st1.arena n.c0 && sameNode st1.arena got n.c0 then
        bindE (a2, res) ← st1.arena.mkId n.c0 n.c1 n.c1;
        okFuel (res, st1.withArena a2) r1
      else
        bindF (_, st2), r2 ← inferSortFast env ctx st1 n.c0 r1;
        bindF (eqT, st3), r3 ← isDefEqTyFast env ctx st2 got n.c0 r2;
        if !eqT then .error .typeMismatch else
        bindE (a4, res) ← st3.arena.mkId n.c0 n.c1 n.c1;
        okFuel (res, st3.withArena a4) r3
    else if t == tagJ then
      bindF (eqTy, st1), r1 ← inferFast env ctx st n.c2 fuel';
      bindW eqTyW, st2, r2 ← env, st1, eqTy, true, r1;
      let en := st2.arena.nodeAt eqTyW.toNat
      if en.tag == tagId then
        let aTy := en.c0; let lhs := en.c1; let rhs := en.c2
        let buildId : Except Error (Arena × NodeId) := do
          let (a1, aL) ← liftFast st2.arena aTy 1 0
          let (a2, lL) ← liftFast a1 lhs 1 0
          let (a3, v0) ← a2.mkVar 0
          a3.mkId aL lL v0
        bindE (aI, idAY) ← buildId;
        let (ctx1, st2a) := (st2.withArena aI).pushCtx ctx aTy
        let (ctx2, st2b) := st2a.pushCtx ctx1 idAY
        bindF (_, st3), r3 ← inferSortFast env ctx2 st2b n.c0 r2;
        let buildB : Except Error (Arena × NodeId) := do
          let (a1, rf) ← st3.arena.mkRefl aTy lhs
          subst2Fast a1 n.c0 lhs rf
        bindE (aB, baseTy) ← buildB;
        bindF (_, st4), r4 ← checkFast env ctx (st3.withArena aB) n.c1 baseTy r3;
        bindE (aF, res) ← subst2Fast st4.arena n.c0 rhs n.c2;
        okFuel (res, st4.withArena aF) r4
      else .error (.expectedFormer "Id")
    else if t == tagSEq then
      bindF (l, st1), r1 ← inferSortFast env ctx st n.c0 fuel';
      bindF (_, st2), r2 ← checkFast env ctx st1 n.c1 n.c0 r1;
      bindF (_, st3), r3 ← checkFast env ctx st2 n.c2 n.c0 r2;
      bindE (a4, res) ← st3.arena.mkSort l;
      okFuel (res, st3.withArena a4) r3
    else if t == tagSRefl then
      bindF (got, st1), r1 ← inferFast env ctx st n.c1 fuel';
      if isSmallTypeHeadFast st1.arena n.c0 && sameNode st1.arena got n.c0 then
        bindE (a2, res) ← st1.arena.mkSEq n.c0 n.c1 n.c1;
        okFuel (res, st1.withArena a2) r1
      else
        bindF (_, st2), r2 ← inferSortFast env ctx st1 n.c0 r1;
        bindF (eqT, st3), r3 ← isDefEqTyFast env ctx st2 got n.c0 r2;
        if !eqT then .error .typeMismatch else
        bindE (a4, res) ← st3.arena.mkSEq n.c0 n.c1 n.c1;
        okFuel (res, st3.withArena a4) r3
    else if t == tagSEmpty then
      bindE (a1, res) ← st.arena.mkSort n.aux;
      okFuel (res, st.withArena a1) fuel'
    else if t == tagElimSEmpty then
      bindF (sTy, st1), r1 ← inferFast env ctx st n.c1 fuel';
      bindW sTyW, st2, r2 ← env, st1, sTy, true, r1;
      if (st2.arena.nodeAt sTyW.toNat).tag == tagSEmpty then
        let (ctx1, st2') := st2.pushCtx ctx sTyW
        bindF (_, st3), r3 ← inferSortFast env ctx1 st2' n.c0 r2;
        bindE (a4, res) ← substFast st3.arena n.c0 n.c1;
        okFuel (res, st3.withArena a4) r3
      else .error (.expectedFormer "SEmpty")
    else if t == tagSquash then
      bindF (l, st1), r1 ← inferSortFast env ctx st n.c0 fuel';
      bindE (a2, res) ← st1.arena.mkSort l;
      okFuel (res, st1.withArena a2) r1
    else if t == tagMkSquash then
      bindF (got, st1), r1 ← inferFast env ctx st n.c1 fuel';
      if isSmallTypeHeadFast st1.arena n.c0 && sameNode st1.arena got n.c0 then
        bindE (a2, res) ← st1.arena.mkSquash n.c0;
        okFuel (res, st1.withArena a2) r1
      else
        bindF (_, st2), r2 ← inferSortFast env ctx st1 n.c0 r1;
        bindF (eqT, st3), r3 ← isDefEqTyFast env ctx st2 got n.c0 r2;
        if !eqT then .error .typeMismatch else
        bindE (a4, res) ← st3.arena.mkSquash n.c0;
        okFuel (res, st3.withArena a4) r3
    else if t == tagElimSquash then
      bindF (sTy, st1), r1 ← inferFast env ctx st n.c2 fuel';
      bindW sTyW, st2, r2 ← env, st1, sTy, true, r1;
      let sn := st2.arena.nodeAt sTyW.toNat
      if sn.tag == tagSquash then
        let srcTy := sn.c0
        let (ctxM, st2') := st2.pushCtx ctx sTyW
        bindF (_, st3), r3 ← inferSortFast env ctxM st2' n.c0 r2;
        let buildC : Except Error (Arena × NodeId) := do
          let (a1, srcL) ← liftFast st3.arena srcTy 1 0
          let (a2, v0) ← a1.mkVar 0
          let (a3, packed) ← a2.mkMkSquash srcL v0
          let (a4, mL) ← liftFast a3 n.c0 1 1
          let (a5, sub) ← substFast a4 mL packed
          a5.mkSquash sub
        bindE (aC, caseTy) ← buildC;
        let (ctxC, st3') := (st3.withArena aC).pushCtx ctx srcTy
        bindF (_, st4), r4 ← checkFast env ctxC st3' n.c1 caseTy r3;
        let buildR : Except Error (Arena × NodeId) := do
          let (a1, ms) ← substFast st4.arena n.c0 n.c2
          a1.mkSquash ms
        bindE (aF, res) ← buildR;
        okFuel (res, st4.withArena aF) r4
      else .error (.expectedFormer "Squash")
    else if t == tagUnsquashEmpty then
      bindF (sTy, st1), r1 ← inferFast env ctx st n.c0 fuel';
      bindW sTyW, st2, r2 ← env, st1, sTy, true, r1;
      let sn := st2.arena.nodeAt sTyW.toNat
      if sn.tag == tagSquash then
        bindW innerW, st3, r3 ← env, st2, sn.c0, true, r2;
        if (st3.arena.nodeAt innerW.toNat).tag == tagEmpty then
          okFuel (innerW, st3) r3
        else .error (.expectedFormer "Empty")
      else .error (.expectedFormer "Squash(Empty)")
    else if t == tagW then
      bindF (l1, st1), r1 ← inferSortFast env ctx st n.c0 fuel';
      let (ctx1, st1') := st1.pushCtx ctx n.c0
      bindF (l2, st2), r2 ← inferSortFast env ctx1 st1' n.c1 r1;
      bindE (a3, res) ← st2.arena.mkSort (max l1 l2);
      okFuel (res, st2.withArena a3) r2
    else if t == tagSup then
      bindF (_, st1), r1 ← inferSortFast env ctx st n.c0 fuel';
      let (ctx1, st1') := st1.pushCtx ctx n.c0
      bindF (_, st2), r2 ← inferSortFast env ctx1 st1' n.c1 r1;
      bindF (_, st3), r3 ← checkFast env ctx st2 n.c2 n.c0 r2;
      let build : Except Error (Arena × NodeId × NodeId) := do
        let (a1, wTy) ← st3.arena.mkW n.c0 n.c1
        let (a2, pA) ← substFast a1 n.c1 n.c2
        let (a3, wL) ← liftFast a2 wTy 1 0
        let (a4, fExp) ← a3.mkPi pA wL
        .ok (a4, wTy, fExp)
      bindE (a4, wTy, fExp) ← build;
      bindF (_, st4), r4 ← checkFast env ctx (st3.withArena a4) n.c3 fExp r3;
      okFuel (wTy, st4) r4
    else if t == tagElimW then
      bindF (sTy, st1), r1 ← inferFast env ctx st n.c2 fuel';
      bindW sTyW, st2, r2 ← env, st1, sTy, true, r1;
      let sn := st2.arena.nodeAt sTyW.toNat
      if sn.tag == tagW then
        let shape := sn.c0; let pos := sn.c1
        let (ctxM, st2') := st2.pushCtx ctx sTyW
        bindF (_, st3), r3 ← inferSortFast env ctxM st2' n.c0 r2;
        let build : Except Error (Arena × NodeId × NodeId × NodeId) := do
          let (a1, sL2) ← liftFast st3.arena sTyW 2 0
          let (a2, fTy) ← a1.mkPi pos sL2
          let (a3, mL3) ← liftFast a2 n.c0 3 1
          let (a4, v1) ← a3.mkVar 1
          let (a5, v0) ← a4.mkVar 0
          let (a6, app10) ← a5.mkApp v1 v0
          let (a7, ihCod) ← substFast a6 mL3 app10
          let (a8, posL1) ← liftFast a7 pos 1 0
          let (a9, ihTy) ← a8.mkPi posL1 ihCod
          let (a10, shL3) ← liftFast a9 shape 3 0
          let (a11, posL3) ← liftFast a10 pos 3 1
          let (a12, v2) ← a11.mkVar 2
          let (a13, supAf) ← a12.mkSup shL3 posL3 v2 v1
          let (a14, stepTy) ← substFast a13 mL3 supAf
          .ok (a14, fTy, ihTy, stepTy)
        bindE (aB, fTy, ihTy, stepTy) ← build;
        let (ctx1, st3a) := (st3.withArena aB).pushCtx ctx shape
        let (ctx2, st3b) := st3a.pushCtx ctx1 fTy
        let (ctx3, st3c) := st3b.pushCtx ctx2 ihTy
        bindF (_, st4), r4 ← checkFast env ctx3 st3c n.c1 stepTy r3;
        bindE (aF, res) ← substFast st4.arena n.c0 n.c2;
        okFuel (res, st4.withArena aF) r4
      else .error (.expectedFormer "W")
    else if t == tagWf then
      let l := n.aux
      if l == UInt64.size.toUInt64 - 1 then .error .levelOverflow else
      bindF (sl, st1), r1 ← inferSortFast env ctx st n.c0 fuel';
      if sl != l then .error (.levelMismatch l sl) else
      bindE (a2, natN) ← st1.arena.mkNat;
      let (ctx1, st2) := (st1.withArena a2).pushCtx ctx n.c0
      bindF (_, st3), r2 ← checkFast env ctx1 st2 n.c1 natN r1;
      bindE (a4, res) ← st3.arena.mkSort l;
      okFuel (res, st3.withArena a4) r2
    else if t == tagSupf then
      let l := n.aux
      if l == UInt64.size.toUInt64 - 1 then .error .levelOverflow else
      bindF (sl, st1), r1 ← inferSortFast env ctx st n.c0 fuel';
      if sl != l then .error (.levelMismatch l sl) else
      bindE (a2, natN) ← st1.arena.mkNat;
      let (ctx1, st2) := (st1.withArena a2).pushCtx ctx n.c0
      bindF (_, st3), r2 ← checkFast env ctx1 st2 n.c1 natN r1;
      bindF (_, st4), r3 ← checkFast env ctx st3 n.c2 n.c0 r2;
      let build : Except Error (Arena × NodeId × NodeId) := do
        let (a1, wfTy) ← st4.arena.mkWf l n.c0 n.c1
        let (a2, nA) ← substFast a1 n.c1 n.c2
        let (a3, csExp) ← mkVecFast a2 l wfTy nA
        .ok (a3, wfTy, csExp)
      bindE (a5, wfTy, csExp) ← build;
      bindF (_, st5), r4 ← checkFast env ctx (st4.withArena a5) n.c3 csExp r3;
      okFuel (wfTy, st5) r4
    else if t == tagElimWf then
      bindF (sTy, st1), r1 ← inferFast env ctx st n.c2 fuel';
      bindW sTyW, st2, r2 ← env, st1, sTy, true, r1;
      let sn := st2.arena.nodeAt sTyW.toNat
      if sn.tag == tagWf then
        let l := sn.aux; let shape := sn.c0; let arity := sn.c1
        let (ctxM, st2') := st2.pushCtx ctx sTyW
        bindF (_, st3), r3 ← inferSortFast env ctxM st2' n.c0 r2;
        let build : Except Error (Arena × NodeId × NodeId × NodeId) := do
          let (a1, sL1) ← liftFast st3.arena sTyW 1 0
          let (a2, csTy) ← mkVecFast a1 l sL1 arity
          let (a3, sL3) ← liftFast a2 sTyW 3 0
          let (a4, arL2) ← liftFast a3 arity 2 0
          let (a5, v1) ← a4.mkVar 1
          let (a6, v0) ← a5.mkVar 0
          let (a7, nthCall) ← mkNthFast a6 l sL3 arL2 v1 v0
          let (a8, mL3) ← liftFast a7 n.c0 3 1
          let (a9, ihCod) ← substFast a8 mL3 nthCall
          let (a10, arL1) ← liftFast a9 arity 1 0
          let (a11, finAr) ← mkFinFast a10 arL1
          let (a12, ihTy) ← a11.mkPi finAr ihCod
          let (a13, shL3) ← liftFast a12 shape 3 0
          let (a14, arL3) ← liftFast a13 arity 3 1
          let (a15, v2) ← a14.mkVar 2
          let (a16, supfAcs) ← a15.mkSupf l shL3 arL3 v2 v1
          let (a17, stepTy) ← substFast a16 mL3 supfAcs
          .ok (a17, csTy, ihTy, stepTy)
        bindE (aB, csTy, ihTy, stepTy) ← build;
        let (ctx1, st3a) := (st3.withArena aB).pushCtx ctx shape
        let (ctx2, st3b) := st3a.pushCtx ctx1 csTy
        let (ctx3, st3c) := st3b.pushCtx ctx2 ihTy
        bindF (_, st4), r4 ← checkFast env ctx3 st3c n.c1 stepTy r3;
        bindE (aF, res) ← substFast st4.arena n.c0 n.c2;
        okFuel (res, st4.withArena aF) r4
      else .error (.expectedFormer "Wf")
    else
      .error .outOfFuel
termination_by fuel

end

-- ============================================================================
-- Environment checking over `BaseArena` and `FastDecl`
-- ============================================================================

structure FastCheckReport where
  env : FastEnv
  statuses : Array DeclStatus

/-- Boolean bounds check that `d`'s type and optional body reside in `0..sz-1`. -/
@[inline] def FastDecl.inBoundsBool (d : FastDecl) (sz : Nat) : Bool :=
  decide (d.ty.toNat < sz) &&
  match d.body with
  | none => true
  | some b => decide (b.toNat < sz)

/-- Scan `refs[k..]` against prefix `env` of length `idx`. -/
def scanRefsFast (env : FastEnv) (idx : Nat) (refs : Array UInt32) (k : Nat)
    (badDeps : Array UInt32) : Option UInt32 × Array UInt32 :=
  if hk : k < refs.size then
    let r := refs[k]
    if r.toNat >= idx then
      (some r, badDeps)
    else
      let badDeps' :=
        if (env.get r).isNone && !badDeps.contains r then badDeps.push r
        else badDeps
      scanRefsFast env idx refs (k + 1) badDeps'
  else
    (none, badDeps)
termination_by refs.size - k

/-- Check a single `FastDecl` in the verified prefix `env` over read-only `base`. -/
def checkDeclFast (base : BaseArena) (env : FastEnv) (d : FastDecl) (fuel : Nat) :
    Except Error Unit :=
  let st0 := FastState.ofBase base
  match inferSortFast env FastCtx.empty st0 d.ty fuel with
  | .error err => .error err
  | .ok ((_, st1), ⟨r1, _⟩) =>
    match d.body with
    | none => .ok ()
    | some b =>
      match checkFast env FastCtx.empty st1 b d.ty r1 with
      | .error err => .error err
      | .ok _ => .ok ()

/-- Compute the environment slot and status for `d` against verified prefix `env`. -/
abbrev checkDeclStatusFast (base : BaseArena) (cfg : CheckConfig) (env : FastEnv) (d : FastDecl) :
    Option FastDecl × DeclStatus :=
  if !d.inBoundsBool base.nodes.size then
    (none, .rejected (.unknownConst 0))
  else
    let a0 := Arena.ofBase base
    let idx := env.size
    let refs := declRefsFast a0 d
    let (outOfScope, badDeps) := scanRefsFast env idx refs 0 #[]
    match outOfScope with
    | some r => (none, .rejected (.unknownConst r))
    | none =>
      if !badDeps.isEmpty then
        (none, .skippedDependsOn badDeps)
      else if d.body.isNone && !cfg.allowAxioms then
        (none, .rejected (.axiomDisallowed d.name))
      else if !declAllowedByMaxLevelFast a0 cfg d then
        (none, .rejected .levelOverflow)
      else
        match checkDeclFast base env d cfg.fuelPerDecl with
        | .ok () =>
          (some d, if d.body.isSome then .verified else .axiom_)
        | .error .outOfFuel =>
          (none, .skippedFuel)
        | .error err =>
          (none, .rejected err)

/-- Single step of `checkEnvFast`. -/
def checkEnvStepFast (base : BaseArena) (cfg : CheckConfig) (env : FastEnv)
    (statuses : Array DeclStatus) (d : FastDecl) : FastEnv × Array DeclStatus :=
  let (slot, st) := checkDeclStatusFast base cfg env d
  (env.push slot, statuses.push st)

/-- Tail-recursive declaration checker over `decls[idx..]`. -/
def checkEnvLoopFast (base : BaseArena) (decls : Array FastDecl) (cfg : CheckConfig)
    (idx : Nat) (env : FastEnv) (statuses : Array DeclStatus) : FastCheckReport :=
  if h : idx < decls.size then
    let (env', statuses') := checkEnvStepFast base cfg env statuses decls[idx]
    checkEnvLoopFast base decls cfg (idx + 1) env' statuses'
  else
    { env, statuses }
termination_by decls.size - idx

/-- Check declarations `0..decls.size` in order over read-only `base` with upfront
    `O(|base|)` well-formedness validation (`checkBaseWF`) and sound fuel-skipping. -/
def checkEnvFast (base : BaseArena) (decls : Array FastDecl) (cfg : CheckConfig := {}) :
    FastCheckReport :=
  if !checkBaseWF base then
    { env := FastEnv.ofSlots (Array.replicate decls.size none),
      statuses := Array.replicate decls.size (.rejected (.unknownConst 0)) }
  else
    checkEnvLoopFast base decls cfg 0 (FastEnv.prefixOf (decls.map some) 0) (Array.mkEmpty decls.size)

end CoreKernel
