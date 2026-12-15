import CoreKernel.Fuel
import CoreKernel.FastArena
import CoreKernel.FastSubst

/-!
Arena-backed, memoized, total weak-head reduction (`whnfFast`) for `K0`.

Mirrors `CoreKernel/Reduce.lean` and Rust `crates/core-kernel/src/reduce.rs`:
- O(1) `isImmediateWhnf` fast path (no fuel spent, no memo lookup).
- Per-declaration `WhnfMemo` (`(NodeId, unfoldDelta) ↦ NodeId`), cleared at 16,384 entries.
- Application spine unrolling + batched simultaneous β-reduction via `substManyFast`.
- Reuse unchanged `NodeId` when subterm does not reduce.
-/

namespace CoreKernel

open Arena

/-- Unboxed scalar WHNF cache entry (`orig ↦ res` under mode `ud`). -/
structure WhnfEntry where
  orig : UInt32
  res : UInt32
  ud : Bool
  deriving Inhabited

/-- Unboxed `UInt64`-keyed WHNF memo table (zero tuple allocation on lookup). -/
abbrev WhnfMemo := Std.HashMap UInt64 WhnfEntry

@[inline] def whnfKey (h : UInt64) (ud : Bool) : UInt64 :=
  if ud then h else h ^^^ (0x9e3779b97f4a7c15 : UInt64)

/-- True for nodes already in weak-head normal form. -/
@[inline] def isImmediateWhnf (a : Arena) (e : NodeId) (unfoldDelta : Bool) : Bool :=
  let t := (a.nodeAt e.toNat).tag
  if t == tagConst then !unfoldDelta
  else if t == tagApp || t == tagFst || t == tagSnd || t == tagElimNat ||
          t == tagCase || t == tagJ || t == tagElimSquash ||
          t == tagUnsquashEmpty || t == tagElimW || t == tagElimWf then
    false
  else
    true

/-- Unroll a left-nested `app` spine into `(head, args)` with `args` outermost-first. -/
def unrollAppSpine (a : Arena) (e : NodeId) (acc : List NodeId) : NodeId × List NodeId :=
  let n := a.nodeAt e.toNat
  if n.tag == tagApp then
    if _h : n.c0.toNat < e.toNat then
      unrollAppSpine a n.c0 (n.c1 :: acc)
    else
      (e, acc)
  else
    (e, acc)
termination_by e.toNat

/-- Peel leading `lam` binders from `cur` matching available `args`, returning
    `(body, consumedArgs, remainingArgs)`. -/
def peelLamsFast (a : Arena) (cur : NodeId) (args : List NodeId) (consumed : Array NodeId) :
    NodeId × Array NodeId × List NodeId :=
  match args with
  | [] => (cur, consumed, [])
  | arg :: rest =>
    let n := a.nodeAt cur.toNat
    if n.tag == tagLam then
      peelLamsFast a n.c1 rest (consumed.push arg)
    else
      (cur, consumed, arg :: rest)

/-- Rebuild an `app` spine from `head` and outermost-first `args`. -/
def rebuildAppSpine (a : Arena) (head : NodeId) (args : List NodeId) :
    Except Error (Arena × NodeId) :=
  match args with
  | [] => .ok (a, head)
  | arg :: rest => do
    let (a1, appNode) ← a.mkApp head arg
    rebuildAppSpine a1 appNode rest

/-- Weak-head normalize `e` in arena `a` with memoization and spine-batched β-reduction.
    100% total (`termination_by fuel`). -/
def whnfFast (env : FastEnv) (a : Arena) (memo : WhnfMemo) (e : NodeId)
    (unfoldDelta : Bool) (fuel : Nat) : FuelRes (Arena × NodeId × WhnfMemo) fuel :=
  if isImmediateWhnf a e unfoldDelta then
    okFuel (a, e, memo) fuel
  else
    let key : UInt64 := whnfKey (a.hashAt e.toNat) unfoldDelta
    let hit : Option NodeId :=
      match memo[key]? with
      | some entry => if entry.ud == unfoldDelta && sameNode a entry.orig e then some entry.res else none
      | none => none
    match hit with
    | some w => okFuel (a, w, memo) fuel
    | none =>
      let memo := if memo.size ≥ 262144 then {} else memo
      match fuel with
      | 0 => .error .outOfFuel
      | fuel' + 1 =>
        let n := a.nodeAt e.toNat
        let t := n.tag
        if t == tagConst then
          if unfoldDelta then
            match env.body n.aux.toUInt32 with
            | some b =>
              match whnfFast env a memo b unfoldDelta fuel' with
              | .error err => .error err
              | .ok ((a1, w, m1), ⟨r1, h1⟩) =>
                okFuel (a1, w, m1.insert key ⟨e, w, unfoldDelta⟩) r1 (by omega)
            | none => okFuel (a, e, memo.insert key ⟨e, e, unfoldDelta⟩) fuel'
          else
            okFuel (a, e, memo.insert key ⟨e, e, unfoldDelta⟩) fuel'

        else if t == tagApp then
          let (head, args) := unrollAppSpine a e []
          match whnfFast env a memo head unfoldDelta fuel' with
          | .error err => .error err
          | .ok ((a1, f, m1), ⟨r1, h1⟩) =>
            let (body, consumed, rem) := peelLamsFast a1 f args #[]
            if consumed.size > 0 then
              match substManyFast a1 body consumed with
              | .error err => .error err
              | .ok (a2, next0) =>
                match rebuildAppSpine a2 next0 rem with
                | .error err => .error err
                | .ok (a3, next) =>
                  match whnfFast env a3 m1 next unfoldDelta r1 with
                  | .error err => .error err
                  | .ok ((a4, w, m4), ⟨r2, h2⟩) =>
                    okFuel (a4, w, m4.insert key ⟨e, w, unfoldDelta⟩) r2 (by omega)
            else if f == head then
              okFuel (a1, e, m1.insert key ⟨e, e, unfoldDelta⟩) r1 (by omega)
            else
              match rebuildAppSpine a1 f args with
              | .error err => .error err
              | .ok (a2, rebuilt) =>
                okFuel (a2, rebuilt, m1.insert key ⟨e, rebuilt, unfoldDelta⟩) r1 (by omega)

        else if t == tagFst then
          match whnfFast env a memo n.c0 unfoldDelta fuel' with
          | .error err => .error err
          | .ok ((a1, pw, m1), ⟨r1, h1⟩) =>
            let pn := a1.nodeAt pw.toNat
            if pn.tag == tagPair then
              match whnfFast env a1 m1 pn.c2 unfoldDelta r1 with
              | .error err => .error err
              | .ok ((a2, w, m2), ⟨r2, h2⟩) =>
                okFuel (a2, w, m2.insert key ⟨e, w, unfoldDelta⟩) r2 (by omega)
            else if pw == n.c0 then
              okFuel (a1, e, m1.insert key ⟨e, e, unfoldDelta⟩) r1 (by omega)
            else
              match a1.mkFst pw with
              | .error err => .error err
              | .ok (a2, res) =>
                okFuel (a2, res, m1.insert key ⟨e, res, unfoldDelta⟩) r1 (by omega)

        else if t == tagSnd then
          match whnfFast env a memo n.c0 unfoldDelta fuel' with
          | .error err => .error err
          | .ok ((a1, pw, m1), ⟨r1, h1⟩) =>
            let pn := a1.nodeAt pw.toNat
            if pn.tag == tagPair then
              match whnfFast env a1 m1 pn.c3 unfoldDelta r1 with
              | .error err => .error err
              | .ok ((a2, w, m2), ⟨r2, h2⟩) =>
                okFuel (a2, w, m2.insert key ⟨e, w, unfoldDelta⟩) r2 (by omega)
            else if pw == n.c0 then
              okFuel (a1, e, m1.insert key ⟨e, e, unfoldDelta⟩) r1 (by omega)
            else
              match a1.mkSnd pw with
              | .error err => .error err
              | .ok (a2, res) =>
                okFuel (a2, res, m1.insert key ⟨e, res, unfoldDelta⟩) r1 (by omega)

        else if t == tagElimNat then
          match whnfFast env a memo n.c3 unfoldDelta fuel' with
          | .error err => .error err
          | .ok ((a1, s, m1), ⟨r1, h1⟩) =>
            let sn := a1.nodeAt s.toNat
            if sn.tag == tagZero then
              match whnfFast env a1 m1 n.c1 unfoldDelta r1 with
              | .error err => .error err
              | .ok ((a2, w, m2), ⟨r2, h2⟩) =>
                okFuel (a2, w, m2.insert key ⟨e, w, unfoldDelta⟩) r2 (by omega)
            else if sn.tag == tagNatLit then
              if sn.aux == 0 then
                match whnfFast env a1 m1 n.c1 unfoldDelta r1 with
                | .error err => .error err
                | .ok ((a2, w, m2), ⟨r2, h2⟩) =>
                  okFuel (a2, w, m2.insert key ⟨e, w, unfoldDelta⟩) r2 (by omega)
              else
                let build : Except Error (Arena × NodeId) := do
                  let (a2, k) ← if sn.aux == 1 then a1.mkZero else a1.mkNatLit (sn.aux - 1)
                  let (a3, ih) ← a2.mkElimNat n.c0 n.c1 n.c2 k
                  subst2Fast a3 n.c2 k ih
                match build with
                | .error err => .error err
                | .ok (a4, next) =>
                  match whnfFast env a4 m1 next unfoldDelta r1 with
                  | .error err => .error err
                  | .ok ((a5, w, m5), ⟨r2, h2⟩) =>
                    okFuel (a5, w, m5.insert key ⟨e, w, unfoldDelta⟩) r2 (by omega)
            else if sn.tag == tagSucc then
              let build : Except Error (Arena × NodeId) := do
                let (a2, ih) ← a1.mkElimNat n.c0 n.c1 n.c2 sn.c0
                subst2Fast a2 n.c2 sn.c0 ih
              match build with
              | .error err => .error err
              | .ok (a3, next) =>
                match whnfFast env a3 m1 next unfoldDelta r1 with
                | .error err => .error err
                | .ok ((a4, w, m4), ⟨r2, h2⟩) =>
                  okFuel (a4, w, m4.insert key ⟨e, w, unfoldDelta⟩) r2 (by omega)
            else if s == n.c3 then
              okFuel (a1, e, m1.insert key ⟨e, e, unfoldDelta⟩) r1 (by omega)
            else
              match a1.mkElimNat n.c0 n.c1 n.c2 s with
              | .error err => .error err
              | .ok (a2, res) =>
                okFuel (a2, res, m1.insert key ⟨e, res, unfoldDelta⟩) r1 (by omega)

        else if t == tagCase then
          match whnfFast env a memo n.c3 unfoldDelta fuel' with
          | .error err => .error err
          | .ok ((a1, s, m1), ⟨r1, h1⟩) =>
            let sn := a1.nodeAt s.toNat
            if sn.tag == tagInl then
              match substFast a1 n.c1 sn.c2 with
              | .error err => .error err
              | .ok (a2, next) =>
                match whnfFast env a2 m1 next unfoldDelta r1 with
                | .error err => .error err
                | .ok ((a3, w, m3), ⟨r2, h2⟩) =>
                  okFuel (a3, w, m3.insert key ⟨e, w, unfoldDelta⟩) r2 (by omega)
            else if sn.tag == tagInr then
              match substFast a1 n.c2 sn.c2 with
              | .error err => .error err
              | .ok (a2, next) =>
                match whnfFast env a2 m1 next unfoldDelta r1 with
                | .error err => .error err
                | .ok ((a3, w, m3), ⟨r2, h2⟩) =>
                  okFuel (a3, w, m3.insert key ⟨e, w, unfoldDelta⟩) r2 (by omega)
            else if s == n.c3 then
              okFuel (a1, e, m1.insert key ⟨e, e, unfoldDelta⟩) r1 (by omega)
            else
              match a1.mkCase n.c0 n.c1 n.c2 s with
              | .error err => .error err
              | .ok (a2, res) =>
                okFuel (a2, res, m1.insert key ⟨e, res, unfoldDelta⟩) r1 (by omega)

        else if t == tagJ then
          match whnfFast env a memo n.c2 unfoldDelta fuel' with
          | .error err => .error err
          | .ok ((a1, s, m1), ⟨r1, h1⟩) =>
            let sn := a1.nodeAt s.toNat
            if sn.tag == tagRefl then
              match whnfFast env a1 m1 n.c1 unfoldDelta r1 with
              | .error err => .error err
              | .ok ((a2, w, m2), ⟨r2, h2⟩) =>
                okFuel (a2, w, m2.insert key ⟨e, w, unfoldDelta⟩) r2 (by omega)
            else if s == n.c2 then
              okFuel (a1, e, m1.insert key ⟨e, e, unfoldDelta⟩) r1 (by omega)
            else
              match a1.mkJ n.c0 n.c1 s with
              | .error err => .error err
              | .ok (a2, res) =>
                okFuel (a2, res, m1.insert key ⟨e, res, unfoldDelta⟩) r1 (by omega)

        else if t == tagElimSquash then
          match whnfFast env a memo n.c2 unfoldDelta fuel' with
          | .error err => .error err
          | .ok ((a1, s, m1), ⟨r1, h1⟩) =>
            let sn := a1.nodeAt s.toNat
            if sn.tag == tagMkSquash then
              match substFast a1 n.c1 sn.c1 with
              | .error err => .error err
              | .ok (a2, next) =>
                match whnfFast env a2 m1 next unfoldDelta r1 with
                | .error err => .error err
                | .ok ((a3, w, m3), ⟨r2, h2⟩) =>
                  okFuel (a3, w, m3.insert key ⟨e, w, unfoldDelta⟩) r2 (by omega)
            else if s == n.c2 then
              okFuel (a1, e, m1.insert key ⟨e, e, unfoldDelta⟩) r1 (by omega)
            else
              match a1.mkElimSquash n.c0 n.c1 s with
              | .error err => .error err
              | .ok (a2, res) =>
                okFuel (a2, res, m1.insert key ⟨e, res, unfoldDelta⟩) r1 (by omega)

        else if t == tagUnsquashEmpty then
          match whnfFast env a memo n.c0 unfoldDelta fuel' with
          | .error err => .error err
          | .ok ((a1, s, m1), ⟨r1, h1⟩) =>
            let sn := a1.nodeAt s.toNat
            if sn.tag == tagMkSquash then
              match whnfFast env a1 m1 sn.c1 unfoldDelta r1 with
              | .error err => .error err
              | .ok ((a2, w, m2), ⟨r2, h2⟩) =>
                okFuel (a2, w, m2.insert key ⟨e, w, unfoldDelta⟩) r2 (by omega)
            else if s == n.c0 then
              okFuel (a1, e, m1.insert key ⟨e, e, unfoldDelta⟩) r1 (by omega)
            else
              match a1.mkUnsquashEmpty s with
              | .error err => .error err
              | .ok (a2, res) =>
                okFuel (a2, res, m1.insert key ⟨e, res, unfoldDelta⟩) r1 (by omega)

        else if t == tagElimW then
          match whnfFast env a memo n.c2 unfoldDelta fuel' with
          | .error err => .error err
          | .ok ((a1, s, m1), ⟨r1, h1⟩) =>
            let sn := a1.nodeAt s.toNat
            if sn.tag == tagSup then
              let build : Except Error (Arena × NodeId) := do
                let (a2, dom) ← substFast a1 sn.c1 sn.c2
                let (a3, ml) ← liftFast a2 n.c0 1 1
                let (a4, sl) ← liftFast a3 n.c1 1 3
                let (a5, fl) ← liftFast a4 sn.c3 1 0
                let (a6, v0) ← a5.mkVar 0
                let (a7, fa) ← a6.mkApp fl v0
                let (a8, ihb) ← a7.mkElimW ml sl fa
                let (a9, ih) ← a8.mkLam dom ihb
                subst3Fast a9 n.c1 sn.c2 sn.c3 ih
              match build with
              | .error err => .error err
              | .ok (a10, next) =>
                match whnfFast env a10 m1 next unfoldDelta r1 with
                | .error err => .error err
                | .ok ((a11, w, m11), ⟨r2, h2⟩) =>
                  okFuel (a11, w, m11.insert key ⟨e, w, unfoldDelta⟩) r2 (by omega)
            else if s == n.c2 then
              okFuel (a1, e, m1.insert key ⟨e, e, unfoldDelta⟩) r1 (by omega)
            else
              match a1.mkElimW n.c0 n.c1 s with
              | .error err => .error err
              | .ok (a2, res) =>
                okFuel (a2, res, m1.insert key ⟨e, res, unfoldDelta⟩) r1 (by omega)

        else if t == tagElimWf then
          match whnfFast env a memo n.c2 unfoldDelta fuel' with
          | .error err => .error err
          | .ok ((a1, s, m1), ⟨r1, h1⟩) =>
            let sn := a1.nodeAt s.toNat
            if sn.tag == tagSupf then
              let build : Except Error (Arena × NodeId) := do
                let l := sn.aux
                let (a2, wfTy) ← a1.mkWf l sn.c0 sn.c1
                let (a3, nA) ← substFast a2 sn.c1 sn.c2
                let (a4, dom) ← mkFinFast a3 nA
                let (a5, wfL) ← liftFast a4 wfTy 1 0
                let (a6, nAL) ← liftFast a5 nA 1 0
                let (a7, csL) ← liftFast a6 sn.c3 1 0
                let (a8, v0) ← a7.mkVar 0
                let (a9, child) ← mkNthFast a8 l wfL nAL csL v0
                let (a10, ml) ← liftFast a9 n.c0 1 1
                let (a11, sl) ← liftFast a10 n.c1 1 3
                let (a12, ihb) ← a11.mkElimWf ml sl child
                let (a13, ih) ← a12.mkLam dom ihb
                subst3Fast a13 n.c1 sn.c2 sn.c3 ih
              match build with
              | .error err => .error err
              | .ok (a14, next) =>
                match whnfFast env a14 m1 next unfoldDelta r1 with
                | .error err => .error err
                | .ok ((a15, w, m15), ⟨r2, h2⟩) =>
                  okFuel (a15, w, m15.insert key ⟨e, w, unfoldDelta⟩) r2 (by omega)
            else if s == n.c2 then
              okFuel (a1, e, m1.insert key ⟨e, e, unfoldDelta⟩) r1 (by omega)
            else
              match a1.mkElimWf n.c0 n.c1 s with
              | .error err => .error err
              | .ok (a2, res) =>
                okFuel (a2, res, m1.insert key ⟨e, res, unfoldDelta⟩) r1 (by omega)

        else
          okFuel (a, e, memo.insert key ⟨e, e, unfoldDelta⟩) fuel'
termination_by fuel

/-- If `e` is a spine headed by a defined `const id`, return `some id`. -/
def deltaHeadFast (env : FastEnv) (a : Arena) (e : NodeId) : Option UInt32 :=
  let n := a.nodeAt e.toNat
  let t := n.tag
  if t == tagConst then
    let id := n.aux.toUInt32
    (env.body id).map (fun _ => id)
  else if t == tagApp || t == tagFst || t == tagSnd || t == tagUnsquashEmpty then
    if _h : n.c0.toNat < e.toNat then deltaHeadFast env a n.c0 else none
  else if t == tagElimEmpty || t == tagElimSEmpty then
    if _h : n.c1.toNat < e.toNat then deltaHeadFast env a n.c1 else none
  else if t == tagJ || t == tagElimSquash || t == tagElimW || t == tagElimWf then
    if _h : n.c2.toNat < e.toNat then deltaHeadFast env a n.c2 else none
  else if t == tagCase || t == tagElimNat then
    if _h : n.c3.toNat < e.toNat then deltaHeadFast env a n.c3 else none
  else
    none
termination_by e.toNat

/-- Replace the defined `const` at the head of `e`'s elimination spine with its body once. -/
def unfoldHeadOnceFast (env : FastEnv) (a : Arena) (e : NodeId) :
    Except Error (Arena × Option NodeId) :=
  let n := a.nodeAt e.toNat
  let t := n.tag
  if t == tagConst then
    .ok (a, env.body n.aux.toUInt32)
  else if t == tagApp then
    if _h : n.c0.toNat < e.toNat then do
      let (a1, r) ← unfoldHeadOnceFast env a n.c0
      match r with
      | none => .ok (a1, none)
      | some f' =>
        let (a2, res) ← a1.mkApp f' n.c1
        .ok (a2, some res)
    else .ok (a, none)
  else if t == tagFst then
    if _h : n.c0.toNat < e.toNat then do
      let (a1, r) ← unfoldHeadOnceFast env a n.c0
      match r with
      | none => .ok (a1, none)
      | some p' =>
        let (a2, res) ← a1.mkFst p'
        .ok (a2, some res)
    else .ok (a, none)
  else if t == tagSnd then
    if _h : n.c0.toNat < e.toNat then do
      let (a1, r) ← unfoldHeadOnceFast env a n.c0
      match r with
      | none => .ok (a1, none)
      | some p' =>
        let (a2, res) ← a1.mkSnd p'
        .ok (a2, some res)
    else .ok (a, none)
  else if t == tagElimEmpty then
    if _h : n.c1.toNat < e.toNat then do
      let (a1, r) ← unfoldHeadOnceFast env a n.c1
      match r with
      | none => .ok (a1, none)
      | some s' =>
        let (a2, res) ← a1.mkElimEmpty n.c0 s'
        .ok (a2, some res)
    else .ok (a, none)
  else if t == tagElimSEmpty then
    if _h : n.c1.toNat < e.toNat then do
      let (a1, r) ← unfoldHeadOnceFast env a n.c1
      match r with
      | none => .ok (a1, none)
      | some s' =>
        let (a2, res) ← a1.mkElimSEmpty n.c0 s'
        .ok (a2, some res)
    else .ok (a, none)
  else if t == tagCase then
    if _h : n.c3.toNat < e.toNat then do
      let (a1, r) ← unfoldHeadOnceFast env a n.c3
      match r with
      | none => .ok (a1, none)
      | some s' =>
        let (a2, res) ← a1.mkCase n.c0 n.c1 n.c2 s'
        .ok (a2, some res)
    else .ok (a, none)
  else if t == tagElimNat then
    if _h : n.c3.toNat < e.toNat then do
      let (a1, r) ← unfoldHeadOnceFast env a n.c3
      match r with
      | none => .ok (a1, none)
      | some s' =>
        let (a2, res) ← a1.mkElimNat n.c0 n.c1 n.c2 s'
        .ok (a2, some res)
    else .ok (a, none)
  else if t == tagJ then
    if _h : n.c2.toNat < e.toNat then do
      let (a1, r) ← unfoldHeadOnceFast env a n.c2
      match r with
      | none => .ok (a1, none)
      | some s' =>
        let (a2, res) ← a1.mkJ n.c0 n.c1 s'
        .ok (a2, some res)
    else .ok (a, none)
  else if t == tagElimSquash then
    if _h : n.c2.toNat < e.toNat then do
      let (a1, r) ← unfoldHeadOnceFast env a n.c2
      match r with
      | none => .ok (a1, none)
      | some s' =>
        let (a2, res) ← a1.mkElimSquash n.c0 n.c1 s'
        .ok (a2, some res)
    else .ok (a, none)
  else if t == tagUnsquashEmpty then
    if _h : n.c0.toNat < e.toNat then do
      let (a1, r) ← unfoldHeadOnceFast env a n.c0
      match r with
      | none => .ok (a1, none)
      | some s' =>
        let (a2, res) ← a1.mkUnsquashEmpty s'
        .ok (a2, some res)
    else .ok (a, none)
  else if t == tagElimW then
    if _h : n.c2.toNat < e.toNat then do
      let (a1, r) ← unfoldHeadOnceFast env a n.c2
      match r with
      | none => .ok (a1, none)
      | some s' =>
        let (a2, res) ← a1.mkElimW n.c0 n.c1 s'
        .ok (a2, some res)
    else .ok (a, none)
  else if t == tagElimWf then
    if _h : n.c2.toNat < e.toNat then do
      let (a1, r) ← unfoldHeadOnceFast env a n.c2
      match r with
      | none => .ok (a1, none)
      | some s' =>
        let (a2, res) ← a1.mkElimWf n.c0 n.c1 s'
        .ok (a2, some res)
    else .ok (a, none)
  else
    .ok (a, none)
termination_by e.toNat

end CoreKernel
