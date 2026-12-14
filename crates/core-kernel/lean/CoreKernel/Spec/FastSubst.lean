import CoreKernel.FastSubst
import CoreKernel.Spec.DeBruijn

/-!
Exact decoding correctness of arena smart constructors, `liftFast`, `substAtFast`,
`subst2Fast`, `subst3Fast`, `substManyFast`, and `mkFinFast`/`mkVecFast`/`mkNthFast`.

Zero `sorry`, zero custom axioms.
-/

namespace CoreKernel.Spec

open CoreKernel.Arena

-- ============================================================================
-- Section 1: Smart constructor decoding specs
-- ============================================================================

theorem pushNode_decode_tag {a a' : Arena} {n : FastNode} {id : NodeId}
    (hwf : a.WF) (h : a.pushNode n = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧ a'.nodeAt id.toNat = n := by
  obtain ⟨hwf', hext, _, hlt, hnode⟩ := pushNode_spec hwf h
  exact ⟨hwf', hext, hlt, hnode⟩

set_option maxHeartbeats 800000 in
/-- Decode a node at `id` directly from `a.nodeAt id = n` and acyclicity. -/
theorem decode_of_nodeAt {a : Arena} (hwf : a.WF) {id : Nat} (hid : id < a.size) :
    let n := a.nodeAt id
    a.decode id = match n.tag.toNat with
      | 0 => .var n.aux.toNat
      | 1 => .const n.aux.toUInt32
      | 2 => .sort n.aux
      | 3 => .pi (a.decode n.c0.toNat) (a.decode n.c1.toNat)
      | 4 => .lam (a.decode n.c0.toNat) (a.decode n.c1.toNat)
      | 5 => .app (a.decode n.c0.toNat) (a.decode n.c1.toNat)
      | 6 => .sigma (a.decode n.c0.toNat) (a.decode n.c1.toNat)
      | 7 => .pair (a.decode n.c0.toNat) (a.decode n.c1.toNat) (a.decode n.c2.toNat) (a.decode n.c3.toNat)
      | 8 => .fst (a.decode n.c0.toNat)
      | 9 => .snd (a.decode n.c0.toNat)
      | 10 => .unit n.aux
      | 11 => .triv n.aux
      | 12 => .empty n.aux
      | 13 => .elimEmpty (a.decode n.c0.toNat) (a.decode n.c1.toNat)
      | 14 => .sum (a.decode n.c0.toNat) (a.decode n.c1.toNat)
      | 15 => .inl (a.decode n.c0.toNat) (a.decode n.c1.toNat) (a.decode n.c2.toNat)
      | 16 => .inr (a.decode n.c0.toNat) (a.decode n.c1.toNat) (a.decode n.c2.toNat)
      | 17 => .case (a.decode n.c0.toNat) (a.decode n.c1.toNat) (a.decode n.c2.toNat) (a.decode n.c3.toNat)
      | 18 => .nat
      | 19 => .zero
      | 20 => .natLit n.aux
      | 21 => .succ (a.decode n.c0.toNat)
      | 22 => .elimNat (a.decode n.c0.toNat) (a.decode n.c1.toNat) (a.decode n.c2.toNat) (a.decode n.c3.toNat)
      | 23 => .id (a.decode n.c0.toNat) (a.decode n.c1.toNat) (a.decode n.c2.toNat)
      | 24 => .refl (a.decode n.c0.toNat) (a.decode n.c1.toNat)
      | 25 => .j (a.decode n.c0.toNat) (a.decode n.c1.toNat) (a.decode n.c2.toNat)
      | 26 => .sEq (a.decode n.c0.toNat) (a.decode n.c1.toNat) (a.decode n.c2.toNat)
      | 27 => .sRefl (a.decode n.c0.toNat) (a.decode n.c1.toNat)
      | 28 => .sEmpty n.aux
      | 29 => .elimSEmpty (a.decode n.c0.toNat) (a.decode n.c1.toNat)
      | 30 => .squash (a.decode n.c0.toNat)
      | 31 => .mkSquash (a.decode n.c0.toNat) (a.decode n.c1.toNat)
      | 32 => .elimSquash (a.decode n.c0.toNat) (a.decode n.c1.toNat) (a.decode n.c2.toNat)
      | 33 => .unsquashEmpty (a.decode n.c0.toNat)
      | 34 => .w (a.decode n.c0.toNat) (a.decode n.c1.toNat)
      | 35 => .sup (a.decode n.c0.toNat) (a.decode n.c1.toNat) (a.decode n.c2.toNat) (a.decode n.c3.toNat)
      | 36 => .elimW (a.decode n.c0.toNat) (a.decode n.c1.toNat) (a.decode n.c2.toNat)
      | 37 => .wf n.aux (a.decode n.c0.toNat) (a.decode n.c1.toNat)
      | 38 => .supf n.aux (a.decode n.c0.toNat) (a.decode n.c1.toNat) (a.decode n.c2.toNat) (a.decode n.c3.toNat)
      | 39 => .elimWf (a.decode n.c0.toNat) (a.decode n.c1.toNat) (a.decode n.c2.toNat)
      | _ => .nat := by
  have ha := hwf.acyclic id hid
  unfold NodeAcyclic at ha
  dsimp only
  conv => lhs; unfold decode
  dsimp only
  generalize htn : (a.nodeAt id).tag.toNat = t
  match t with
  | 0 | 1 | 2 | 10 | 11 | 12 | 18 | 19 | 20 | 28 => rfl
  | 8 | 9 | 21 | 30 | 33 =>
    simp only [ha.1 (by simp [tagArity, htn]), ↓reduceDIte]
  | 3 | 4 | 5 | 6 | 13 | 14 | 24 | 27 | 29 | 31 | 34 | 37 =>
    simp only [ha.1 (by simp [tagArity, htn]), ha.2.1 (by simp [tagArity, htn]), ↓reduceDIte]
  | 15 | 16 | 23 | 25 | 26 | 32 | 36 | 39 =>
    simp only [ha.1 (by simp [tagArity, htn]), ha.2.1 (by simp [tagArity, htn]),
      ha.2.2.1 (by simp [tagArity, htn]), ↓reduceDIte]
  | 7 | 17 | 22 | 35 | 38 =>
    simp only [ha.1 (by simp [tagArity, htn]), ha.2.1 (by simp [tagArity, htn]),
      ha.2.2.1 (by simp [tagArity, htn]), ha.2.2.2 (by simp [tagArity, htn]), ↓reduceDIte]
  | _ + 40 => rfl

macro "mk_spec_0" fn:ident expr:term : command =>
  `(theorem $(Lean.mkIdent (fn.getId.appendAfter "_spec"))
      {a a' : Arena} {id : NodeId} (hwf : a.WF) (h : $fn a = .ok (a', id)) :
      a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧ a'.decode id.toNat = $expr := by
    obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
    refine ⟨hwf', hext, hlt, ?_⟩
    rw [decode_of_nodeAt hwf' hlt, hnode]; rfl)

theorem mkVar_spec {a a' : Arena} {i : Nat} {id : NodeId}
    (hwf : a.WF) (h : a.mkVar i = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧ a'.decode id.toNat = .var i := by
  unfold mkVar at h
  by_cases hge : i ≥ UInt64.size
  · simp [hge] at h
  · simp only [hge, ↓reduceIte] at h
    obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
    refine ⟨hwf', hext, hlt, ?_⟩
    rw [decode_of_nodeAt hwf' hlt, hnode]
    change Expr.var i.toUInt64.toNat = Expr.var i
    congr 1
    exact UInt64.toNat_ofNat_of_lt' (by omega)

theorem mkConst_spec {a a' : Arena} {c : UInt32} {id : NodeId}
    (hwf : a.WF) (h : a.mkConst c = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧ a'.decode id.toNat = .const c := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  change Expr.const c.toUInt64.toUInt32 = Expr.const c
  congr 1
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64]
  exact Nat.mod_eq_of_lt c.toNat_lt

theorem mkSort_spec {a a' : Arena} {l : Level} {id : NodeId}
    (hwf : a.WF) (h : a.mkSort l = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧ a'.decode id.toNat = .sort l := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩; rw [decode_of_nodeAt hwf' hlt, hnode]; rfl

theorem mkUnit_spec {a a' : Arena} {l : Level} {id : NodeId}
    (hwf : a.WF) (h : a.mkUnit l = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧ a'.decode id.toNat = .unit l := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩; rw [decode_of_nodeAt hwf' hlt, hnode]; rfl

theorem mkTriv_spec {a a' : Arena} {l : Level} {id : NodeId}
    (hwf : a.WF) (h : a.mkTriv l = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧ a'.decode id.toNat = .triv l := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩; rw [decode_of_nodeAt hwf' hlt, hnode]; rfl

theorem mkEmpty_spec {a a' : Arena} {l : Level} {id : NodeId}
    (hwf : a.WF) (h : a.mkEmpty l = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧ a'.decode id.toNat = .empty l := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩; rw [decode_of_nodeAt hwf' hlt, hnode]; rfl

theorem mkSEmpty_spec {a a' : Arena} {l : Level} {id : NodeId}
    (hwf : a.WF) (h : a.mkSEmpty l = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧ a'.decode id.toNat = .sEmpty l := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩; rw [decode_of_nodeAt hwf' hlt, hnode]; rfl

theorem mkNat_spec {a a' : Arena} {id : NodeId}
    (hwf : a.WF) (h : a.mkNat = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧ a'.decode id.toNat = .nat := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩; rw [decode_of_nodeAt hwf' hlt, hnode]; rfl

theorem mkZero_spec {a a' : Arena} {id : NodeId}
    (hwf : a.WF) (h : a.mkZero = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧ a'.decode id.toNat = .zero := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩; rw [decode_of_nodeAt hwf' hlt, hnode]; rfl

theorem mkNatLit_spec {a a' : Arena} {n : UInt64} {id : NodeId}
    (hwf : a.WF) (h : a.mkNatLit n = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧ a'.decode id.toNat = .natLit n := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩; rw [decode_of_nodeAt hwf' hlt, hnode]; rfl

theorem mkPi_spec {a a' : Arena} {c0 c1 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size)
    (h : a.mkPi c0 c1 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .pi (a.decode c0.toNat) (a.decode c1.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagPi, decode_extends hext _ h0, decode_extends hext _ h1]; rfl

theorem mkLam_spec {a a' : Arena} {c0 c1 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size)
    (h : a.mkLam c0 c1 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .lam (a.decode c0.toNat) (a.decode c1.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagLam, decode_extends hext _ h0, decode_extends hext _ h1]; rfl

theorem mkApp_spec {a a' : Arena} {c0 c1 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size)
    (h : a.mkApp c0 c1 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .app (a.decode c0.toNat) (a.decode c1.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagApp, decode_extends hext _ h0, decode_extends hext _ h1]; rfl

theorem mkSigma_spec {a a' : Arena} {c0 c1 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size)
    (h : a.mkSigma c0 c1 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .sigma (a.decode c0.toNat) (a.decode c1.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagSigma, decode_extends hext _ h0, decode_extends hext _ h1]; rfl

theorem mkFst_spec {a a' : Arena} {c0 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h : a.mkFst c0 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧ a'.decode id.toNat = .fst (a.decode c0.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagFst, decode_extends hext _ h0]; rfl

theorem mkSnd_spec {a a' : Arena} {c0 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h : a.mkSnd c0 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧ a'.decode id.toNat = .snd (a.decode c0.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagSnd, decode_extends hext _ h0]; rfl

theorem mkElimEmpty_spec {a a' : Arena} {c0 c1 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size)
    (h : a.mkElimEmpty c0 c1 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .elimEmpty (a.decode c0.toNat) (a.decode c1.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagElimEmpty, decode_extends hext _ h0, decode_extends hext _ h1]; rfl

theorem mkSum_spec {a a' : Arena} {c0 c1 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size)
    (h : a.mkSum c0 c1 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .sum (a.decode c0.toNat) (a.decode c1.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagSum, decode_extends hext _ h0, decode_extends hext _ h1]; rfl

theorem mkInl_spec {a a' : Arena} {c0 c1 c2 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size) (h2 : c2.toNat < a.size)
    (h : a.mkInl c0 c1 c2 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .inl (a.decode c0.toNat) (a.decode c1.toNat) (a.decode c2.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagInl, decode_extends hext _ h0, decode_extends hext _ h1, decode_extends hext _ h2]; rfl

theorem mkInr_spec {a a' : Arena} {c0 c1 c2 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size) (h2 : c2.toNat < a.size)
    (h : a.mkInr c0 c1 c2 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .inr (a.decode c0.toNat) (a.decode c1.toNat) (a.decode c2.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagInr, decode_extends hext _ h0, decode_extends hext _ h1, decode_extends hext _ h2]; rfl

theorem mkCase_spec {a a' : Arena} {c0 c1 c2 c3 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size)
    (h2 : c2.toNat < a.size) (h3 : c3.toNat < a.size)
    (h : a.mkCase c0 c1 c2 c3 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .case (a.decode c0.toNat) (a.decode c1.toNat) (a.decode c2.toNat) (a.decode c3.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagCase, decode_extends hext _ h0, decode_extends hext _ h1,
    decode_extends hext _ h2, decode_extends hext _ h3]; rfl

theorem mkSucc_spec {a a' : Arena} {c0 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h : a.mkSucc c0 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧ a'.decode id.toNat = .succ (a.decode c0.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagSucc, decode_extends hext _ h0]; rfl

theorem mkElimNat_spec {a a' : Arena} {c0 c1 c2 c3 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size)
    (h2 : c2.toNat < a.size) (h3 : c3.toNat < a.size)
    (h : a.mkElimNat c0 c1 c2 c3 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .elimNat (a.decode c0.toNat) (a.decode c1.toNat) (a.decode c2.toNat) (a.decode c3.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagElimNat, decode_extends hext _ h0, decode_extends hext _ h1,
    decode_extends hext _ h2, decode_extends hext _ h3]; rfl

theorem mkId_spec {a a' : Arena} {c0 c1 c2 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size) (h2 : c2.toNat < a.size)
    (h : a.mkId c0 c1 c2 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .id (a.decode c0.toNat) (a.decode c1.toNat) (a.decode c2.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagId, decode_extends hext _ h0, decode_extends hext _ h1, decode_extends hext _ h2]; rfl

theorem mkRefl_spec {a a' : Arena} {c0 c1 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size)
    (h : a.mkRefl c0 c1 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .refl (a.decode c0.toNat) (a.decode c1.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagRefl, decode_extends hext _ h0, decode_extends hext _ h1]; rfl

theorem mkJ_spec {a a' : Arena} {c0 c1 c2 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size) (h2 : c2.toNat < a.size)
    (h : a.mkJ c0 c1 c2 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .j (a.decode c0.toNat) (a.decode c1.toNat) (a.decode c2.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagJ, decode_extends hext _ h0, decode_extends hext _ h1, decode_extends hext _ h2]; rfl

theorem mkSEq_spec {a a' : Arena} {c0 c1 c2 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size) (h2 : c2.toNat < a.size)
    (h : a.mkSEq c0 c1 c2 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .sEq (a.decode c0.toNat) (a.decode c1.toNat) (a.decode c2.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagSEq, decode_extends hext _ h0, decode_extends hext _ h1, decode_extends hext _ h2]; rfl

theorem mkSRefl_spec {a a' : Arena} {c0 c1 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size)
    (h : a.mkSRefl c0 c1 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .sRefl (a.decode c0.toNat) (a.decode c1.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagSRefl, decode_extends hext _ h0, decode_extends hext _ h1]; rfl

theorem mkElimSEmpty_spec {a a' : Arena} {c0 c1 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size)
    (h : a.mkElimSEmpty c0 c1 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .elimSEmpty (a.decode c0.toNat) (a.decode c1.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagElimSEmpty, decode_extends hext _ h0, decode_extends hext _ h1]; rfl

theorem mkSquash_spec {a a' : Arena} {c0 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h : a.mkSquash c0 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧ a'.decode id.toNat = .squash (a.decode c0.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagSquash, decode_extends hext _ h0]; rfl

theorem mkMkSquash_spec {a a' : Arena} {c0 c1 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size)
    (h : a.mkMkSquash c0 c1 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .mkSquash (a.decode c0.toNat) (a.decode c1.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagMkSquash, decode_extends hext _ h0, decode_extends hext _ h1]; rfl

theorem mkElimSquash_spec {a a' : Arena} {c0 c1 c2 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size) (h2 : c2.toNat < a.size)
    (h : a.mkElimSquash c0 c1 c2 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .elimSquash (a.decode c0.toNat) (a.decode c1.toNat) (a.decode c2.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagElimSquash, decode_extends hext _ h0, decode_extends hext _ h1, decode_extends hext _ h2]; rfl

theorem mkUnsquashEmpty_spec {a a' : Arena} {c0 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h : a.mkUnsquashEmpty c0 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧ a'.decode id.toNat = .unsquashEmpty (a.decode c0.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagUnsquashEmpty, decode_extends hext _ h0]; rfl

theorem mkW_spec {a a' : Arena} {c0 c1 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size)
    (h : a.mkW c0 c1 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .w (a.decode c0.toNat) (a.decode c1.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagW, decode_extends hext _ h0, decode_extends hext _ h1]; rfl

theorem mkSup_spec {a a' : Arena} {c0 c1 c2 c3 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size)
    (h2 : c2.toNat < a.size) (h3 : c3.toNat < a.size)
    (h : a.mkSup c0 c1 c2 c3 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .sup (a.decode c0.toNat) (a.decode c1.toNat) (a.decode c2.toNat) (a.decode c3.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagSup, decode_extends hext _ h0, decode_extends hext _ h1,
    decode_extends hext _ h2, decode_extends hext _ h3]; rfl

theorem mkElimW_spec {a a' : Arena} {c0 c1 c2 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size) (h2 : c2.toNat < a.size)
    (h : a.mkElimW c0 c1 c2 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .elimW (a.decode c0.toNat) (a.decode c1.toNat) (a.decode c2.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagElimW, decode_extends hext _ h0, decode_extends hext _ h1, decode_extends hext _ h2]; rfl

theorem mkWf_spec {a a' : Arena} {l : Level} {c0 c1 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size)
    (h : a.mkWf l c0 c1 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .wf l (a.decode c0.toNat) (a.decode c1.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagWf, decode_extends hext _ h0, decode_extends hext _ h1]; rfl

theorem mkSupf_spec {a a' : Arena} {l : Level} {c0 c1 c2 c3 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size)
    (h2 : c2.toNat < a.size) (h3 : c3.toNat < a.size)
    (h : a.mkSupf l c0 c1 c2 c3 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .supf l (a.decode c0.toNat) (a.decode c1.toNat) (a.decode c2.toNat) (a.decode c3.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagSupf, decode_extends hext _ h0, decode_extends hext _ h1,
    decode_extends hext _ h2, decode_extends hext _ h3]; rfl

theorem mkElimWf_spec {a a' : Arena} {c0 c1 c2 id : NodeId}
    (hwf : a.WF) (h0 : c0.toNat < a.size) (h1 : c1.toNat < a.size) (h2 : c2.toNat < a.size)
    (h : a.mkElimWf c0 c1 c2 = .ok (a', id)) :
    a'.WF ∧ a.Extends a' ∧ id.toNat < a'.size ∧
    a'.decode id.toNat = .elimWf (a.decode c0.toNat) (a.decode c1.toNat) (a.decode c2.toNat) := by
  obtain ⟨hwf', hext, hlt, hnode⟩ := pushNode_decode_tag hwf h
  refine ⟨hwf', hext, hlt, ?_⟩
  rw [decode_of_nodeAt hwf' hlt, hnode]
  simp only [tagElimWf, decode_extends hext _ h0, decode_extends hext _ h1, decode_extends hext _ h2]; rfl

-- ============================================================================
-- Section 2: Uniform child-rebuild helper
-- ============================================================================

/-- Pure child-mapper helper on `FastNode`: given `a.nodeAt id = n`, `a'.nodeAt res = { n with ... }`,
    and decoded child relations for a uniform tree map `f : Expr → Nat → Expr` (like `lift`, `substAt`,
    `substManyExpr`), conclude `a'.decode res = f (a.decode id) d`. -/
private theorem rebuild_node_eq {a a1 a' : Arena} {id res c0' c1' c2' c3' : NodeId}
    (hwf1 : a1.WF) (hext01 : a.Extends a1) (hid : id.toNat < a.size)
    (hreb : rebuildIfChanged a1 id (a.nodeAt id.toNat) c0' c1' c2' c3' = .ok (a', res)) :
    a'.WF ∧ a1.Extends a' ∧ res.toNat < a'.size ∧
    a'.nodeAt res.toNat = { a.nodeAt id.toNat with c0 := c0', c1 := c1', c2 := c2', c3 := c3' } := by
  unfold rebuildIfChanged at hreb
  by_cases hsame : (c0' == (a.nodeAt id.toNat).c0 && c1' == (a.nodeAt id.toNat).c1 &&
                    c2' == (a.nodeAt id.toNat).c2 && c3' == (a.nodeAt id.toNat).c3) = true
  · simp only [hsame, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hreb
    rcases hreb with ⟨rfl, rfl⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hsame
    rcases hsame with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    refine ⟨hwf1, Extends.refl a1, Nat.lt_of_lt_of_le hid hext01.sizeLe, ?_⟩
    rw [hext01.nodeEq id.toNat hid, h0, h1, h2, h3]
  · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at hreb
    exact pushNode_decode_tag hwf1 hreb

/-- Map children of an `Expr` according to `tagBinders` (for `tag ≠ tagVar`). -/
private def mapChildrenEq (f : Expr → Nat → Expr) : Prop :=
  (∀ (d : Nat) (c : UInt32), f (.const c) d = .const c) ∧
  (∀ (d : Nat) (l : Level), f (.sort l) d = .sort l) ∧
  (∀ (d : Nat) (l : Level), f (.unit l) d = .unit l) ∧
  (∀ (d : Nat) (l : Level), f (.triv l) d = .triv l) ∧
  (∀ (d : Nat) (l : Level), f (.empty l) d = .empty l) ∧
  (∀ (d : Nat), f .nat d = .nat) ∧
  (∀ (d : Nat), f .zero d = .zero) ∧
  (∀ (d : Nat) (n : UInt64), f (.natLit n) d = .natLit n) ∧
  (∀ (d : Nat) (l : Level), f (.sEmpty l) d = .sEmpty l) ∧
  (∀ d a b, f (.pi a b) d = .pi (f a d) (f b (d + 1))) ∧
  (∀ d a b, f (.lam a b) d = .lam (f a d) (f b (d + 1))) ∧
  (∀ d a b, f (.app a b) d = .app (f a d) (f b d)) ∧
  (∀ d a b, f (.sigma a b) d = .sigma (f a d) (f b (d + 1))) ∧
  (∀ d a b c e, f (.pair a b c e) d = .pair (f a d) (f b (d + 1)) (f c d) (f e d)) ∧
  (∀ d a, f (.fst a) d = .fst (f a d)) ∧
  (∀ d a, f (.snd a) d = .snd (f a d)) ∧
  (∀ d a b, f (.elimEmpty a b) d = .elimEmpty (f a (d + 1)) (f b d)) ∧
  (∀ d a b, f (.sum a b) d = .sum (f a d) (f b d)) ∧
  (∀ d a b c, f (.inl a b c) d = .inl (f a d) (f b d) (f c d)) ∧
  (∀ d a b c, f (.inr a b c) d = .inr (f a d) (f b d) (f c d)) ∧
  (∀ d a b c e, f (.case a b c e) d = .case (f a (d + 1)) (f b (d + 1)) (f c (d + 1)) (f e d)) ∧
  (∀ d a, f (.succ a) d = .succ (f a d)) ∧
  (∀ d a b c e, f (.elimNat a b c e) d = .elimNat (f a (d + 1)) (f b d) (f c (d + 2)) (f e d)) ∧
  (∀ d a b c, f (.id a b c) d = .id (f a d) (f b d) (f c d)) ∧
  (∀ d a b, f (.refl a b) d = .refl (f a d) (f b d)) ∧
  (∀ d a b c, f (.j a b c) d = .j (f a (d + 2)) (f b d) (f c d)) ∧
  (∀ d a b c, f (.sEq a b c) d = .sEq (f a d) (f b d) (f c d)) ∧
  (∀ d a b, f (.sRefl a b) d = .sRefl (f a d) (f b d)) ∧
  (∀ d a b, f (.elimSEmpty a b) d = .elimSEmpty (f a (d + 1)) (f b d)) ∧
  (∀ d a, f (.squash a) d = .squash (f a d)) ∧
  (∀ d a b, f (.mkSquash a b) d = .mkSquash (f a d) (f b d)) ∧
  (∀ d a b c, f (.elimSquash a b c) d = .elimSquash (f a (d + 1)) (f b (d + 1)) (f c d)) ∧
  (∀ d a, f (.unsquashEmpty a) d = .unsquashEmpty (f a d)) ∧
  (∀ d a b, f (.w a b) d = .w (f a d) (f b (d + 1))) ∧
  (∀ d a b c e, f (.sup a b c e) d = .sup (f a d) (f b (d + 1)) (f c d) (f e d)) ∧
  (∀ d a b c, f (.elimW a b c) d = .elimW (f a (d + 1)) (f b (d + 3)) (f c d)) ∧
  (∀ d l a b, f (.wf l a b) d = .wf l (f a d) (f b (d + 1))) ∧
  (∀ d l a b c e, f (.supf l a b c e) d = .supf l (f a d) (f b (d + 1)) (f c d) (f e d)) ∧
  (∀ d a b c, f (.elimWf a b c) d = .elimWf (f a (d + 1)) (f b (d + 3)) (f c d))

set_option maxHeartbeats 800000 in
private theorem decode_rebuild_map {f : Expr → Nat → Expr} (hf : mapChildrenEq f)
    {a a' : Arena} (hwf : a.WF) (hwf' : a'.WF) {id res c0' c1' c2' c3' : NodeId} {d : Nat}
    (hid : id.toNat < a.size) (hres : res.toNat < a'.size)
    (hneVar : (a.nodeAt id.toNat).tag ≠ tagVar)
    (hnode : a'.nodeAt res.toNat = { a.nodeAt id.toNat with c0 := c0', c1 := c1', c2 := c2', c3 := c3' })
    (hc0 : tagArity (a.nodeAt id.toNat).tag > 0 →
      a'.decode c0'.toNat = f (a.decode (a.nodeAt id.toNat).c0.toNat) (d + (tagBinders (a.nodeAt id.toNat).tag).1))
    (hc1 : tagArity (a.nodeAt id.toNat).tag > 1 →
      a'.decode c1'.toNat = f (a.decode (a.nodeAt id.toNat).c1.toNat) (d + (tagBinders (a.nodeAt id.toNat).tag).2.1))
    (hc2 : tagArity (a.nodeAt id.toNat).tag > 2 →
      a'.decode c2'.toNat = f (a.decode (a.nodeAt id.toNat).c2.toNat) (d + (tagBinders (a.nodeAt id.toNat).tag).2.2.1))
    (hc3 : tagArity (a.nodeAt id.toNat).tag > 3 →
      a'.decode c3'.toNat = f (a.decode (a.nodeAt id.toNat).c3.toNat) (d + (tagBinders (a.nodeAt id.toNat).tag).2.2.2)) :
    a'.decode res.toNat = f (a.decode id.toNat) d := by
  rw [decode_of_nodeAt hwf' hres, decode_of_nodeAt hwf hid, hnode]
  dsimp only
  split
  · rename_i htn; exact absurd (UInt8.toNat_inj.mp htn) hneVar
  all_goals (
    rename_i htn
    try (
      have h0 := hc0 (by simp [tagArity, htn])
      simp only [tagBinders, htn, Nat.add_zero] at h0
      rw [h0])
    try (
      have h1 := hc1 (by simp [tagArity, htn])
      simp only [tagBinders, htn, Nat.add_zero] at h1
      rw [h1])
    try (
      have h2 := hc2 (by simp [tagArity, htn])
      simp only [tagBinders, htn, Nat.add_zero] at h2
      rw [h2])
    try (
      have h3 := hc3 (by simp [tagArity, htn])
      simp only [tagBinders, htn, Nat.add_zero] at h3
      rw [h3])
    rcases hf with ⟨h_const, h_sort, h_unit, h_triv, h_empty, h_nat, h_zero, h_natLit, h_sEmpty,
      h_pi, h_lam, h_app, h_sigma, h_pair, h_fst, h_snd, h_elimEmpty, h_sum, h_inl, h_inr, h_case,
      h_succ, h_elimNat, h_id, h_refl, h_j, h_sEq, h_sRefl, h_elimSEmpty, h_squash, h_mkSquash,
      h_elimSquash, h_unsquashEmpty, h_w, h_sup, h_elimW, h_wf, h_supf, h_elimWf⟩
    first
    | exact (h_const ..).symm | exact (h_sort ..).symm | exact (h_unit ..).symm
    | exact (h_triv ..).symm | exact (h_empty ..).symm | exact (h_nat ..).symm
    | exact (h_zero ..).symm | exact (h_natLit ..).symm | exact (h_sEmpty ..).symm
    | exact (h_pi ..).symm | exact (h_lam ..).symm | exact (h_app ..).symm
    | exact (h_sigma ..).symm | exact (h_pair ..).symm | exact (h_fst ..).symm
    | exact (h_snd ..).symm | exact (h_elimEmpty ..).symm | exact (h_sum ..).symm
    | exact (h_inl ..).symm | exact (h_inr ..).symm | exact (h_case ..).symm
    | exact (h_succ ..).symm | exact (h_elimNat ..).symm | exact (h_id ..).symm
    | exact (h_refl ..).symm | exact (h_j ..).symm | exact (h_sEq ..).symm
    | exact (h_sRefl ..).symm | exact (h_elimSEmpty ..).symm | exact (h_squash ..).symm
    | exact (h_mkSquash ..).symm | exact (h_elimSquash ..).symm | exact (h_unsquashEmpty ..).symm
    | exact (h_w ..).symm | exact (h_sup ..).symm | exact (h_elimW ..).symm
    | exact (h_wf ..).symm | exact (h_supf ..).symm | exact (h_elimWf ..).symm)

-- ============================================================================
-- Section 3: `liftFast` exact decoding correctness
-- ============================================================================

private theorem mapChildrenEq_lift (by_ : Nat) : mapChildrenEq (fun e c => lift e by_ c) := by
  by_cases h0 : by_ = 0
  · subst h0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intros <;> simp [lift_zero]
  · have hne : (by_ == 0) = false := by simp [h0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intros <;> simp [lift, hne]

private def LiftMemoInv (a : Arena) (by_ : Nat) (memo : Std.HashMap (UInt32 × Nat) UInt32) : Prop :=
  ∀ (k : UInt32 × Nat) (res : UInt32), memo[k]? = some res →
    k.1.toNat < a.size ∧ res.toNat < a.size ∧
    a.decode res.toNat = lift (a.decode k.1.toNat) by_ k.2

private theorem liftMemoInv_extends {a a' : Arena} {by_ : Nat} {memo : Std.HashMap (UInt32 × Nat) UInt32}
    (hext : a.Extends a') (hinv : LiftMemoInv a by_ memo) : LiftMemoInv a' by_ memo := by
  intro k res hget
  obtain ⟨hk, hr, hdec⟩ := hinv k res hget
  exact ⟨Nat.lt_of_lt_of_le hk hext.sizeLe, Nat.lt_of_lt_of_le hr hext.sizeLe, by
    rw [decode_extends hext _ hr, decode_extends hext _ hk]; exact hdec⟩

private theorem liftMemoInv_insert {a : Arena} {by_ : Nat} {memo : Std.HashMap (UInt32 × Nat) UInt32}
    (hinv : LiftMemoInv a by_ memo) {id res : NodeId} {c : Nat}
    (hid : id.toNat < a.size) (hres : res.toNat < a.size)
    (hdec : a.decode res.toNat = lift (a.decode id.toNat) by_ c) :
    LiftMemoInv a by_ (memo.insert (id, c) res) := by
  intro k r hget
  rw [Std.HashMap.getElem?_insert] at hget
  by_cases hbeq : ((id, c) == k) = true
  · simp only [hbeq, ↓reduceIte, Option.some.injEq] at hget
    have hk : (id, c) = k := beq_iff_eq.mp hbeq
    subst hk; subst hget; exact ⟨hid, hres, hdec⟩
  · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hget
    exact hinv k r hget

theorem liftFastAux_spec :
    ∀ (id : NodeId) (a : Arena) (by_ cutoff : Nat)
      (memo : Std.HashMap (UInt32 × Nat) UInt32) (a' : Arena) (res : NodeId)
      (memo' : Std.HashMap (UInt32 × Nat) UInt32),
      a.WF → id.toNat < a.size → LiftMemoInv a by_ memo →
      liftFastAux a id by_ cutoff memo = .ok (a', res, memo') →
      a'.WF ∧ a.Extends a' ∧ res.toNat < a'.size ∧ LiftMemoInv a' by_ memo' ∧
      a'.decode res.toNat = lift (a.decode id.toNat) by_ cutoff := by
  intro id
  induction hnat : id.toNat using Nat.strongRecOn generalizing id with
  | ind k ih =>
    intro a by_ cutoff memo a' res memo' hwf hid hinv h
    subst hnat
    unfold liftFastAux at h
    by_cases h0 : (by_ == 0) = true
    · simp only [h0, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have hb0 : by_ = 0 := beq_iff_eq.mp h0
      subst hb0
      exact ⟨hwf, Extends.refl a, hid, hinv, (lift_zero _ _).symm⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hsc : (a.looseAt id.toNat != looseUnknown && decide ((a.looseAt id.toNat).toNat ≤ cutoff)) = true
      · simp only [hsc, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hsc
        have hlb := hwf.looseValid id.toNat hid hsc.1
        exact ⟨hwf, Extends.refl a, hid, hinv, (lift_noop _ by_ cutoff (Nat.le_trans hlb hsc.2)).symm⟩
      · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h
        cases hm : memo[(id, cutoff)]? with
        | some r =>
          rw [hm] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          obtain ⟨_, hr, hdec⟩ := hinv (id, cutoff) r hm
          exact ⟨hwf, Extends.refl a, hr, hinv, hdec⟩
        | none =>
          rw [hm] at h; dsimp only at h
          by_cases htv : ((a.nodeAt id.toNat).tag == tagVar) = true
          · simp only [htv, ↓reduceIte] at h
            have htag : (a.nodeAt id.toNat).tag = tagVar := beq_iff_eq.mp htv
            have hdecId : a.decode id.toNat = .var (a.nodeAt id.toNat).aux.toNat := by
              rw [decode_of_nodeAt hwf hid, htag]; rfl
            by_cases hge : (a.nodeAt id.toNat).aux.toNat ≥ cutoff
            · simp only [hge, ↓reduceIte] at h
              cases hmv : a.mkVar ((a.nodeAt id.toNat).aux.toNat + by_) with
              | error e => rw [hmv] at h; cases h
              | ok p =>
                rcases p with ⟨a1, r1⟩
                rw [hmv] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                obtain ⟨hwf1, hext1, hr1, hdec1⟩ := mkVar_spec hwf hmv
                have hGoal : a1.decode r1.toNat = lift (a.decode id.toNat) by_ cutoff := by
                  rw [hdec1, hdecId, lift_var]; simp only [hge, ↓reduceIte]
                exact ⟨hwf1, hext1, hr1,
                  liftMemoInv_insert (liftMemoInv_extends hext1 hinv)
                    (Nat.lt_of_lt_of_le hid hext1.sizeLe) hr1
                    (by rw [decode_extends hext1 _ hid]; exact hGoal), hGoal⟩
            · simp only [hge, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              have hGoal : a.decode id.toNat = lift (a.decode id.toNat) by_ cutoff := by
                rw [hdecId, lift_var]; simp only [hge, ↓reduceIte]
              exact ⟨hwf, Extends.refl a, hid, liftMemoInv_insert hinv hid hid hGoal, hGoal⟩
          · simp only [htv, Bool.false_eq_true, ↓reduceIte] at h
            have hneVar : (a.nodeAt id.toNat).tag ≠ tagVar := by
              intro hc; rw [hc] at htv; simp at htv
            have ha := hwf.acyclic id.toNat hid
            unfold NodeAcyclic at ha
            by_cases har0 : (tagArity (a.nodeAt id.toNat).tag == 0) = true
            · simp only [har0, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              have harEq : tagArity (a.nodeAt id.toNat).tag = 0 := beq_iff_eq.mp har0
              have hGoal : a.decode id.toNat = lift (a.decode id.toNat) by_ cutoff :=
                decode_rebuild_map (mapChildrenEq_lift by_) hwf hwf hid hid hneVar
                  rfl (by omega) (by omega) (by omega) (by omega)
              exact ⟨hwf, Extends.refl a, hid, liftMemoInv_insert hinv hid hid hGoal, hGoal⟩
            · simp only [har0, Bool.false_eq_true, ↓reduceIte] at h
              have harPos0 : tagArity (a.nodeAt id.toNat).tag > 0 := by
                have : tagArity (a.nodeAt id.toNat).tag ≠ 0 := fun hc => by rw [hc] at har0; simp at har0
                omega
              have h0lt : (a.nodeAt id.toNat).c0.toNat < id.toNat := ha.1 harPos0
              simp only [h0lt, ↓reduceDIte] at h
              cases hr0 : liftFastAux a (a.nodeAt id.toNat).c0 by_ (cutoff + (tagBinders (a.nodeAt id.toNat).tag).1) memo with
              | error e => rw [hr0] at h; cases h
              | ok p0 =>
                rcases p0 with ⟨a1, c0', m1⟩
                rw [hr0] at h; dsimp only at h
                obtain ⟨hwf1, hext1, hc0lt, hm1, hd0⟩ := ih _ h0lt _ rfl a by_ _ memo a1 c0' m1
                  hwf (Nat.lt_trans h0lt hid) hinv hr0
                by_cases har1 : (tagArity (a.nodeAt id.toNat).tag == 1) = true
                · simp only [har1, ↓reduceIte] at h
                  have harEq : tagArity (a.nodeAt id.toNat).tag = 1 := beq_iff_eq.mp har1
                  cases hrb : rebuildIfChanged a1 id (a.nodeAt id.toNat) c0' (a.nodeAt id.toNat).c1
                      (a.nodeAt id.toNat).c2 (a.nodeAt id.toNat).c3 with
                  | error e => rw [hrb] at h; cases h
                  | ok pr =>
                    rcases pr with ⟨a2, r2⟩
                    rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl⟩
                    obtain ⟨hwf2, hext2, hr2lt, hnode2⟩ := rebuild_node_eq hwf1 hext1 hid hrb
                    have hext02 := hext1.trans hext2
                    have hGoal : a2.decode r2.toNat = lift (a.decode id.toNat) by_ cutoff :=
                      decode_rebuild_map (mapChildrenEq_lift by_) hwf hwf2 hid hr2lt hneVar hnode2
                        (fun _ => by rw [decode_extends hext2 _ hc0lt]; exact hd0)
                        (by omega) (by omega) (by omega)
                    exact ⟨hwf2, hext02, hr2lt,
                      liftMemoInv_insert (liftMemoInv_extends hext2 hm1)
                        (Nat.lt_of_lt_of_le hid hext02.sizeLe) hr2lt
                        (by rw [decode_extends hext02 _ hid]; exact hGoal), hGoal⟩
                · simp only [har1, Bool.false_eq_true, ↓reduceIte] at h
                  have harPos1 : tagArity (a.nodeAt id.toNat).tag > 1 := by
                    have : tagArity (a.nodeAt id.toNat).tag ≠ 1 := fun hc => by rw [hc] at har1; simp at har1
                    omega
                  have h1lt : (a.nodeAt id.toNat).c1.toNat < id.toNat := ha.2.1 harPos1
                  simp only [h1lt, ↓reduceDIte] at h
                  cases hr1 : liftFastAux a1 (a.nodeAt id.toNat).c1 by_ (cutoff + (tagBinders (a.nodeAt id.toNat).tag).2.1) m1 with
                  | error e => rw [hr1] at h; cases h
                  | ok p1 =>
                    rcases p1 with ⟨a2, c1', m2⟩
                    rw [hr1] at h; dsimp only at h
                    obtain ⟨hwf2, hext2, hc1lt, hm2, hd1⟩ := ih _ h1lt _ rfl a1 by_ _ m1 a2 c1' m2
                      hwf1 (Nat.lt_of_lt_of_le (Nat.lt_trans h1lt hid) hext1.sizeLe) hm1 hr1
                    have hext02 := hext1.trans hext2
                    rw [decode_extends hext1 _ (Nat.lt_trans h1lt hid)] at hd1
                    by_cases har2 : (tagArity (a.nodeAt id.toNat).tag == 2) = true
                    · simp only [har2, ↓reduceIte] at h
                      have harEq : tagArity (a.nodeAt id.toNat).tag = 2 := beq_iff_eq.mp har2
                      cases hrb : rebuildIfChanged a2 id (a.nodeAt id.toNat) c0' c1'
                          (a.nodeAt id.toNat).c2 (a.nodeAt id.toNat).c3 with
                      | error e => rw [hrb] at h; cases h
                      | ok pr =>
                        rcases pr with ⟨a3, r3⟩
                        rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl, rfl⟩
                        obtain ⟨hwf3, hext3, hr3lt, hnode3⟩ := rebuild_node_eq hwf2 hext02 hid hrb
                        have hext03 := hext02.trans hext3
                        have hGoal : a3.decode r3.toNat = lift (a.decode id.toNat) by_ cutoff :=
                          decode_rebuild_map (mapChildrenEq_lift by_) hwf hwf3 hid hr3lt hneVar hnode3
                            (fun _ => by rw [decode_extends (hext2.trans hext3) _ hc0lt]; exact hd0)
                            (fun _ => by rw [decode_extends hext3 _ hc1lt]; exact hd1)
                            (by omega) (by omega)
                        exact ⟨hwf3, hext03, hr3lt,
                          liftMemoInv_insert (liftMemoInv_extends hext3 hm2)
                            (Nat.lt_of_lt_of_le hid hext03.sizeLe) hr3lt
                            (by rw [decode_extends hext03 _ hid]; exact hGoal), hGoal⟩
                    · simp only [har2, Bool.false_eq_true, ↓reduceIte] at h
                      have harPos2 : tagArity (a.nodeAt id.toNat).tag > 2 := by
                        have : tagArity (a.nodeAt id.toNat).tag ≠ 2 := fun hc => by rw [hc] at har2; simp at har2
                        omega
                      have h2lt : (a.nodeAt id.toNat).c2.toNat < id.toNat := ha.2.2.1 harPos2
                      simp only [h2lt, ↓reduceDIte] at h
                      cases hr2 : liftFastAux a2 (a.nodeAt id.toNat).c2 by_ (cutoff + (tagBinders (a.nodeAt id.toNat).tag).2.2.1) m2 with
                      | error e => rw [hr2] at h; cases h
                      | ok p2 =>
                        rcases p2 with ⟨a3, c2', m3⟩
                        rw [hr2] at h; dsimp only at h
                        obtain ⟨hwf3, hext3, hc2lt, hm3, hd2⟩ := ih _ h2lt _ rfl a2 by_ _ m2 a3 c2' m3
                          hwf2 (Nat.lt_of_lt_of_le (Nat.lt_trans h2lt hid) hext02.sizeLe) hm2 hr2
                        have hext03 := hext02.trans hext3
                        rw [decode_extends hext02 _ (Nat.lt_trans h2lt hid)] at hd2
                        by_cases har3 : (tagArity (a.nodeAt id.toNat).tag == 3) = true
                        · simp only [har3, ↓reduceIte] at h
                          have harEq : tagArity (a.nodeAt id.toNat).tag = 3 := beq_iff_eq.mp har3
                          cases hrb : rebuildIfChanged a3 id (a.nodeAt id.toNat) c0' c1' c2'
                              (a.nodeAt id.toNat).c3 with
                          | error e => rw [hrb] at h; cases h
                          | ok pr =>
                            rcases pr with ⟨a4, r4⟩
                            rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, rfl, rfl⟩
                            obtain ⟨hwf4, hext4, hr4lt, hnode4⟩ := rebuild_node_eq hwf3 hext03 hid hrb
                            have hext04 := hext03.trans hext4
                            have hGoal : a4.decode r4.toNat = lift (a.decode id.toNat) by_ cutoff :=
                              decode_rebuild_map (mapChildrenEq_lift by_) hwf hwf4 hid hr4lt hneVar hnode4
                                (fun _ => by rw [decode_extends (hext2.trans (hext3.trans hext4)) _ hc0lt]; exact hd0)
                                (fun _ => by rw [decode_extends (hext3.trans hext4) _ hc1lt]; exact hd1)
                                (fun _ => by rw [decode_extends hext4 _ hc2lt]; exact hd2)
                                (by omega)
                            exact ⟨hwf4, hext04, hr4lt,
                              liftMemoInv_insert (liftMemoInv_extends hext4 hm3)
                                (Nat.lt_of_lt_of_le hid hext04.sizeLe) hr4lt
                                (by rw [decode_extends hext04 _ hid]; exact hGoal), hGoal⟩
                        · simp only [har3, Bool.false_eq_true, ↓reduceIte] at h
                          have harPos3 : tagArity (a.nodeAt id.toNat).tag > 3 := by
                            have : tagArity (a.nodeAt id.toNat).tag ≠ 3 := fun hc => by rw [hc] at har3; simp at har3
                            omega
                          have h3lt : (a.nodeAt id.toNat).c3.toNat < id.toNat := ha.2.2.2 harPos3
                          simp only [h3lt, ↓reduceDIte] at h
                          cases hr3 : liftFastAux a3 (a.nodeAt id.toNat).c3 by_ (cutoff + (tagBinders (a.nodeAt id.toNat).tag).2.2.2) m3 with
                          | error e => rw [hr3] at h; cases h
                          | ok p3 =>
                            rcases p3 with ⟨a4, c3', m4⟩
                            rw [hr3] at h; dsimp only at h
                            obtain ⟨hwf4, hext4, hc3lt, hm4, hd3⟩ := ih _ h3lt _ rfl a3 by_ _ m3 a4 c3' m4
                              hwf3 (Nat.lt_of_lt_of_le (Nat.lt_trans h3lt hid) hext03.sizeLe) hm3 hr3
                            have hext04 := hext03.trans hext4
                            rw [decode_extends hext03 _ (Nat.lt_trans h3lt hid)] at hd3
                            cases hrb : rebuildIfChanged a4 id (a.nodeAt id.toNat) c0' c1' c2' c3' with
                            | error e => rw [hrb] at h; cases h
                            | ok pr =>
                              rcases pr with ⟨a5, r5⟩
                              rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                              rcases h with ⟨rfl, rfl, rfl⟩
                              obtain ⟨hwf5, hext5, hr5lt, hnode5⟩ := rebuild_node_eq hwf4 hext04 hid hrb
                              have hext05 := hext04.trans hext5
                              have hGoal : a5.decode r5.toNat = lift (a.decode id.toNat) by_ cutoff :=
                                decode_rebuild_map (mapChildrenEq_lift by_) hwf hwf5 hid hr5lt hneVar hnode5
                                  (fun _ => by rw [decode_extends (hext2.trans (hext3.trans (hext4.trans hext5))) _ hc0lt]; exact hd0)
                                  (fun _ => by rw [decode_extends (hext3.trans (hext4.trans hext5)) _ hc1lt]; exact hd1)
                                  (fun _ => by rw [decode_extends (hext4.trans hext5) _ hc2lt]; exact hd2)
                                  (fun _ => by rw [decode_extends hext5 _ hc3lt]; exact hd3)
                              exact ⟨hwf5, hext05, hr5lt,
                                liftMemoInv_insert (liftMemoInv_extends hext5 hm4)
                                  (Nat.lt_of_lt_of_le hid hext05.sizeLe) hr5lt
                                  (by rw [decode_extends hext05 _ hid]; exact hGoal), hGoal⟩

private theorem liftFastSmall_spec :
    ∀ (id : NodeId) (a : Arena) (by_ cutoff budget : Nat)
      (a' : Arena) (rem : Nat) (resOpt : Option NodeId),
      a.WF → id.toNat < a.size →
      liftFastSmall a id by_ cutoff budget = .ok (a', rem, resOpt) →
      a'.WF ∧ a.Extends a' ∧
      ∀ res, resOpt = some res → res.toNat < a'.size ∧ a'.decode res.toNat = lift (a.decode id.toNat) by_ cutoff := by
  intro id
  induction hnat : id.toNat using Nat.strongRecOn generalizing id with
  | ind k ih =>
    intro a by_ cutoff budget a' rem resOpt hwf hid h
    subst hnat
    unfold liftFastSmall at h
    by_cases h0 : (by_ == 0) = true
    · simp only [h0, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have hb0 : by_ = 0 := beq_iff_eq.mp h0; subst hb0
      exact ⟨hwf, Extends.refl a, fun res hr => by cases hr; exact ⟨hid, (lift_zero _ _).symm⟩⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hsc : (a.looseAt id.toNat != looseUnknown && decide ((a.looseAt id.toNat).toNat ≤ cutoff)) = true
      · simp only [hsc, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hsc
        exact ⟨hwf, Extends.refl a, fun res hr => by
          cases hr
          exact ⟨hid, (lift_noop _ by_ cutoff (Nat.le_trans (hwf.looseValid id.toNat hid hsc.1) hsc.2)).symm⟩⟩
      · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hbz : (budget == 0) = true
        · simp only [hbz, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨hwf, Extends.refl a, fun _ hr => by cases hr⟩
        · simp only [hbz, Bool.false_eq_true, ↓reduceIte] at h
          by_cases htv : ((a.nodeAt id.toNat).tag == tagVar) = true
          · simp only [htv, ↓reduceIte] at h
            have htag : (a.nodeAt id.toNat).tag = tagVar := beq_iff_eq.mp htv
            have hdecId : a.decode id.toNat = .var (a.nodeAt id.toNat).aux.toNat := by
              rw [decode_of_nodeAt hwf hid, htag]; rfl
            by_cases hge : (a.nodeAt id.toNat).aux.toNat ≥ cutoff
            · simp only [hge, ↓reduceIte] at h
              cases hmv : a.mkVar ((a.nodeAt id.toNat).aux.toNat + by_) with
              | error e => rw [hmv] at h; cases h
              | ok p =>
                rcases p with ⟨a1, r1⟩
                rw [hmv] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                obtain ⟨hwf1, hext1, hr1, hdec1⟩ := mkVar_spec hwf hmv
                exact ⟨hwf1, hext1, fun res hr => by
                  cases hr
                  exact ⟨hr1, by rw [hdec1, hdecId, lift_var]; simp only [hge, ↓reduceIte]⟩⟩
            · simp only [hge, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              exact ⟨hwf, Extends.refl a, fun res hr => by
                cases hr
                exact ⟨hid, by rw [hdecId, lift_var]; simp only [hge, ↓reduceIte]⟩⟩
          · simp only [htv, Bool.false_eq_true, ↓reduceIte] at h
            have hneVar : (a.nodeAt id.toNat).tag ≠ tagVar := fun hc => by rw [hc] at htv; simp at htv
            have ha := hwf.acyclic id.toNat hid
            unfold NodeAcyclic at ha
            by_cases har0 : (tagArity (a.nodeAt id.toNat).tag == 0) = true
            · simp only [har0, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              have harEq : tagArity (a.nodeAt id.toNat).tag = 0 := beq_iff_eq.mp har0
              exact ⟨hwf, Extends.refl a, fun res hr => by
                cases hr
                exact ⟨hid, decode_rebuild_map (mapChildrenEq_lift by_) hwf hwf hid hid hneVar
                  rfl (by omega) (by omega) (by omega) (by omega)⟩⟩
            · simp only [har0, Bool.false_eq_true, ↓reduceIte] at h
              have harPos0 : tagArity (a.nodeAt id.toNat).tag > 0 := by
                have : tagArity (a.nodeAt id.toNat).tag ≠ 0 := fun hc => by rw [hc] at har0; simp at har0
                omega
              have h0lt : (a.nodeAt id.toNat).c0.toNat < id.toNat := ha.1 harPos0
              simp only [h0lt, ↓reduceDIte] at h
              cases hr0 : liftFastSmall a (a.nodeAt id.toNat).c0 by_ (cutoff + (tagBinders (a.nodeAt id.toNat).tag).1) (budget - 1) with
              | error e => rw [hr0] at h; cases h
              | ok p0 =>
                rcases p0 with ⟨a1, r1, opt0⟩
                rw [hr0] at h
                obtain ⟨hwf1, hext1, hopt0⟩ := ih _ h0lt _ rfl a by_ _ _ a1 r1 opt0 hwf (Nat.lt_trans h0lt hid) hr0
                cases opt0 with
                | none =>
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl⟩
                  exact ⟨hwf1, hext1, fun _ hr => by cases hr⟩
                | some c0' =>
                  dsimp only at h
                  obtain ⟨hc0lt, hd0⟩ := hopt0 c0' rfl
                  by_cases har1 : (tagArity (a.nodeAt id.toNat).tag == 1) = true
                  · simp only [har1, ↓reduceIte] at h
                    have harEq : tagArity (a.nodeAt id.toNat).tag = 1 := beq_iff_eq.mp har1
                    cases hrb : rebuildIfChanged a1 id (a.nodeAt id.toNat) c0' (a.nodeAt id.toNat).c1
                        (a.nodeAt id.toNat).c2 (a.nodeAt id.toNat).c3 with
                    | error e => rw [hrb] at h; cases h
                    | ok pr =>
                      rcases pr with ⟨a2, res2⟩
                      rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl, rfl⟩
                      obtain ⟨hwf2, hext2, hres2lt, hnode2⟩ := rebuild_node_eq hwf1 hext1 hid hrb
                      exact ⟨hwf2, hext1.trans hext2, fun res hr => by
                        cases hr
                        exact ⟨hres2lt, decode_rebuild_map (mapChildrenEq_lift by_) hwf hwf2 hid hres2lt hneVar hnode2
                          (fun _ => by rw [decode_extends hext2 _ hc0lt]; exact hd0)
                          (by omega) (by omega) (by omega)⟩⟩
                  · simp only [har1, Bool.false_eq_true, ↓reduceIte] at h
                    have harPos1 : tagArity (a.nodeAt id.toNat).tag > 1 := by
                      have : tagArity (a.nodeAt id.toNat).tag ≠ 1 := fun hc => by rw [hc] at har1; simp at har1
                      omega
                    have h1lt : (a.nodeAt id.toNat).c1.toNat < id.toNat := ha.2.1 harPos1
                    simp only [h1lt, ↓reduceDIte] at h
                    cases hr1 : liftFastSmall a1 (a.nodeAt id.toNat).c1 by_ (cutoff + (tagBinders (a.nodeAt id.toNat).tag).2.1) r1 with
                    | error e => rw [hr1] at h; cases h
                    | ok p1 =>
                      rcases p1 with ⟨a2, r2, opt1⟩
                      rw [hr1] at h
                      obtain ⟨hwf2, hext2, hopt1⟩ := ih _ h1lt _ rfl a1 by_ _ _ a2 r2 opt1
                        hwf1 (Nat.lt_of_lt_of_le (Nat.lt_trans h1lt hid) hext1.sizeLe) hr1
                      have hext02 := hext1.trans hext2
                      cases opt1 with
                      | none =>
                        simp only [Except.ok.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl, rfl⟩
                        exact ⟨hwf2, hext02, fun _ hr => by cases hr⟩
                      | some c1' =>
                        dsimp only at h
                        obtain ⟨hc1lt, hd1⟩ := hopt1 c1' rfl
                        rw [decode_extends hext1 _ (Nat.lt_trans h1lt hid)] at hd1
                        by_cases har2 : (tagArity (a.nodeAt id.toNat).tag == 2) = true
                        · simp only [har2, ↓reduceIte] at h
                          have harEq : tagArity (a.nodeAt id.toNat).tag = 2 := beq_iff_eq.mp har2
                          cases hrb : rebuildIfChanged a2 id (a.nodeAt id.toNat) c0' c1'
                              (a.nodeAt id.toNat).c2 (a.nodeAt id.toNat).c3 with
                          | error e => rw [hrb] at h; cases h
                          | ok pr =>
                            rcases pr with ⟨a3, res3⟩
                            rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, rfl, rfl⟩
                            obtain ⟨hwf3, hext3, hres3lt, hnode3⟩ := rebuild_node_eq hwf2 hext02 hid hrb
                            exact ⟨hwf3, hext02.trans hext3, fun res hr => by
                              cases hr
                              exact ⟨hres3lt, decode_rebuild_map (mapChildrenEq_lift by_) hwf hwf3 hid hres3lt hneVar hnode3
                                (fun _ => by rw [decode_extends (hext2.trans hext3) _ hc0lt]; exact hd0)
                                (fun _ => by rw [decode_extends hext3 _ hc1lt]; exact hd1)
                                (by omega) (by omega)⟩⟩
                        · simp only [har2, Bool.false_eq_true, ↓reduceIte] at h
                          have harPos2 : tagArity (a.nodeAt id.toNat).tag > 2 := by
                            have : tagArity (a.nodeAt id.toNat).tag ≠ 2 := fun hc => by rw [hc] at har2; simp at har2
                            omega
                          have h2lt : (a.nodeAt id.toNat).c2.toNat < id.toNat := ha.2.2.1 harPos2
                          simp only [h2lt, ↓reduceDIte] at h
                          cases hr2 : liftFastSmall a2 (a.nodeAt id.toNat).c2 by_ (cutoff + (tagBinders (a.nodeAt id.toNat).tag).2.2.1) r2 with
                          | error e => rw [hr2] at h; cases h
                          | ok p2 =>
                            rcases p2 with ⟨a3, r3, opt2⟩
                            rw [hr2] at h
                            obtain ⟨hwf3, hext3, hopt2⟩ := ih _ h2lt _ rfl a2 by_ _ _ a3 r3 opt2
                              hwf2 (Nat.lt_of_lt_of_le (Nat.lt_trans h2lt hid) hext02.sizeLe) hr2
                            have hext03 := hext02.trans hext3
                            cases opt2 with
                            | none =>
                              simp only [Except.ok.injEq, Prod.mk.injEq] at h
                              rcases h with ⟨rfl, rfl, rfl⟩
                              exact ⟨hwf3, hext03, fun _ hr => by cases hr⟩
                            | some c2' =>
                              dsimp only at h
                              obtain ⟨hc2lt, hd2⟩ := hopt2 c2' rfl
                              rw [decode_extends hext02 _ (Nat.lt_trans h2lt hid)] at hd2
                              by_cases har3 : (tagArity (a.nodeAt id.toNat).tag == 3) = true
                              · simp only [har3, ↓reduceIte] at h
                                have harEq : tagArity (a.nodeAt id.toNat).tag = 3 := beq_iff_eq.mp har3
                                cases hrb : rebuildIfChanged a3 id (a.nodeAt id.toNat) c0' c1' c2'
                                    (a.nodeAt id.toNat).c3 with
                                | error e => rw [hrb] at h; cases h
                                | ok pr =>
                                  rcases pr with ⟨a4, res4⟩
                                  rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                                  rcases h with ⟨rfl, rfl, rfl⟩
                                  obtain ⟨hwf4, hext4, hres4lt, hnode4⟩ := rebuild_node_eq hwf3 hext03 hid hrb
                                  exact ⟨hwf4, hext03.trans hext4, fun res hr => by
                                    cases hr
                                    exact ⟨hres4lt, decode_rebuild_map (mapChildrenEq_lift by_) hwf hwf4 hid hres4lt hneVar hnode4
                                      (fun _ => by rw [decode_extends (hext2.trans (hext3.trans hext4)) _ hc0lt]; exact hd0)
                                      (fun _ => by rw [decode_extends (hext3.trans hext4) _ hc1lt]; exact hd1)
                                      (fun _ => by rw [decode_extends hext4 _ hc2lt]; exact hd2)
                                      (by omega)⟩⟩
                              · simp only [har3, Bool.false_eq_true, ↓reduceIte] at h
                                have harPos3 : tagArity (a.nodeAt id.toNat).tag > 3 := by
                                  have : tagArity (a.nodeAt id.toNat).tag ≠ 3 := fun hc => by rw [hc] at har3; simp at har3
                                  omega
                                have h3lt : (a.nodeAt id.toNat).c3.toNat < id.toNat := ha.2.2.2 harPos3
                                simp only [h3lt, ↓reduceDIte] at h
                                cases hr3 : liftFastSmall a3 (a.nodeAt id.toNat).c3 by_ (cutoff + (tagBinders (a.nodeAt id.toNat).tag).2.2.2) r3 with
                                | error e => rw [hr3] at h; cases h
                                | ok p3 =>
                                  rcases p3 with ⟨a4, r4, opt3⟩
                                  rw [hr3] at h
                                  obtain ⟨hwf4, hext4, hopt3⟩ := ih _ h3lt _ rfl a3 by_ _ _ a4 r4 opt3
                                    hwf3 (Nat.lt_of_lt_of_le (Nat.lt_trans h3lt hid) hext03.sizeLe) hr3
                                  have hext04 := hext03.trans hext4
                                  cases opt3 with
                                  | none =>
                                    simp only [Except.ok.injEq, Prod.mk.injEq] at h
                                    rcases h with ⟨rfl, rfl, rfl⟩
                                    exact ⟨hwf4, hext04, fun _ hr => by cases hr⟩
                                  | some c3' =>
                                    dsimp only at h
                                    obtain ⟨hc3lt, hd3⟩ := hopt3 c3' rfl
                                    rw [decode_extends hext03 _ (Nat.lt_trans h3lt hid)] at hd3
                                    cases hrb : rebuildIfChanged a4 id (a.nodeAt id.toNat) c0' c1' c2' c3' with
                                    | error e => rw [hrb] at h; cases h
                                    | ok pr =>
                                      rcases pr with ⟨a5, res5⟩
                                      rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                                      rcases h with ⟨rfl, rfl, rfl⟩
                                      obtain ⟨hwf5, hext5, hres5lt, hnode5⟩ := rebuild_node_eq hwf4 hext04 hid hrb
                                      exact ⟨hwf5, hext04.trans hext5, fun res hr => by
                                        cases hr
                                        exact ⟨hres5lt, decode_rebuild_map (mapChildrenEq_lift by_) hwf hwf5 hid hres5lt hneVar hnode5
                                          (fun _ => by rw [decode_extends (hext2.trans (hext3.trans (hext4.trans hext5))) _ hc0lt]; exact hd0)
                                          (fun _ => by rw [decode_extends (hext3.trans (hext4.trans hext5)) _ hc1lt]; exact hd1)
                                          (fun _ => by rw [decode_extends (hext4.trans hext5) _ hc2lt]; exact hd2)
                                          (fun _ => by rw [decode_extends hext5 _ hc3lt]; exact hd3)⟩⟩

theorem liftFast_spec {a a' : Arena} {id res : NodeId} {by_ cutoff : Nat}
    (hwf : a.WF) (hid : id.toNat < a.size) (h : liftFast a id by_ cutoff = .ok (a', res)) :
    a'.WF ∧ a.Extends a' ∧ res.toNat < a'.size ∧
    a'.decode res.toNat = lift (a.decode id.toNat) by_ cutoff := by
  unfold liftFast at h
  by_cases h0 : (by_ == 0) = true
  · simp only [h0, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hb0 : by_ = 0 := beq_iff_eq.mp h0; subst hb0
    exact ⟨hwf, Extends.refl a, hid, (lift_zero _ _).symm⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hsc : (a.looseAt id.toNat != looseUnknown && decide ((a.looseAt id.toNat).toNat ≤ cutoff)) = true
    · simp only [hsc, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hsc
      exact ⟨hwf, Extends.refl a, hid,
        (lift_noop _ by_ cutoff (Nat.le_trans (hwf.looseValid id.toNat hid hsc.1) hsc.2)).symm⟩
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases hsm : liftFastSmall a id by_ cutoff 16 with
        | error e => rw [hsm] at h; cases h
        | ok ps =>
          rcases ps with ⟨a1, rem, opt⟩
          rw [hsm] at h
          obtain ⟨hwf1, hext1, hopt⟩ := liftFastSmall_spec id a by_ cutoff 16 a1 rem opt hwf hid hsm
          cases opt with
          | some r1 =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            obtain ⟨hr1, hdec1⟩ := hopt r1 rfl
            exact ⟨hwf1, hext1, hr1, hdec1⟩
          | none =>
            dsimp only at h
            cases haux : liftFastAux a1 id by_ cutoff {} with
            | error e => rw [haux] at h; cases h
            | ok p =>
              rcases p with ⟨a2, r2, m2⟩
              rw [haux] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨hwf2, hext2, hr2, _, hdec2⟩ :=
                liftFastAux_spec id a1 by_ cutoff {} a2 r2 m2 hwf1
                  (Nat.lt_of_lt_of_le hid hext1.sizeLe) (by intro _ _ hm; simp at hm) haux
              rw [decode_extends hext1 _ hid] at hdec2
              exact ⟨hwf2, hext1.trans hext2, hr2, hdec2⟩
      · cases haux : liftFastAux a id by_ cutoff {} with
        | error e => rw [haux] at h; cases h
        | ok p =>
          rcases p with ⟨a2, r2, m2⟩
          rw [haux] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hwf2, hext2, hr2, _, hdec2⟩ :=
            liftFastAux_spec id a by_ cutoff {} a2 r2 m2 hwf hid (by intro _ _ hm; simp at hm) haux
          exact ⟨hwf2, hext2, hr2, hdec2⟩

-- ============================================================================
-- Section 4: `substAtFast`, `substFast`, `subst2Fast`, `subst3Fast`
-- ============================================================================

private theorem mapChildrenEq_substAt (val : Expr) : mapChildrenEq (fun e d => substAt e val d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> rfl

private structure SubstMemoInv (a : Arena) (valE : Expr)
    (memo : Std.HashMap (UInt32 × Nat) UInt32) (lifted : Std.HashMap Nat UInt32) : Prop where
  hmemo : ∀ (k : UInt32 × Nat) (res : UInt32), memo[k]? = some res →
    k.1.toNat < a.size ∧ res.toNat < a.size ∧
    a.decode res.toNat = substAt (a.decode k.1.toNat) valE k.2
  hlifted : ∀ (d : Nat) (lv : UInt32), lifted[d]? = some lv →
    lv.toNat < a.size ∧ a.decode lv.toNat = lift valE d 0

private theorem substMemoInv_extends {a a' : Arena} {valE : Expr}
    {memo : Std.HashMap (UInt32 × Nat) UInt32} {lifted : Std.HashMap Nat UInt32}
    (hext : a.Extends a') (hinv : SubstMemoInv a valE memo lifted) :
    SubstMemoInv a' valE memo lifted := by
  refine ⟨fun k res hget => ?_, fun d lv hget => ?_⟩
  · obtain ⟨hk, hr, hdec⟩ := hinv.hmemo k res hget
    exact ⟨Nat.lt_of_lt_of_le hk hext.sizeLe, Nat.lt_of_lt_of_le hr hext.sizeLe, by
      rw [decode_extends hext _ hr, decode_extends hext _ hk]; exact hdec⟩
  · obtain ⟨hlv, hdec⟩ := hinv.hlifted d lv hget
    exact ⟨Nat.lt_of_lt_of_le hlv hext.sizeLe, by rw [decode_extends hext _ hlv]; exact hdec⟩

private theorem substMemoInv_insert {a : Arena} {valE : Expr}
    {memo : Std.HashMap (UInt32 × Nat) UInt32} {lifted : Std.HashMap Nat UInt32}
    (hinv : SubstMemoInv a valE memo lifted) {id res : NodeId} {d : Nat}
    (hid : id.toNat < a.size) (hres : res.toNat < a.size)
    (hdec : a.decode res.toNat = substAt (a.decode id.toNat) valE d) :
    SubstMemoInv a valE (memo.insert (id, d) res) lifted := by
  refine ⟨fun k r hget => ?_, hinv.hlifted⟩
  rw [Std.HashMap.getElem?_insert] at hget
  by_cases hbeq : ((id, d) == k) = true
  · simp only [hbeq, ↓reduceIte, Option.some.injEq] at hget
    have hk : (id, d) = k := beq_iff_eq.mp hbeq
    subst hk; subst hget; exact ⟨hid, hres, hdec⟩
  · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hget
    exact hinv.hmemo k r hget

private theorem substMemoInv_insertBoth {a : Arena} {valE : Expr}
    {memo : Std.HashMap (UInt32 × Nat) UInt32} {lifted : Std.HashMap Nat UInt32}
    (hinv : SubstMemoInv a valE memo lifted) {id lv : NodeId} {d : Nat}
    (hid : id.toNat < a.size) (hlv : lv.toNat < a.size)
    (hdec : a.decode lv.toNat = substAt (a.decode id.toNat) valE d)
    (hlift : a.decode lv.toNat = lift valE d 0) :
    SubstMemoInv a valE (memo.insert (id, d) lv) (lifted.insert d lv) := by
  refine ⟨(substMemoInv_insert hinv hid hlv hdec).hmemo, fun d' lv' hget => ?_⟩
  rw [Std.HashMap.getElem?_insert] at hget
  by_cases hbeq : (d == d') = true
  · simp only [hbeq, ↓reduceIte, Option.some.injEq] at hget
    have hd : d = d' := beq_iff_eq.mp hbeq
    subst hd; subst hget; exact ⟨hlv, hlift⟩
  · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hget
    exact hinv.hlifted d' lv' hget

theorem substAtFastAux_spec :
    ∀ (id : NodeId) (a : Arena) (val : NodeId) (depth : Nat)
      (memo : Std.HashMap (UInt32 × Nat) UInt32) (lifted : Std.HashMap Nat UInt32)
      (a' : Arena) (res : NodeId)
      (memo' : Std.HashMap (UInt32 × Nat) UInt32) (lifted' : Std.HashMap Nat UInt32),
      a.WF → id.toNat < a.size → val.toNat < a.size →
      SubstMemoInv a (a.decode val.toNat) memo lifted →
      substAtFastAux a id val depth memo lifted = .ok (a', res, memo', lifted') →
      a'.WF ∧ a.Extends a' ∧ res.toNat < a'.size ∧
      SubstMemoInv a' (a.decode val.toNat) memo' lifted' ∧
      a'.decode res.toNat = substAt (a.decode id.toNat) (a.decode val.toNat) depth := by
  intro id
  induction hnat : id.toNat using Nat.strongRecOn generalizing id with
  | ind k ih =>
    intro a val depth memo lifted a' res memo' lifted' hwf hid hval hinv h
    subst hnat
    unfold substAtFastAux at h
    by_cases hsc : (a.looseAt id.toNat != looseUnknown && decide ((a.looseAt id.toNat).toNat ≤ depth)) = true
    · simp only [hsc, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hsc
      exact ⟨hwf, Extends.refl a, hid, hinv,
        (substAt_noop _ _ depth (Nat.le_trans (hwf.looseValid id.toNat hid hsc.1) hsc.2)).symm⟩
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h
      cases hm : memo[(id, depth)]? with
      | some r =>
        rw [hm] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨_, hr, hdec⟩ := hinv.hmemo (id, depth) r hm
        exact ⟨hwf, Extends.refl a, hr, hinv, hdec⟩
      | none =>
        rw [hm] at h; dsimp only at h
        by_cases htv : ((a.nodeAt id.toNat).tag == tagVar) = true
        · simp only [htv, ↓reduceIte] at h
          have htag : (a.nodeAt id.toNat).tag = tagVar := beq_iff_eq.mp htv
          have hdecId : a.decode id.toNat = .var (a.nodeAt id.toNat).aux.toNat := by
            rw [decode_of_nodeAt hwf hid, htag]; rfl
          by_cases heqd : ((a.nodeAt id.toNat).aux.toNat == depth) = true
          · simp only [heqd, ↓reduceIte] at h
            by_cases hfast : ((depth == 0) || a.isClosed val) = true
            · simp only [hfast, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              have hliftEq : a.decode val.toNat = lift (a.decode val.toNat) depth 0 := by
                rcases Bool.or_eq_true _ _ |>.mp hfast with hd0 | hcl
                · have hd0' : depth = 0 := beq_iff_eq.mp hd0
                  subst hd0'; exact (lift_zero _ _).symm
                · unfold isClosed at hcl
                  have hlz : a.looseAt val.toNat = 0 := beq_iff_eq.mp hcl
                  have hne : a.looseAt val.toNat ≠ looseUnknown := by rw [hlz]; decide
                  have hlb := hwf.looseValid val.toNat hval hne
                  rw [hlz] at hlb
                  exact (lift_noop _ depth 0 (by simpa using hlb)).symm
              have hGoal : a.decode val.toNat = substAt (a.decode id.toNat) (a.decode val.toNat) depth := by
                rw [hdecId, substAt]; simp only [heqd, ↓reduceIte]; exact hliftEq
              exact ⟨hwf, Extends.refl a, hval, substMemoInv_insert hinv hid hval hGoal, hGoal⟩
            · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at h
              cases hl : lifted[depth]? with
              | some lv =>
                rw [hl] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl, rfl⟩
                obtain ⟨hlv, hdlv⟩ := hinv.hlifted depth lv hl
                have hGoal : a.decode lv.toNat = substAt (a.decode id.toNat) (a.decode val.toNat) depth := by
                  rw [hdecId, substAt]; simp only [heqd, ↓reduceIte]; exact hdlv
                exact ⟨hwf, Extends.refl a, hlv, substMemoInv_insert hinv hid hlv hGoal, hGoal⟩
              | none =>
                rw [hl] at h; dsimp only at h
                cases hlf : liftFast a val depth 0 with
                | error e => rw [hlf] at h; cases h
                | ok pl =>
                  rcases pl with ⟨a1, lv⟩
                  rw [hlf] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl, rfl⟩
                  obtain ⟨hwf1, hext1, hlv, hdlv⟩ := liftFast_spec hwf hval hlf
                  have hGoal : a1.decode lv.toNat = substAt (a.decode id.toNat) (a.decode val.toNat) depth := by
                    rw [hdecId, substAt]; simp only [heqd, ↓reduceIte]; exact hdlv
                  exact ⟨hwf1, hext1, hlv,
                    substMemoInv_insertBoth (substMemoInv_extends hext1 hinv)
                      (Nat.lt_of_lt_of_le hid hext1.sizeLe) hlv
                      (by rw [decode_extends hext1 _ hid]; exact hGoal) hdlv, hGoal⟩
          · simp only [heqd, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hgt : (a.nodeAt id.toNat).aux.toNat > depth
            · simp only [hgt, ↓reduceIte] at h
              cases hmv : a.mkVar ((a.nodeAt id.toNat).aux.toNat - 1) with
              | error e => rw [hmv] at h; cases h
              | ok pv =>
                rcases pv with ⟨a1, r1⟩
                rw [hmv] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl, rfl⟩
                obtain ⟨hwf1, hext1, hr1, hd1⟩ := mkVar_spec hwf hmv
                have hGoal : a1.decode r1.toNat = substAt (a.decode id.toNat) (a.decode val.toNat) depth := by
                  rw [hd1, hdecId, substAt]; simp only [heqd, Bool.false_eq_true, ↓reduceIte, hgt]
                exact ⟨hwf1, hext1, hr1,
                  substMemoInv_insert (substMemoInv_extends hext1 hinv)
                    (Nat.lt_of_lt_of_le hid hext1.sizeLe) hr1
                    (by rw [decode_extends hext1 _ hid]; exact hGoal), hGoal⟩
            · simp only [hgt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              have hGoal : a.decode id.toNat = substAt (a.decode id.toNat) (a.decode val.toNat) depth := by
                rw [hdecId, substAt]; simp only [heqd, Bool.false_eq_true, ↓reduceIte, hgt]
              exact ⟨hwf, Extends.refl a, hid, substMemoInv_insert hinv hid hid hGoal, hGoal⟩
        · simp only [htv, Bool.false_eq_true, ↓reduceIte] at h
          have hneVar : (a.nodeAt id.toNat).tag ≠ tagVar := by
            intro hc; rw [hc] at htv; simp at htv
          have ha := hwf.acyclic id.toNat hid
          unfold NodeAcyclic at ha
          by_cases har0 : (tagArity (a.nodeAt id.toNat).tag == 0) = true
          · simp only [har0, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl⟩
            have harEq : tagArity (a.nodeAt id.toNat).tag = 0 := beq_iff_eq.mp har0
            have hGoal := decode_rebuild_map (mapChildrenEq_substAt (a.decode val.toNat))
              hwf hwf hid hid hneVar rfl (by omega) (by omega) (by omega) (by omega) (d := depth)
            exact ⟨hwf, Extends.refl a, hid, substMemoInv_insert hinv hid hid hGoal, hGoal⟩
          · simp only [har0, Bool.false_eq_true, ↓reduceIte] at h
            have harPos0 : tagArity (a.nodeAt id.toNat).tag > 0 := by
              have : tagArity (a.nodeAt id.toNat).tag ≠ 0 := fun hc => by rw [hc] at har0; simp at har0
              omega
            have h0lt : (a.nodeAt id.toNat).c0.toNat < id.toNat := ha.1 harPos0
            simp only [h0lt, ↓reduceDIte] at h
            cases hr0 : substAtFastAux a (a.nodeAt id.toNat).c0 val (depth + (tagBinders (a.nodeAt id.toNat).tag).1) memo lifted with
            | error e => rw [hr0] at h; cases h
            | ok p0 =>
              rcases p0 with ⟨a1, c0', m1, l1⟩
              rw [hr0] at h; dsimp only at h
              obtain ⟨hwf1, hext1, hc0lt, hm1, hd0⟩ := ih _ h0lt _ rfl a val _ memo lifted a1 c0' m1 l1
                hwf (Nat.lt_trans h0lt hid) hval hinv hr0
              by_cases har1 : (tagArity (a.nodeAt id.toNat).tag == 1) = true
              · simp only [har1, ↓reduceIte] at h
                have harEq : tagArity (a.nodeAt id.toNat).tag = 1 := beq_iff_eq.mp har1
                cases hrb : rebuildIfChanged a1 id (a.nodeAt id.toNat) c0' (a.nodeAt id.toNat).c1
                    (a.nodeAt id.toNat).c2 (a.nodeAt id.toNat).c3 with
                | error e => rw [hrb] at h; cases h
                | ok pr =>
                  rcases pr with ⟨a2, r2⟩
                  rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl, rfl⟩
                  obtain ⟨hwf2, hext2, hr2lt, hnode2⟩ := rebuild_node_eq hwf1 hext1 hid hrb
                  have hext02 := hext1.trans hext2
                  have hGoal := decode_rebuild_map (mapChildrenEq_substAt (a.decode val.toNat))
                    hwf hwf2 hid hr2lt hneVar hnode2
                    (fun _ => by rw [decode_extends hext2 _ hc0lt]; exact hd0)
                    (by omega) (by omega) (by omega) (d := depth)
                  exact ⟨hwf2, hext02, hr2lt,
                    substMemoInv_insert (substMemoInv_extends hext2 hm1)
                      (Nat.lt_of_lt_of_le hid hext02.sizeLe) hr2lt
                      (by rw [decode_extends hext02 _ hid]; exact hGoal), hGoal⟩
              · simp only [har1, Bool.false_eq_true, ↓reduceIte] at h
                have harPos1 : tagArity (a.nodeAt id.toNat).tag > 1 := by
                  have : tagArity (a.nodeAt id.toNat).tag ≠ 1 := fun hc => by rw [hc] at har1; simp at har1
                  omega
                have h1lt : (a.nodeAt id.toNat).c1.toNat < id.toNat := ha.2.1 harPos1
                simp only [h1lt, ↓reduceDIte] at h
                cases hr1 : substAtFastAux a1 (a.nodeAt id.toNat).c1 val (depth + (tagBinders (a.nodeAt id.toNat).tag).2.1) m1 l1 with
                | error e => rw [hr1] at h; cases h
                | ok p1 =>
                  rcases p1 with ⟨a2, c1', m2, l2⟩
                  rw [hr1] at h; dsimp only at h
                  have hm1' : SubstMemoInv a1 (a1.decode val.toNat) m1 l1 := by
                    rw [decode_extends hext1 _ hval]; exact hm1
                  obtain ⟨hwf2, hext2, hc1lt, hm2, hd1⟩ := ih _ h1lt _ rfl a1 val _ m1 l1 a2 c1' m2 l2
                    hwf1 (Nat.lt_of_lt_of_le (Nat.lt_trans h1lt hid) hext1.sizeLe)
                    (Nat.lt_of_lt_of_le hval hext1.sizeLe) hm1' hr1
                  have hext02 := hext1.trans hext2
                  rw [decode_extends hext1 _ (Nat.lt_trans h1lt hid), decode_extends hext1 _ hval] at hd1
                  rw [decode_extends hext1 _ hval] at hm2
                  by_cases har2 : (tagArity (a.nodeAt id.toNat).tag == 2) = true
                  · simp only [har2, ↓reduceIte] at h
                    have harEq : tagArity (a.nodeAt id.toNat).tag = 2 := beq_iff_eq.mp har2
                    cases hrb : rebuildIfChanged a2 id (a.nodeAt id.toNat) c0' c1'
                        (a.nodeAt id.toNat).c2 (a.nodeAt id.toNat).c3 with
                    | error e => rw [hrb] at h; cases h
                    | ok pr =>
                      rcases pr with ⟨a3, r3⟩
                      rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl, rfl, rfl⟩
                      obtain ⟨hwf3, hext3, hr3lt, hnode3⟩ := rebuild_node_eq hwf2 hext02 hid hrb
                      have hext03 := hext02.trans hext3
                      have hGoal := decode_rebuild_map (mapChildrenEq_substAt (a.decode val.toNat))
                        hwf hwf3 hid hr3lt hneVar hnode3
                        (fun _ => by rw [decode_extends (hext2.trans hext3) _ hc0lt]; exact hd0)
                        (fun _ => by rw [decode_extends hext3 _ hc1lt]; exact hd1)
                        (by omega) (by omega) (d := depth)
                      exact ⟨hwf3, hext03, hr3lt,
                        substMemoInv_insert (substMemoInv_extends hext3 hm2)
                          (Nat.lt_of_lt_of_le hid hext03.sizeLe) hr3lt
                          (by rw [decode_extends hext03 _ hid]; exact hGoal), hGoal⟩
                  · simp only [har2, Bool.false_eq_true, ↓reduceIte] at h
                    have harPos2 : tagArity (a.nodeAt id.toNat).tag > 2 := by
                      have : tagArity (a.nodeAt id.toNat).tag ≠ 2 := fun hc => by rw [hc] at har2; simp at har2
                      omega
                    have h2lt : (a.nodeAt id.toNat).c2.toNat < id.toNat := ha.2.2.1 harPos2
                    simp only [h2lt, ↓reduceDIte] at h
                    cases hr2 : substAtFastAux a2 (a.nodeAt id.toNat).c2 val (depth + (tagBinders (a.nodeAt id.toNat).tag).2.2.1) m2 l2 with
                    | error e => rw [hr2] at h; cases h
                    | ok p2 =>
                      rcases p2 with ⟨a3, c2', m3, l3⟩
                      rw [hr2] at h; dsimp only at h
                      have hm2' : SubstMemoInv a2 (a2.decode val.toNat) m2 l2 := by
                        rw [decode_extends hext02 _ hval]; exact hm2
                      obtain ⟨hwf3, hext3, hc2lt, hm3, hd2⟩ := ih _ h2lt _ rfl a2 val _ m2 l2 a3 c2' m3 l3
                        hwf2 (Nat.lt_of_lt_of_le (Nat.lt_trans h2lt hid) hext02.sizeLe)
                        (Nat.lt_of_lt_of_le hval hext02.sizeLe) hm2' hr2
                      have hext03 := hext02.trans hext3
                      rw [decode_extends hext02 _ (Nat.lt_trans h2lt hid), decode_extends hext02 _ hval] at hd2
                      rw [decode_extends hext02 _ hval] at hm3
                      by_cases har3 : (tagArity (a.nodeAt id.toNat).tag == 3) = true
                      · simp only [har3, ↓reduceIte] at h
                        have harEq : tagArity (a.nodeAt id.toNat).tag = 3 := beq_iff_eq.mp har3
                        cases hrb : rebuildIfChanged a3 id (a.nodeAt id.toNat) c0' c1' c2'
                            (a.nodeAt id.toNat).c3 with
                        | error e => rw [hrb] at h; cases h
                        | ok pr =>
                          rcases pr with ⟨a4, r4⟩
                          rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl, rfl, rfl⟩
                          obtain ⟨hwf4, hext4, hr4lt, hnode4⟩ := rebuild_node_eq hwf3 hext03 hid hrb
                          have hext04 := hext03.trans hext4
                          have hGoal := decode_rebuild_map (mapChildrenEq_substAt (a.decode val.toNat))
                            hwf hwf4 hid hr4lt hneVar hnode4
                            (fun _ => by rw [decode_extends (hext2.trans (hext3.trans hext4)) _ hc0lt]; exact hd0)
                            (fun _ => by rw [decode_extends (hext3.trans hext4) _ hc1lt]; exact hd1)
                            (fun _ => by rw [decode_extends hext4 _ hc2lt]; exact hd2)
                            (by omega) (d := depth)
                          exact ⟨hwf4, hext04, hr4lt,
                            substMemoInv_insert (substMemoInv_extends hext4 hm3)
                              (Nat.lt_of_lt_of_le hid hext04.sizeLe) hr4lt
                              (by rw [decode_extends hext04 _ hid]; exact hGoal), hGoal⟩
                      · simp only [har3, Bool.false_eq_true, ↓reduceIte] at h
                        have harPos3 : tagArity (a.nodeAt id.toNat).tag > 3 := by
                          have : tagArity (a.nodeAt id.toNat).tag ≠ 3 := fun hc => by rw [hc] at har3; simp at har3
                          omega
                        have h3lt : (a.nodeAt id.toNat).c3.toNat < id.toNat := ha.2.2.2 harPos3
                        simp only [h3lt, ↓reduceDIte] at h
                        cases hr3 : substAtFastAux a3 (a.nodeAt id.toNat).c3 val (depth + (tagBinders (a.nodeAt id.toNat).tag).2.2.2) m3 l3 with
                        | error e => rw [hr3] at h; cases h
                        | ok p3 =>
                          rcases p3 with ⟨a4, c3', m4, l4⟩
                          rw [hr3] at h; dsimp only at h
                          have hm3' : SubstMemoInv a3 (a3.decode val.toNat) m3 l3 := by
                            rw [decode_extends hext03 _ hval]; exact hm3
                          obtain ⟨hwf4, hext4, hc3lt, hm4, hd3⟩ := ih _ h3lt _ rfl a3 val _ m3 l3 a4 c3' m4 l4
                            hwf3 (Nat.lt_of_lt_of_le (Nat.lt_trans h3lt hid) hext03.sizeLe)
                            (Nat.lt_of_lt_of_le hval hext03.sizeLe) hm3' hr3
                          have hext04 := hext03.trans hext4
                          rw [decode_extends hext03 _ (Nat.lt_trans h3lt hid), decode_extends hext03 _ hval] at hd3
                          rw [decode_extends hext03 _ hval] at hm4
                          cases hrb : rebuildIfChanged a4 id (a.nodeAt id.toNat) c0' c1' c2' c3' with
                          | error e => rw [hrb] at h; cases h
                          | ok pr =>
                            rcases pr with ⟨a5, r5⟩
                            rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, rfl, rfl, rfl⟩
                            obtain ⟨hwf5, hext5, hr5lt, hnode5⟩ := rebuild_node_eq hwf4 hext04 hid hrb
                            have hext05 := hext04.trans hext5
                            have hGoal := decode_rebuild_map (mapChildrenEq_substAt (a.decode val.toNat))
                              hwf hwf5 hid hr5lt hneVar hnode5
                              (fun _ => by rw [decode_extends (hext2.trans (hext3.trans (hext4.trans hext5))) _ hc0lt]; exact hd0)
                              (fun _ => by rw [decode_extends (hext3.trans (hext4.trans hext5)) _ hc1lt]; exact hd1)
                              (fun _ => by rw [decode_extends (hext4.trans hext5) _ hc2lt]; exact hd2)
                              (fun _ => by rw [decode_extends hext5 _ hc3lt]; exact hd3) (d := depth)
                            exact ⟨hwf5, hext05, hr5lt,
                              substMemoInv_insert (substMemoInv_extends hext5 hm4)
                                (Nat.lt_of_lt_of_le hid hext05.sizeLe) hr5lt
                                (by rw [decode_extends hext05 _ hid]; exact hGoal), hGoal⟩

private theorem substAtFastSmall_spec :
    ∀ (id : NodeId) (a : Arena) (val : NodeId) (depth budget : Nat)
      (a' : Arena) (rem : Nat) (resOpt : Option NodeId),
      a.WF → id.toNat < a.size → val.toNat < a.size →
      substAtFastSmall a id val depth budget = .ok (a', rem, resOpt) →
      a'.WF ∧ a.Extends a' ∧
      ∀ res, resOpt = some res → res.toNat < a'.size ∧ a'.decode res.toNat = substAt (a.decode id.toNat) (a.decode val.toNat) depth := by
  intro id
  induction hnat : id.toNat using Nat.strongRecOn generalizing id with
  | ind k ih =>
    intro a val depth budget a' rem resOpt hwf hid hval h
    subst hnat
    unfold substAtFastSmall at h
    by_cases hsc : (a.looseAt id.toNat != looseUnknown && decide ((a.looseAt id.toNat).toNat ≤ depth)) = true
    · simp only [hsc, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hsc
      exact ⟨hwf, Extends.refl a, fun res hr => by
        cases hr
        exact ⟨hid, (substAt_noop _ _ depth (Nat.le_trans (hwf.looseValid id.toNat hid hsc.1) hsc.2)).symm⟩⟩
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hbz : (budget == 0) = true
      · simp only [hbz, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨hwf, Extends.refl a, fun _ hr => by cases hr⟩
      · simp only [hbz, Bool.false_eq_true, ↓reduceIte] at h
        by_cases htv : ((a.nodeAt id.toNat).tag == tagVar) = true
        · simp only [htv, ↓reduceIte] at h
          have htag : (a.nodeAt id.toNat).tag = tagVar := beq_iff_eq.mp htv
          have hdecId : a.decode id.toNat = .var (a.nodeAt id.toNat).aux.toNat := by
            rw [decode_of_nodeAt hwf hid, htag]; rfl
          by_cases heqd : ((a.nodeAt id.toNat).aux.toNat == depth) = true
          · simp only [heqd, ↓reduceIte] at h
            by_cases hfast : ((depth == 0) || a.isClosed val) = true
            · simp only [hfast, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              have hliftEq : a.decode val.toNat = lift (a.decode val.toNat) depth 0 := by
                rcases Bool.or_eq_true _ _ |>.mp hfast with hd0 | hcl
                · have hd0' : depth = 0 := beq_iff_eq.mp hd0; subst hd0'; exact (lift_zero _ _).symm
                · unfold isClosed at hcl
                  have hlz : a.looseAt val.toNat = 0 := beq_iff_eq.mp hcl
                  have hne : a.looseAt val.toNat ≠ looseUnknown := by rw [hlz]; decide
                  have hlb := hwf.looseValid val.toNat hval hne
                  rw [hlz] at hlb
                  exact (lift_noop _ depth 0 (by simpa using hlb)).symm
              exact ⟨hwf, Extends.refl a, fun res hr => by
                cases hr; exact ⟨hval, by rw [hdecId, substAt]; simp only [heqd, ↓reduceIte]; exact hliftEq⟩⟩
            · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at h
              cases hlf : liftFast a val depth 0 with
              | error e => rw [hlf] at h; cases h
              | ok pl =>
                rcases pl with ⟨a1, lv⟩
                rw [hlf] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                obtain ⟨hwf1, hext1, hlv, hdlv⟩ := liftFast_spec hwf hval hlf
                exact ⟨hwf1, hext1, fun res hr => by
                  cases hr; exact ⟨hlv, by rw [hdecId, substAt]; simp only [heqd, ↓reduceIte]; exact hdlv⟩⟩
          · simp only [heqd, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hgt : (a.nodeAt id.toNat).aux.toNat > depth
            · simp only [hgt, ↓reduceIte] at h
              cases hmv : a.mkVar ((a.nodeAt id.toNat).aux.toNat - 1) with
              | error e => rw [hmv] at h; cases h
              | ok pv =>
                rcases pv with ⟨a1, r1⟩
                rw [hmv] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                obtain ⟨hwf1, hext1, hr1, hd1⟩ := mkVar_spec hwf hmv
                exact ⟨hwf1, hext1, fun res hr => by
                  cases hr; exact ⟨hr1, by rw [hd1, hdecId, substAt]; simp only [heqd, Bool.false_eq_true, ↓reduceIte, hgt]⟩⟩
            · simp only [hgt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              exact ⟨hwf, Extends.refl a, fun res hr => by
                cases hr; exact ⟨hid, by rw [hdecId, substAt]; simp only [heqd, Bool.false_eq_true, ↓reduceIte, hgt]⟩⟩
        · simp only [htv, Bool.false_eq_true, ↓reduceIte] at h
          have hneVar : (a.nodeAt id.toNat).tag ≠ tagVar := fun hc => by rw [hc] at htv; simp at htv
          have ha := hwf.acyclic id.toNat hid
          unfold NodeAcyclic at ha
          by_cases har0 : (tagArity (a.nodeAt id.toNat).tag == 0) = true
          · simp only [har0, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            have harEq : tagArity (a.nodeAt id.toNat).tag = 0 := beq_iff_eq.mp har0
            exact ⟨hwf, Extends.refl a, fun res hr => by
              cases hr
              exact ⟨hid, decode_rebuild_map (mapChildrenEq_substAt (a.decode val.toNat)) hwf hwf hid hid hneVar
                rfl (by omega) (by omega) (by omega) (by omega) (d := depth)⟩⟩
          · simp only [har0, Bool.false_eq_true, ↓reduceIte] at h
            have harPos0 : tagArity (a.nodeAt id.toNat).tag > 0 := by
              have : tagArity (a.nodeAt id.toNat).tag ≠ 0 := fun hc => by rw [hc] at har0; simp at har0
              omega
            have h0lt : (a.nodeAt id.toNat).c0.toNat < id.toNat := ha.1 harPos0
            simp only [h0lt, ↓reduceDIte] at h
            cases hr0 : substAtFastSmall a (a.nodeAt id.toNat).c0 val (depth + (tagBinders (a.nodeAt id.toNat).tag).1) (budget - 1) with
            | error e => rw [hr0] at h; cases h
            | ok p0 =>
              rcases p0 with ⟨a1, r1, opt0⟩
              rw [hr0] at h
              obtain ⟨hwf1, hext1, hopt0⟩ := ih _ h0lt _ rfl a val _ _ a1 r1 opt0 hwf (Nat.lt_trans h0lt hid) hval hr0
              cases opt0 with
              | none =>
                simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                exact ⟨hwf1, hext1, fun _ hr => by cases hr⟩
              | some c0' =>
                dsimp only at h
                obtain ⟨hc0lt, hd0⟩ := hopt0 c0' rfl
                by_cases har1 : (tagArity (a.nodeAt id.toNat).tag == 1) = true
                · simp only [har1, ↓reduceIte] at h
                  have harEq : tagArity (a.nodeAt id.toNat).tag = 1 := beq_iff_eq.mp har1
                  cases hrb : rebuildIfChanged a1 id (a.nodeAt id.toNat) c0' (a.nodeAt id.toNat).c1
                      (a.nodeAt id.toNat).c2 (a.nodeAt id.toNat).c3 with
                  | error e => rw [hrb] at h; cases h
                  | ok pr =>
                    rcases pr with ⟨a2, res2⟩
                    rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl⟩
                    obtain ⟨hwf2, hext2, hres2lt, hnode2⟩ := rebuild_node_eq hwf1 hext1 hid hrb
                    exact ⟨hwf2, hext1.trans hext2, fun res hr => by
                      cases hr
                      exact ⟨hres2lt, decode_rebuild_map (mapChildrenEq_substAt (a.decode val.toNat)) hwf hwf2 hid hres2lt hneVar hnode2
                        (fun _ => by rw [decode_extends hext2 _ hc0lt]; exact hd0)
                        (by omega) (by omega) (by omega) (d := depth)⟩⟩
                · simp only [har1, Bool.false_eq_true, ↓reduceIte] at h
                  have harPos1 : tagArity (a.nodeAt id.toNat).tag > 1 := by
                    have : tagArity (a.nodeAt id.toNat).tag ≠ 1 := fun hc => by rw [hc] at har1; simp at har1
                    omega
                  have h1lt : (a.nodeAt id.toNat).c1.toNat < id.toNat := ha.2.1 harPos1
                  simp only [h1lt, ↓reduceDIte] at h
                  cases hr1 : substAtFastSmall a1 (a.nodeAt id.toNat).c1 val (depth + (tagBinders (a.nodeAt id.toNat).tag).2.1) r1 with
                  | error e => rw [hr1] at h; cases h
                  | ok p1 =>
                    rcases p1 with ⟨a2, r2, opt1⟩
                    rw [hr1] at h
                    obtain ⟨hwf2, hext2, hopt1⟩ := ih _ h1lt _ rfl a1 val _ _ a2 r2 opt1
                      hwf1 (Nat.lt_of_lt_of_le (Nat.lt_trans h1lt hid) hext1.sizeLe) (Nat.lt_of_lt_of_le hval hext1.sizeLe) hr1
                    have hext02 := hext1.trans hext2
                    cases opt1 with
                    | none =>
                      simp only [Except.ok.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl, rfl⟩
                      exact ⟨hwf2, hext02, fun _ hr => by cases hr⟩
                    | some c1' =>
                      dsimp only at h
                      obtain ⟨hc1lt, hd1⟩ := hopt1 c1' rfl
                      rw [decode_extends hext1 _ (Nat.lt_trans h1lt hid), decode_extends hext1 _ hval] at hd1
                      by_cases har2 : (tagArity (a.nodeAt id.toNat).tag == 2) = true
                      · simp only [har2, ↓reduceIte] at h
                        have harEq : tagArity (a.nodeAt id.toNat).tag = 2 := beq_iff_eq.mp har2
                        cases hrb : rebuildIfChanged a2 id (a.nodeAt id.toNat) c0' c1'
                            (a.nodeAt id.toNat).c2 (a.nodeAt id.toNat).c3 with
                        | error e => rw [hrb] at h; cases h
                        | ok pr =>
                          rcases pr with ⟨a3, res3⟩
                          rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl, rfl⟩
                          obtain ⟨hwf3, hext3, hres3lt, hnode3⟩ := rebuild_node_eq hwf2 hext02 hid hrb
                          exact ⟨hwf3, hext02.trans hext3, fun res hr => by
                            cases hr
                            exact ⟨hres3lt, decode_rebuild_map (mapChildrenEq_substAt (a.decode val.toNat)) hwf hwf3 hid hres3lt hneVar hnode3
                              (fun _ => by rw [decode_extends (hext2.trans hext3) _ hc0lt]; exact hd0)
                              (fun _ => by rw [decode_extends hext3 _ hc1lt]; exact hd1)
                              (by omega) (by omega) (d := depth)⟩⟩
                      · simp only [har2, Bool.false_eq_true, ↓reduceIte] at h
                        have harPos2 : tagArity (a.nodeAt id.toNat).tag > 2 := by
                          have : tagArity (a.nodeAt id.toNat).tag ≠ 2 := fun hc => by rw [hc] at har2; simp at har2
                          omega
                        have h2lt : (a.nodeAt id.toNat).c2.toNat < id.toNat := ha.2.2.1 harPos2
                        simp only [h2lt, ↓reduceDIte] at h
                        cases hr2 : substAtFastSmall a2 (a.nodeAt id.toNat).c2 val (depth + (tagBinders (a.nodeAt id.toNat).tag).2.2.1) r2 with
                        | error e => rw [hr2] at h; cases h
                        | ok p2 =>
                          rcases p2 with ⟨a3, r3, opt2⟩
                          rw [hr2] at h
                          obtain ⟨hwf3, hext3, hopt2⟩ := ih _ h2lt _ rfl a2 val _ _ a3 r3 opt2
                            hwf2 (Nat.lt_of_lt_of_le (Nat.lt_trans h2lt hid) hext02.sizeLe) (Nat.lt_of_lt_of_le hval hext02.sizeLe) hr2
                          have hext03 := hext02.trans hext3
                          cases opt2 with
                          | none =>
                            simp only [Except.ok.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, rfl, rfl⟩
                            exact ⟨hwf3, hext03, fun _ hr => by cases hr⟩
                          | some c2' =>
                            dsimp only at h
                            obtain ⟨hc2lt, hd2⟩ := hopt2 c2' rfl
                            rw [decode_extends hext02 _ (Nat.lt_trans h2lt hid), decode_extends hext02 _ hval] at hd2
                            by_cases har3 : (tagArity (a.nodeAt id.toNat).tag == 3) = true
                            · simp only [har3, ↓reduceIte] at h
                              have harEq : tagArity (a.nodeAt id.toNat).tag = 3 := beq_iff_eq.mp har3
                              cases hrb : rebuildIfChanged a3 id (a.nodeAt id.toNat) c0' c1' c2'
                                  (a.nodeAt id.toNat).c3 with
                              | error e => rw [hrb] at h; cases h
                              | ok pr =>
                                rcases pr with ⟨a4, res4⟩
                                rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                                rcases h with ⟨rfl, rfl, rfl⟩
                                obtain ⟨hwf4, hext4, hres4lt, hnode4⟩ := rebuild_node_eq hwf3 hext03 hid hrb
                                exact ⟨hwf4, hext03.trans hext4, fun res hr => by
                                  cases hr
                                  exact ⟨hres4lt, decode_rebuild_map (mapChildrenEq_substAt (a.decode val.toNat)) hwf hwf4 hid hres4lt hneVar hnode4
                                    (fun _ => by rw [decode_extends (hext2.trans (hext3.trans hext4)) _ hc0lt]; exact hd0)
                                    (fun _ => by rw [decode_extends (hext3.trans hext4) _ hc1lt]; exact hd1)
                                    (fun _ => by rw [decode_extends hext4 _ hc2lt]; exact hd2)
                                    (by omega) (d := depth)⟩⟩
                            · simp only [har3, Bool.false_eq_true, ↓reduceIte] at h
                              have harPos3 : tagArity (a.nodeAt id.toNat).tag > 3 := by
                                have : tagArity (a.nodeAt id.toNat).tag ≠ 3 := fun hc => by rw [hc] at har3; simp at har3
                                omega
                              have h3lt : (a.nodeAt id.toNat).c3.toNat < id.toNat := ha.2.2.2 harPos3
                              simp only [h3lt, ↓reduceDIte] at h
                              cases hr3 : substAtFastSmall a3 (a.nodeAt id.toNat).c3 val (depth + (tagBinders (a.nodeAt id.toNat).tag).2.2.2) r3 with
                              | error e => rw [hr3] at h; cases h
                              | ok p3 =>
                                rcases p3 with ⟨a4, r4, opt3⟩
                                rw [hr3] at h
                                obtain ⟨hwf4, hext4, hopt3⟩ := ih _ h3lt _ rfl a3 val _ _ a4 r4 opt3
                                  hwf3 (Nat.lt_of_lt_of_le (Nat.lt_trans h3lt hid) hext03.sizeLe) (Nat.lt_of_lt_of_le hval hext03.sizeLe) hr3
                                have hext04 := hext03.trans hext4
                                cases opt3 with
                                | none =>
                                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                                  rcases h with ⟨rfl, rfl, rfl⟩
                                  exact ⟨hwf4, hext04, fun _ hr => by cases hr⟩
                                | some c3' =>
                                  dsimp only at h
                                  obtain ⟨hc3lt, hd3⟩ := hopt3 c3' rfl
                                  rw [decode_extends hext03 _ (Nat.lt_trans h3lt hid), decode_extends hext03 _ hval] at hd3
                                  cases hrb : rebuildIfChanged a4 id (a.nodeAt id.toNat) c0' c1' c2' c3' with
                                  | error e => rw [hrb] at h; cases h
                                  | ok pr =>
                                    rcases pr with ⟨a5, res5⟩
                                    rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                                    rcases h with ⟨rfl, rfl, rfl⟩
                                    obtain ⟨hwf5, hext5, hres5lt, hnode5⟩ := rebuild_node_eq hwf4 hext04 hid hrb
                                    exact ⟨hwf5, hext04.trans hext5, fun res hr => by
                                      cases hr
                                      exact ⟨hres5lt, decode_rebuild_map (mapChildrenEq_substAt (a.decode val.toNat)) hwf hwf5 hid hres5lt hneVar hnode5
                                        (fun _ => by rw [decode_extends (hext2.trans (hext3.trans (hext4.trans hext5))) _ hc0lt]; exact hd0)
                                        (fun _ => by rw [decode_extends (hext3.trans (hext4.trans hext5)) _ hc1lt]; exact hd1)
                                        (fun _ => by rw [decode_extends (hext4.trans hext5) _ hc2lt]; exact hd2)
                                        (fun _ => by rw [decode_extends hext5 _ hc3lt]; exact hd3) (d := depth)⟩⟩

theorem substAtFast_spec {a a' : Arena} {id val res : NodeId} {depth : Nat}
    (hwf : a.WF) (hid : id.toNat < a.size) (hval : val.toNat < a.size)
    (h : substAtFast a id val depth = .ok (a', res)) :
    a'.WF ∧ a.Extends a' ∧ res.toNat < a'.size ∧
    a'.decode res.toNat = substAt (a.decode id.toNat) (a.decode val.toNat) depth := by
  unfold substAtFast at h
  by_cases hsc : (a.looseAt id.toNat != looseUnknown && decide ((a.looseAt id.toNat).toNat ≤ depth)) = true
  · simp only [hsc, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hsc
    exact ⟨hwf, Extends.refl a, hid,
      (substAt_noop _ _ depth (Nat.le_trans (hwf.looseValid id.toNat hid hsc.1) hsc.2)).symm⟩
  · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases hsm : substAtFastSmall a id val depth 16 with
      | error e => rw [hsm] at h; cases h
      | ok ps =>
        rcases ps with ⟨a1, rem, opt⟩
        rw [hsm] at h
        obtain ⟨hwf1, hext1, hopt⟩ := substAtFastSmall_spec id a val depth 16 a1 rem opt hwf hid hval hsm
        cases opt with
        | some r1 =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hr1, hdec1⟩ := hopt r1 rfl
          exact ⟨hwf1, hext1, hr1, hdec1⟩
        | none =>
          dsimp only at h
          cases haux : substAtFastAux a1 id val depth {} {} with
          | error e => rw [haux] at h; cases h
          | ok p =>
            rcases p with ⟨a2, r2, m2, l2⟩
            rw [haux] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            obtain ⟨hwf2, hext2, hr2, _, hdec2⟩ :=
              substAtFastAux_spec id a1 val depth {} {} a2 r2 m2 l2 hwf1
                (Nat.lt_of_lt_of_le hid hext1.sizeLe) (Nat.lt_of_lt_of_le hval hext1.sizeLe)
                ⟨fun _ _ hm => by simp at hm, fun _ _ hl => by simp at hl⟩ haux
            rw [decode_extends hext1 _ hid, decode_extends hext1 _ hval] at hdec2
            exact ⟨hwf2, hext1.trans hext2, hr2, hdec2⟩
    · cases haux : substAtFastAux a id val depth {} {} with
      | error e => rw [haux] at h; cases h
      | ok p =>
        rcases p with ⟨a2, r2, m2, l2⟩
        rw [haux] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hwf2, hext2, hr2, _, hdec2⟩ :=
          substAtFastAux_spec id a val depth {} {} a2 r2 m2 l2 hwf hid hval
            ⟨fun _ _ hm => by simp at hm, fun _ _ hl => by simp at hl⟩ haux
        exact ⟨hwf2, hext2, hr2, hdec2⟩

theorem substFast_spec {a a' : Arena} {id val res : NodeId}
    (hwf : a.WF) (hid : id.toNat < a.size) (hval : val.toNat < a.size)
    (h : substFast a id val = .ok (a', res)) :
    a'.WF ∧ a.Extends a' ∧ res.toNat < a'.size ∧
    a'.decode res.toNat = subst (a.decode id.toNat) (a.decode val.toNat) :=
  substAtFast_spec hwf hid hval h

-- ============================================================================
-- Section 5: `substManyExpr` and `substManyFast`
-- ============================================================================

/-- Pure specification of simultaneous multi-argument substitution (`vals` outermost-first). -/
def substManyExpr (e : Expr) (vals : Array Expr) (depth : Nat := 0) : Expr :=
  let m := vals.size
  if m == 0 then e else
  match e with
  | .var i =>
    if i < depth then .var i
    else if hlt : i - depth < m then lift (vals[m - 1 - (i - depth)]'(by omega)) depth 0
    else .var (i - m)
  | .const _ | .sort _ | .unit _ | .triv _ | .empty _ | .nat | .zero | .natLit _ | .sEmpty _ => e
  | .pi a b => .pi (substManyExpr a vals depth) (substManyExpr b vals (depth + 1))
  | .lam a b => .lam (substManyExpr a vals depth) (substManyExpr b vals (depth + 1))
  | .app f a => .app (substManyExpr f vals depth) (substManyExpr a vals depth)
  | .sigma a b => .sigma (substManyExpr a vals depth) (substManyExpr b vals (depth + 1))
  | .pair at_ bt a b =>
      .pair (substManyExpr at_ vals depth) (substManyExpr bt vals (depth + 1))
        (substManyExpr a vals depth) (substManyExpr b vals depth)
  | .fst p => .fst (substManyExpr p vals depth)
  | .snd p => .snd (substManyExpr p vals depth)
  | .elimEmpty m s => .elimEmpty (substManyExpr m vals (depth + 1)) (substManyExpr s vals depth)
  | .sum a b => .sum (substManyExpr a vals depth) (substManyExpr b vals depth)
  | .inl a b x => .inl (substManyExpr a vals depth) (substManyExpr b vals depth) (substManyExpr x vals depth)
  | .inr a b y => .inr (substManyExpr a vals depth) (substManyExpr b vals depth) (substManyExpr y vals depth)
  | .case m cl cr s =>
      .case (substManyExpr m vals (depth + 1)) (substManyExpr cl vals (depth + 1))
        (substManyExpr cr vals (depth + 1)) (substManyExpr s vals depth)
  | .succ n => .succ (substManyExpr n vals depth)
  | .elimNat m b st s =>
      .elimNat (substManyExpr m vals (depth + 1)) (substManyExpr b vals depth)
        (substManyExpr st vals (depth + 2)) (substManyExpr s vals depth)
  | .id t a b => .id (substManyExpr t vals depth) (substManyExpr a vals depth) (substManyExpr b vals depth)
  | .refl t a => .refl (substManyExpr t vals depth) (substManyExpr a vals depth)
  | .j m b eq => .j (substManyExpr m vals (depth + 2)) (substManyExpr b vals depth) (substManyExpr eq vals depth)
  | .sEq t a b => .sEq (substManyExpr t vals depth) (substManyExpr a vals depth) (substManyExpr b vals depth)
  | .sRefl t a => .sRefl (substManyExpr t vals depth) (substManyExpr a vals depth)
  | .elimSEmpty m s => .elimSEmpty (substManyExpr m vals (depth + 1)) (substManyExpr s vals depth)
  | .squash a => .squash (substManyExpr a vals depth)
  | .mkSquash t a => .mkSquash (substManyExpr t vals depth) (substManyExpr a vals depth)
  | .elimSquash m c s =>
      .elimSquash (substManyExpr m vals (depth + 1)) (substManyExpr c vals (depth + 1)) (substManyExpr s vals depth)
  | .unsquashEmpty s => .unsquashEmpty (substManyExpr s vals depth)
  | .w s p => .w (substManyExpr s vals depth) (substManyExpr p vals (depth + 1))
  | .sup s p a cs =>
      .sup (substManyExpr s vals depth) (substManyExpr p vals (depth + 1))
        (substManyExpr a vals depth) (substManyExpr cs vals depth)
  | .elimW m st s =>
      .elimW (substManyExpr m vals (depth + 1)) (substManyExpr st vals (depth + 3)) (substManyExpr s vals depth)
  | .wf l s n => .wf l (substManyExpr s vals depth) (substManyExpr n vals (depth + 1))
  | .supf l s n a cs =>
      .supf l (substManyExpr s vals depth) (substManyExpr n vals (depth + 1))
        (substManyExpr a vals depth) (substManyExpr cs vals depth)
  | .elimWf m st s =>
      .elimWf (substManyExpr m vals (depth + 1)) (substManyExpr st vals (depth + 3)) (substManyExpr s vals depth)

theorem substManyExpr_empty (e : Expr) (d : Nat) : substManyExpr e #[] d = e := by
  unfold substManyExpr; simp

theorem substManyExpr_noop (e : Expr) (vals : Array Expr) (d : Nat) (h : looseBvars e ≤ d) :
    substManyExpr e vals d = e := by
  by_cases hm : vals.size = 0
  · unfold substManyExpr; simp [hm]
  · have hne : (vals.size == 0) = false := by simp [hm]
    induction e generalizing d with
    | var i =>
      simp only [looseBvars] at h
      unfold substManyExpr
      simp only [hne, Bool.false_eq_true, ↓reduceIte, show i < d by omega]
    | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
      unfold substManyExpr; simp [hne]
    | _ =>
      simp only [looseBvars, Nat.max_le] at h
      unfold substManyExpr
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      all_goals congr 1 <;> first | (apply_assumption; omega) | rfl

private theorem substManyExpr_singleton (e v : Expr) (d : Nat) :
    substManyExpr e #[v] d = substAt e v d := by
  have h10 : ((#[v] : Array Expr).size == 0) = false := rfl
  induction e generalizing d with
  | var i =>
    unfold substManyExpr substAt
    simp only [h10, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : i < d
    · have hne : (i == d) = false := by simp; omega
      have hgt : ¬ (i > d) := by omega
      simp [hlt, hne, hgt]
    · by_cases heq : i = d
      · subst heq; simp
      · have hgt : i > d := by omega
        have hne : (i == d) = false := by simp; omega
        have hnot : ¬ (i - d < 1) := by omega
        simp [hlt, hnot, hne, hgt]
  | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
    unfold substManyExpr substAt; simp
  | _ =>
    unfold substManyExpr
    simp only [h10, Bool.false_eq_true, ↓reduceIte, substAt]
    all_goals congr 1 <;> apply_assumption

/-- Fundamental spine-batching identity: pushing an argument `v` onto `vals`
    corresponds to applying one outer `substAt _ v d` after `substManyExpr _ vals (d + 1)`. -/
theorem substManyExpr_push (e : Expr) (vals : Array Expr) (v : Expr) (d : Nat) :
    substManyExpr e (vals.push v) d = substAt (substManyExpr e vals (d + 1)) v d := by
  have hneP : ((vals.push v).size == 0) = false := by simp
  by_cases hm : vals.size = 0
  · have hempty : vals = #[] := by cases vals with | mk l => cases l <;> simp_all
    subst hempty
    rw [substManyExpr_empty]
    exact substManyExpr_singleton e v d
  · have hne : (vals.size == 0) = false := by simp [hm]
    induction e generalizing d with
    | var i =>
      unfold substManyExpr
      have hneP' : (vals.size + 1 == 0) = false := by simp
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Array.size_push, hneP']
      by_cases hlt : i < d
      · have hlt1 : i < d + 1 := by omega
        have hne1 : (i == d) = false := by simp; omega
        have hgt1 : ¬ (i > d) := by omega
        simp [hlt, hlt1, substAt, hne1, hgt1]
      · by_cases heq : i = d
        · subst heq
          have hlt1 : i < i + 1 := by omega
          simp [hlt1, substAt]
        · have hgt : ¬ (i < d + 1) := by omega
          by_cases hltP : i - d < vals.size + 1
          · have hltV : i - (d + 1) < vals.size := by omega
            have hidx1 : vals.size + 1 - 1 - (i - d) = vals.size - 1 - (i - (d + 1)) := by omega
            have hidxLt : vals.size - 1 - (i - (d + 1)) < vals.size := by omega
            simp only [hlt, hgt, hltP, hltV, ↓reduceIte, ↓reduceDIte]
            rw [Array.getElem_push_lt (by omega)]
            simp only [hidx1]
            have hsub := substAt_lift_same vals[vals.size - 1 - (i - (d + 1))] v (d + 1) d 0 (by omega) (by omega)
            simpa using hsub.symm
          · have hgtV : ¬ (i - (d + 1) < vals.size) := by omega
            have hneD : (i - vals.size == d) = false := by simp; omega
            have hgtD : i - vals.size > d := by omega
            simp only [hlt, hgt, hltP, hgtV, ↓reduceIte, ↓reduceDIte, substAt, hneD, hgtD, Bool.false_eq_true]
            congr 1
    | const _ | sort _ | unit _ | triv _ | empty _ | nat | zero | natLit _ | sEmpty _ =>
      unfold substManyExpr; simp [hne, substAt]
    | _ =>
      unfold substManyExpr
      simp only [hneP, hne, Bool.false_eq_true, ↓reduceIte, substAt]
      all_goals congr 1 <;> apply_assumption

private theorem mapChildrenEq_substMany (vals : Array Expr) :
    mapChildrenEq (fun e d => substManyExpr e vals d) := by
  by_cases hm : vals.size = 0
  · have he : vals = #[] := by cases vals with | mk l => cases l <;> simp_all
    subst he
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intros <;> simp [substManyExpr_empty]
  · have hne : (vals.size == 0) = false := by simp [hm]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intros <;> (conv => lhs; unfold substManyExpr; simp only [hne, Bool.false_eq_true, ↓reduceIte])

private structure SubstManyMemoInv (a : Arena) (valsE : Array Expr)
    (memo : Std.HashMap (UInt32 × Nat) UInt32) (lifted : Std.HashMap (Nat × Nat) UInt32) : Prop where
  hmemo : ∀ (k : UInt32 × Nat) (res : UInt32), memo[k]? = some res →
    k.1.toNat < a.size ∧ res.toNat < a.size ∧
    a.decode res.toNat = substManyExpr (a.decode k.1.toNat) valsE k.2
  hlifted : ∀ (p : Nat × Nat) (lv : UInt32), lifted[p]? = some lv →
    ∃ hlt : p.1 < valsE.size, lv.toNat < a.size ∧ a.decode lv.toNat = lift valsE[p.1] p.2 0

private theorem substManyMemoInv_extends {a a' : Arena} {valsE : Array Expr}
    {memo : Std.HashMap (UInt32 × Nat) UInt32} {lifted : Std.HashMap (Nat × Nat) UInt32}
    (hext : a.Extends a') (hinv : SubstManyMemoInv a valsE memo lifted) :
    SubstManyMemoInv a' valsE memo lifted := by
  refine ⟨fun k res hget => ?_, fun p lv hget => ?_⟩
  · obtain ⟨hk, hr, hdec⟩ := hinv.hmemo k res hget
    exact ⟨Nat.lt_of_lt_of_le hk hext.sizeLe, Nat.lt_of_lt_of_le hr hext.sizeLe, by
      rw [decode_extends hext _ hr, decode_extends hext _ hk]; exact hdec⟩
  · obtain ⟨hlt, hlv, hdec⟩ := hinv.hlifted p lv hget
    exact ⟨hlt, Nat.lt_of_lt_of_le hlv hext.sizeLe, by rw [decode_extends hext _ hlv]; exact hdec⟩

private theorem substManyMemoInv_insert {a : Arena} {valsE : Array Expr}
    {memo : Std.HashMap (UInt32 × Nat) UInt32} {lifted : Std.HashMap (Nat × Nat) UInt32}
    (hinv : SubstManyMemoInv a valsE memo lifted) {id res : NodeId} {d : Nat}
    (hid : id.toNat < a.size) (hres : res.toNat < a.size)
    (hdec : a.decode res.toNat = substManyExpr (a.decode id.toNat) valsE d) :
    SubstManyMemoInv a valsE (memo.insert (id, d) res) lifted := by
  refine ⟨fun k r hget => ?_, hinv.hlifted⟩
  rw [Std.HashMap.getElem?_insert] at hget
  by_cases hbeq : ((id, d) == k) = true
  · simp only [hbeq, ↓reduceIte, Option.some.injEq] at hget
    have hk : (id, d) = k := beq_iff_eq.mp hbeq
    subst hk; subst hget; exact ⟨hid, hres, hdec⟩
  · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hget
    exact hinv.hmemo k r hget

private theorem substManyMemoInv_insertBoth {a : Arena} {valsE : Array Expr}
    {memo : Std.HashMap (UInt32 × Nat) UInt32} {lifted : Std.HashMap (Nat × Nat) UInt32}
    (hinv : SubstManyMemoInv a valsE memo lifted) {id lv : NodeId} {vi d : Nat}
    (hvi : vi < valsE.size) (hid : id.toNat < a.size) (hlv : lv.toNat < a.size)
    (hdec : a.decode lv.toNat = substManyExpr (a.decode id.toNat) valsE d)
    (hlift : a.decode lv.toNat = lift valsE[vi] d 0) :
    SubstManyMemoInv a valsE (memo.insert (id, d) lv) (lifted.insert (vi, d) lv) := by
  refine ⟨(substManyMemoInv_insert hinv hid hlv hdec).hmemo, fun p lv' hget => ?_⟩
  rw [Std.HashMap.getElem?_insert] at hget
  by_cases hbeq : ((vi, d) == p) = true
  · simp only [hbeq, ↓reduceIte, Option.some.injEq] at hget
    have hp : (vi, d) = p := beq_iff_eq.mp hbeq
    subst hp; subst hget; exact ⟨hvi, hlv, hlift⟩
  · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hget
    exact hinv.hlifted p lv' hget

private theorem map_decode_extends {a a' : Arena} (hext : a.Extends a') (vals : Array NodeId)
    (hvals : ∀ (j : Nat) (hj : j < vals.size), vals[j].toNat < a.size) :
    vals.map (fun v => a'.decode v.toNat) = vals.map (fun v => a.decode v.toNat) := by
  apply Array.ext
  · simp
  · intro j hj1 hj2
    simp only [Array.getElem_map]
    exact decode_extends hext _ (hvals j (by simpa using hj1))

theorem substManyFastAux_spec :
    ∀ (id : NodeId) (a : Arena) (vals : Array NodeId) (depth : Nat)
      (memo : Std.HashMap (UInt32 × Nat) UInt32) (lifted : Std.HashMap (Nat × Nat) UInt32)
      (a' : Arena) (res : NodeId)
      (memo' : Std.HashMap (UInt32 × Nat) UInt32) (lifted' : Std.HashMap (Nat × Nat) UInt32),
      a.WF → id.toNat < a.size →
      (∀ (j : Nat) (hj : j < vals.size), vals[j].toNat < a.size) →
      SubstManyMemoInv a (vals.map (fun v => a.decode v.toNat)) memo lifted →
      substManyFastAux a id vals depth memo lifted = .ok (a', res, memo', lifted') →
      a'.WF ∧ a.Extends a' ∧ res.toNat < a'.size ∧
      SubstManyMemoInv a' (vals.map (fun v => a.decode v.toNat)) memo' lifted' ∧
      a'.decode res.toNat = substManyExpr (a.decode id.toNat) (vals.map (fun v => a.decode v.toNat)) depth := by
  intro id
  induction hnat : id.toNat using Nat.strongRecOn generalizing id with
  | ind k ih =>
    intro a vals depth memo lifted a' res memo' lifted' hwf hid hvals hinv h
    subst hnat
    unfold substManyFastAux at h
    by_cases hm0 : (vals.size == 0) = true
    · simp only [hm0, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      have hsz0 : (vals.map (fun v => a.decode v.toNat)).size = 0 := by
        simp [beq_iff_eq.mp hm0]
      exact ⟨hwf, Extends.refl a, hid, hinv, by unfold substManyExpr; simp [hsz0]⟩
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at h
      have hmNe : vals.size ≠ 0 := fun hc => by rw [hc] at hm0; simp at hm0
      by_cases hsc : (a.looseAt id.toNat != looseUnknown && decide ((a.looseAt id.toNat).toNat ≤ depth)) = true
      · simp only [hsc, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hsc
        exact ⟨hwf, Extends.refl a, hid, hinv,
          (substManyExpr_noop _ _ depth (Nat.le_trans (hwf.looseValid id.toNat hid hsc.1) hsc.2)).symm⟩
      · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h
        cases hm : memo[(id, depth)]? with
        | some r =>
          rw [hm] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          obtain ⟨_, hr, hdec⟩ := hinv.hmemo (id, depth) r hm
          exact ⟨hwf, Extends.refl a, hr, hinv, hdec⟩
        | none =>
          rw [hm] at h; dsimp only at h
          by_cases htv : ((a.nodeAt id.toNat).tag == tagVar) = true
          · simp only [htv, ↓reduceIte] at h
            have htag : (a.nodeAt id.toNat).tag = tagVar := beq_iff_eq.mp htv
            have hdecId : a.decode id.toNat = .var (a.nodeAt id.toNat).aux.toNat := by
              rw [decode_of_nodeAt hwf hid, htag]; rfl
            by_cases hltD : (a.nodeAt id.toNat).aux.toNat < depth
            · simp only [hltD, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              have hGoal : a.decode id.toNat = substManyExpr (a.decode id.toNat) (vals.map (fun v => a.decode v.toNat)) depth := by
                rw [hdecId]; unfold substManyExpr; simp [hm0, hltD]
              exact ⟨hwf, Extends.refl a, hid, substManyMemoInv_insert hinv hid hid hGoal, hGoal⟩
            · simp only [hltD, ↓reduceIte] at h
              by_cases hltM : (a.nodeAt id.toNat).aux.toNat - depth < vals.size
              · simp only [hltM, ↓reduceDIte] at h
                let vi := vals.size - 1 - ((a.nodeAt id.toNat).aux.toNat - depth)
                have hvi : vi < vals.size := by omega
                have hviM : vi < (vals.map (fun v => a.decode v.toNat)).size := by simp; exact hvi
                split at h
                · rename_i hfast
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl, rfl⟩
                  have hvlt := hvals vi hvi
                  have hliftEq : a.decode (vals[vi]'hvi).toNat = lift (vals.map (fun v => a.decode v.toNat))[vi] depth 0 := by
                    simp only [Array.getElem_map]
                    rcases Bool.or_eq_true _ _ |>.mp hfast with hd0 | hcl
                    · have hd0' : depth = 0 := beq_iff_eq.mp hd0; subst hd0'; exact (lift_zero _ _).symm
                    · unfold isClosed at hcl
                      have hlz : a.looseAt (vals[vi]'hvi).toNat = 0 := beq_iff_eq.mp hcl
                      have hne : a.looseAt (vals[vi]'hvi).toNat ≠ looseUnknown := by rw [hlz]; decide
                      have hlb := hwf.looseValid (vals[vi]'hvi).toNat hvlt hne
                      rw [hlz] at hlb
                      exact (lift_noop _ depth 0 (by simpa using hlb)).symm
                  have hGoal : a.decode (vals[vi]'hvi).toNat = substManyExpr (a.decode id.toNat) (vals.map (fun v => a.decode v.toNat)) depth := by
                    rw [hdecId]; unfold substManyExpr
                    simp only [Array.size_map, hm0, Bool.false_eq_true, ↓reduceIte, hltD, hltM, ↓reduceDIte]
                    exact hliftEq
                  exact ⟨hwf, Extends.refl a, hvlt, substManyMemoInv_insert hinv hid hvlt hGoal, hGoal⟩
                · cases hl : lifted[(vi, depth)]? with
                  | some lv =>
                    rw [hl] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl, rfl⟩
                    obtain ⟨_, hlv, hdlv⟩ := hinv.hlifted (vi, depth) lv hl
                    have hGoal : a.decode lv.toNat = substManyExpr (a.decode id.toNat) (vals.map (fun v => a.decode v.toNat)) depth := by
                      rw [hdecId]; unfold substManyExpr
                      simp only [Array.size_map, hm0, Bool.false_eq_true, ↓reduceIte, hltD, hltM, ↓reduceDIte]
                      exact hdlv
                    exact ⟨hwf, Extends.refl a, hlv, substManyMemoInv_insert hinv hid hlv hGoal, hGoal⟩
                  | none =>
                    rw [hl] at h; dsimp only at h
                    cases hlf : liftFast a (vals[vi]'hvi) depth 0 with
                    | error e => rw [hlf] at h; cases h
                    | ok pl =>
                      rcases pl with ⟨a1, lv⟩
                      rw [hlf] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl, rfl, rfl⟩
                      obtain ⟨hwf1, hext1, hlv, hdlv⟩ := liftFast_spec hwf (hvals vi hvi) hlf
                      have hdlv' : a1.decode lv.toNat = lift (vals.map (fun v => a.decode v.toNat))[vi] depth 0 := by
                        simpa [Array.getElem_map] using hdlv
                      have hGoal : a1.decode lv.toNat = substManyExpr (a.decode id.toNat) (vals.map (fun v => a.decode v.toNat)) depth := by
                        rw [hdecId]; unfold substManyExpr
                        simp only [Array.size_map, hm0, Bool.false_eq_true, ↓reduceIte, hltD, hltM, ↓reduceDIte]
                        exact hdlv'
                      exact ⟨hwf1, hext1, hlv,
                        substManyMemoInv_insertBoth (substManyMemoInv_extends hext1 hinv) hviM
                          (Nat.lt_of_lt_of_le hid hext1.sizeLe) hlv
                          (by rw [decode_extends hext1 _ hid]; exact hGoal) hdlv', hGoal⟩
              · simp only [hltM, ↓reduceDIte] at h
                cases hmv : a.mkVar ((a.nodeAt id.toNat).aux.toNat - vals.size) with
                | error e => rw [hmv] at h; cases h
                | ok pv =>
                  rcases pv with ⟨a1, r1⟩
                  rw [hmv] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl, rfl⟩
                  obtain ⟨hwf1, hext1, hr1, hd1⟩ := mkVar_spec hwf hmv
                  have hGoal : a1.decode r1.toNat = substManyExpr (a.decode id.toNat) (vals.map (fun v => a.decode v.toNat)) depth := by
                    rw [hd1, hdecId]; unfold substManyExpr
                    simp [Array.size_map, hm0, hltD, hltM]
                  exact ⟨hwf1, hext1, hr1,
                    substManyMemoInv_insert (substManyMemoInv_extends hext1 hinv)
                      (Nat.lt_of_lt_of_le hid hext1.sizeLe) hr1
                      (by rw [decode_extends hext1 _ hid]; exact hGoal), hGoal⟩
          · simp only [htv, Bool.false_eq_true, ↓reduceIte] at h
            have hneVar : (a.nodeAt id.toNat).tag ≠ tagVar := by
              intro hc; rw [hc] at htv; simp at htv
            have ha := hwf.acyclic id.toNat hid
            unfold NodeAcyclic at ha
            by_cases har0 : (tagArity (a.nodeAt id.toNat).tag == 0) = true
            · simp only [har0, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              have harEq : tagArity (a.nodeAt id.toNat).tag = 0 := beq_iff_eq.mp har0
              have hGoal := decode_rebuild_map (mapChildrenEq_substMany (vals.map (fun v => a.decode v.toNat)))
                hwf hwf hid hid hneVar rfl (by omega) (by omega) (by omega) (by omega) (d := depth)
              exact ⟨hwf, Extends.refl a, hid, substManyMemoInv_insert hinv hid hid hGoal, hGoal⟩
            · simp only [har0, Bool.false_eq_true, ↓reduceIte] at h
              have harPos0 : tagArity (a.nodeAt id.toNat).tag > 0 := by
                have : tagArity (a.nodeAt id.toNat).tag ≠ 0 := fun hc => by rw [hc] at har0; simp at har0
                omega
              have h0lt : (a.nodeAt id.toNat).c0.toNat < id.toNat := ha.1 harPos0
              simp only [h0lt, ↓reduceDIte] at h
              cases hr0 : substManyFastAux a (a.nodeAt id.toNat).c0 vals (depth + (tagBinders (a.nodeAt id.toNat).tag).1) memo lifted with
              | error e => rw [hr0] at h; cases h
              | ok p0 =>
                rcases p0 with ⟨a1, c0', m1, l1⟩
                rw [hr0] at h; dsimp only at h
                obtain ⟨hwf1, hext1, hc0lt, hm1, hd0⟩ := ih _ h0lt _ rfl a vals _ memo lifted a1 c0' m1 l1
                  hwf (Nat.lt_trans h0lt hid) hvals hinv hr0
                by_cases har1 : (tagArity (a.nodeAt id.toNat).tag == 1) = true
                · simp only [har1, ↓reduceIte] at h
                  have harEq : tagArity (a.nodeAt id.toNat).tag = 1 := beq_iff_eq.mp har1
                  cases hrb : rebuildIfChanged a1 id (a.nodeAt id.toNat) c0' (a.nodeAt id.toNat).c1
                      (a.nodeAt id.toNat).c2 (a.nodeAt id.toNat).c3 with
                  | error e => rw [hrb] at h; cases h
                  | ok pr =>
                    rcases pr with ⟨a2, r2⟩
                    rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl, rfl⟩
                    obtain ⟨hwf2, hext2, hr2lt, hnode2⟩ := rebuild_node_eq hwf1 hext1 hid hrb
                    have hext02 := hext1.trans hext2
                    have hGoal := decode_rebuild_map (mapChildrenEq_substMany (vals.map (fun v => a.decode v.toNat)))
                      hwf hwf2 hid hr2lt hneVar hnode2
                      (fun _ => by rw [decode_extends hext2 _ hc0lt]; exact hd0)
                      (by omega) (by omega) (by omega) (d := depth)
                    exact ⟨hwf2, hext02, hr2lt,
                      substManyMemoInv_insert (substManyMemoInv_extends hext2 hm1)
                        (Nat.lt_of_lt_of_le hid hext02.sizeLe) hr2lt
                        (by rw [decode_extends hext02 _ hid]; exact hGoal), hGoal⟩
                · simp only [har1, Bool.false_eq_true, ↓reduceIte] at h
                  have harPos1 : tagArity (a.nodeAt id.toNat).tag > 1 := by
                    have : tagArity (a.nodeAt id.toNat).tag ≠ 1 := fun hc => by rw [hc] at har1; simp at har1
                    omega
                  have h1lt : (a.nodeAt id.toNat).c1.toNat < id.toNat := ha.2.1 harPos1
                  simp only [h1lt, ↓reduceDIte] at h
                  cases hr1 : substManyFastAux a1 (a.nodeAt id.toNat).c1 vals (depth + (tagBinders (a.nodeAt id.toNat).tag).2.1) m1 l1 with
                  | error e => rw [hr1] at h; cases h
                  | ok p1 =>
                    rcases p1 with ⟨a2, c1', m2, l2⟩
                    rw [hr1] at h; dsimp only at h
                    have hm1' : SubstManyMemoInv a1 (vals.map (fun v => a1.decode v.toNat)) m1 l1 := by
                      rw [map_decode_extends hext1 vals hvals]; exact hm1
                    obtain ⟨hwf2, hext2, hc1lt, hm2, hd1⟩ := ih _ h1lt _ rfl a1 vals _ m1 l1 a2 c1' m2 l2
                      hwf1 (Nat.lt_of_lt_of_le (Nat.lt_trans h1lt hid) hext1.sizeLe)
                      (fun j hj => Nat.lt_of_lt_of_le (hvals j hj) hext1.sizeLe) hm1' hr1
                    have hext02 := hext1.trans hext2
                    rw [decode_extends hext1 _ (Nat.lt_trans h1lt hid), map_decode_extends hext1 vals hvals] at hd1
                    rw [map_decode_extends hext1 vals hvals] at hm2
                    by_cases har2 : (tagArity (a.nodeAt id.toNat).tag == 2) = true
                    · simp only [har2, ↓reduceIte] at h
                      have harEq : tagArity (a.nodeAt id.toNat).tag = 2 := beq_iff_eq.mp har2
                      cases hrb : rebuildIfChanged a2 id (a.nodeAt id.toNat) c0' c1'
                          (a.nodeAt id.toNat).c2 (a.nodeAt id.toNat).c3 with
                      | error e => rw [hrb] at h; cases h
                      | ok pr =>
                        rcases pr with ⟨a3, r3⟩
                        rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl, rfl, rfl⟩
                        obtain ⟨hwf3, hext3, hr3lt, hnode3⟩ := rebuild_node_eq hwf2 hext02 hid hrb
                        have hext03 := hext02.trans hext3
                        have hGoal := decode_rebuild_map (mapChildrenEq_substMany (vals.map (fun v => a.decode v.toNat)))
                          hwf hwf3 hid hr3lt hneVar hnode3
                          (fun _ => by rw [decode_extends (hext2.trans hext3) _ hc0lt]; exact hd0)
                          (fun _ => by rw [decode_extends hext3 _ hc1lt]; exact hd1)
                          (by omega) (by omega) (d := depth)
                        exact ⟨hwf3, hext03, hr3lt,
                          substManyMemoInv_insert (substManyMemoInv_extends hext3 hm2)
                            (Nat.lt_of_lt_of_le hid hext03.sizeLe) hr3lt
                            (by rw [decode_extends hext03 _ hid]; exact hGoal), hGoal⟩
                    · simp only [har2, Bool.false_eq_true, ↓reduceIte] at h
                      have harPos2 : tagArity (a.nodeAt id.toNat).tag > 2 := by
                        have : tagArity (a.nodeAt id.toNat).tag ≠ 2 := fun hc => by rw [hc] at har2; simp at har2
                        omega
                      have h2lt : (a.nodeAt id.toNat).c2.toNat < id.toNat := ha.2.2.1 harPos2
                      simp only [h2lt, ↓reduceDIte] at h
                      cases hr2 : substManyFastAux a2 (a.nodeAt id.toNat).c2 vals (depth + (tagBinders (a.nodeAt id.toNat).tag).2.2.1) m2 l2 with
                      | error e => rw [hr2] at h; cases h
                      | ok p2 =>
                        rcases p2 with ⟨a3, c2', m3, l3⟩
                        rw [hr2] at h; dsimp only at h
                        have hm2' : SubstManyMemoInv a2 (vals.map (fun v => a2.decode v.toNat)) m2 l2 := by
                          rw [map_decode_extends hext02 vals hvals]; exact hm2
                        obtain ⟨hwf3, hext3, hc2lt, hm3, hd2⟩ := ih _ h2lt _ rfl a2 vals _ m2 l2 a3 c2' m3 l3
                          hwf2 (Nat.lt_of_lt_of_le (Nat.lt_trans h2lt hid) hext02.sizeLe)
                          (fun j hj => Nat.lt_of_lt_of_le (hvals j hj) hext02.sizeLe) hm2' hr2
                        have hext03 := hext02.trans hext3
                        rw [decode_extends hext02 _ (Nat.lt_trans h2lt hid), map_decode_extends hext02 vals hvals] at hd2
                        rw [map_decode_extends hext02 vals hvals] at hm3
                        by_cases har3 : (tagArity (a.nodeAt id.toNat).tag == 3) = true
                        · simp only [har3, ↓reduceIte] at h
                          have harEq : tagArity (a.nodeAt id.toNat).tag = 3 := beq_iff_eq.mp har3
                          cases hrb : rebuildIfChanged a3 id (a.nodeAt id.toNat) c0' c1' c2'
                              (a.nodeAt id.toNat).c3 with
                          | error e => rw [hrb] at h; cases h
                          | ok pr =>
                            rcases pr with ⟨a4, r4⟩
                            rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, rfl, rfl, rfl⟩
                            obtain ⟨hwf4, hext4, hr4lt, hnode4⟩ := rebuild_node_eq hwf3 hext03 hid hrb
                            have hext04 := hext03.trans hext4
                            have hGoal := decode_rebuild_map (mapChildrenEq_substMany (vals.map (fun v => a.decode v.toNat)))
                              hwf hwf4 hid hr4lt hneVar hnode4
                              (fun _ => by rw [decode_extends (hext2.trans (hext3.trans hext4)) _ hc0lt]; exact hd0)
                              (fun _ => by rw [decode_extends (hext3.trans hext4) _ hc1lt]; exact hd1)
                              (fun _ => by rw [decode_extends hext4 _ hc2lt]; exact hd2)
                              (by omega) (d := depth)
                            exact ⟨hwf4, hext04, hr4lt,
                              substManyMemoInv_insert (substManyMemoInv_extends hext4 hm3)
                                (Nat.lt_of_lt_of_le hid hext04.sizeLe) hr4lt
                                (by rw [decode_extends hext04 _ hid]; exact hGoal), hGoal⟩
                        · simp only [har3, Bool.false_eq_true, ↓reduceIte] at h
                          have harPos3 : tagArity (a.nodeAt id.toNat).tag > 3 := by
                            have : tagArity (a.nodeAt id.toNat).tag ≠ 3 := fun hc => by rw [hc] at har3; simp at har3
                            omega
                          have h3lt : (a.nodeAt id.toNat).c3.toNat < id.toNat := ha.2.2.2 harPos3
                          simp only [h3lt, ↓reduceDIte] at h
                          cases hr3 : substManyFastAux a3 (a.nodeAt id.toNat).c3 vals (depth + (tagBinders (a.nodeAt id.toNat).tag).2.2.2) m3 l3 with
                          | error e => rw [hr3] at h; cases h
                          | ok p3 =>
                            rcases p3 with ⟨a4, c3', m4, l4⟩
                            rw [hr3] at h; dsimp only at h
                            have hm3' : SubstManyMemoInv a3 (vals.map (fun v => a3.decode v.toNat)) m3 l3 := by
                              rw [map_decode_extends hext03 vals hvals]; exact hm3
                            obtain ⟨hwf4, hext4, hc3lt, hm4, hd3⟩ := ih _ h3lt _ rfl a3 vals _ m3 l3 a4 c3' m4 l4
                              hwf3 (Nat.lt_of_lt_of_le (Nat.lt_trans h3lt hid) hext03.sizeLe)
                              (fun j hj => Nat.lt_of_lt_of_le (hvals j hj) hext03.sizeLe) hm3' hr3
                            have hext04 := hext03.trans hext4
                            rw [decode_extends hext03 _ (Nat.lt_trans h3lt hid), map_decode_extends hext03 vals hvals] at hd3
                            rw [map_decode_extends hext03 vals hvals] at hm4
                            cases hrb : rebuildIfChanged a4 id (a.nodeAt id.toNat) c0' c1' c2' c3' with
                            | error e => rw [hrb] at h; cases h
                            | ok pr =>
                              rcases pr with ⟨a5, r5⟩
                              rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                              rcases h with ⟨rfl, rfl, rfl, rfl⟩
                              obtain ⟨hwf5, hext5, hr5lt, hnode5⟩ := rebuild_node_eq hwf4 hext04 hid hrb
                              have hext05 := hext04.trans hext5
                              have hGoal := decode_rebuild_map (mapChildrenEq_substMany (vals.map (fun v => a.decode v.toNat)))
                                hwf hwf5 hid hr5lt hneVar hnode5
                                (fun _ => by rw [decode_extends (hext2.trans (hext3.trans (hext4.trans hext5))) _ hc0lt]; exact hd0)
                                (fun _ => by rw [decode_extends (hext3.trans (hext4.trans hext5)) _ hc1lt]; exact hd1)
                                (fun _ => by rw [decode_extends (hext4.trans hext5) _ hc2lt]; exact hd2)
                                (fun _ => by rw [decode_extends hext5 _ hc3lt]; exact hd3) (d := depth)
                              exact ⟨hwf5, hext05, hr5lt,
                                substManyMemoInv_insert (substManyMemoInv_extends hext5 hm4)
                                  (Nat.lt_of_lt_of_le hid hext05.sizeLe) hr5lt
                                  (by rw [decode_extends hext05 _ hid]; exact hGoal), hGoal⟩

private theorem substManyFastSmall_spec :
    ∀ (id : NodeId) (a : Arena) (vals : Array NodeId) (depth budget : Nat)
      (a' : Arena) (rem : Nat) (resOpt : Option NodeId),
      a.WF → id.toNat < a.size →
      (∀ (j : Nat) (hj : j < vals.size), vals[j].toNat < a.size) →
      substManyFastSmall a id vals depth budget = .ok (a', rem, resOpt) →
      a'.WF ∧ a.Extends a' ∧
      ∀ res, resOpt = some res → res.toNat < a'.size ∧
        a'.decode res.toNat = substManyExpr (a.decode id.toNat) (vals.map (fun v => a.decode v.toNat)) depth := by
  intro id
  induction hnat : id.toNat using Nat.strongRecOn generalizing id with
  | ind k ih =>
    intro a vals depth budget a' rem resOpt hwf hid hvals h
    subst hnat
    unfold substManyFastSmall at h
    by_cases hm0 : (vals.size == 0) = true
    · simp only [hm0, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have hsz : vals.size = 0 := beq_iff_eq.mp hm0
      exact ⟨hwf, Extends.refl a, fun res hr => by
        cases hr; exact ⟨hid, by unfold substManyExpr; simp [hsz]⟩⟩
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hsc : (a.looseAt id.toNat != looseUnknown && decide ((a.looseAt id.toNat).toNat ≤ depth)) = true
      · simp only [hsc, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hsc
        exact ⟨hwf, Extends.refl a, fun res hr => by
          cases hr
          exact ⟨hid, (substManyExpr_noop _ _ depth (Nat.le_trans (hwf.looseValid id.toNat hid hsc.1) hsc.2)).symm⟩⟩
      · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hbz : (budget == 0) = true
        · simp only [hbz, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨hwf, Extends.refl a, fun _ hr => by cases hr⟩
        · simp only [hbz, Bool.false_eq_true, ↓reduceIte] at h
          by_cases htv : ((a.nodeAt id.toNat).tag == tagVar) = true
          · simp only [htv, ↓reduceIte] at h
            have htag : (a.nodeAt id.toNat).tag = tagVar := beq_iff_eq.mp htv
            have hdecId : a.decode id.toNat = .var (a.nodeAt id.toNat).aux.toNat := by
              rw [decode_of_nodeAt hwf hid, htag]; rfl
            by_cases hltD : (a.nodeAt id.toNat).aux.toNat < depth
            · simp only [hltD, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              exact ⟨hwf, Extends.refl a, fun res hr => by
                cases hr; exact ⟨hid, by rw [hdecId]; unfold substManyExpr; simp [hm0, hltD]⟩⟩
            · simp only [hltD, ↓reduceIte] at h
              by_cases hltM : (a.nodeAt id.toNat).aux.toNat - depth < vals.size
              · simp only [hltM, ↓reduceDIte] at h
                let vi := vals.size - 1 - ((a.nodeAt id.toNat).aux.toNat - depth)
                have hvi : vi < vals.size := by omega
                have hviM : vi < (vals.map (fun v => a.decode v.toNat)).size := by simp; exact hvi
                split at h
                · rename_i hfast
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl⟩
                  have hvlt := hvals vi hvi
                  have hliftEq : a.decode (vals[vi]'hvi).toNat = lift (vals.map (fun v => a.decode v.toNat))[vi] depth 0 := by
                    simp only [Array.getElem_map]
                    rcases Bool.or_eq_true _ _ |>.mp hfast with hd0 | hcl
                    · have hd0' : depth = 0 := beq_iff_eq.mp hd0; subst hd0'; exact (lift_zero _ _).symm
                    · unfold isClosed at hcl
                      have hlz : a.looseAt (vals[vi]'hvi).toNat = 0 := beq_iff_eq.mp hcl
                      have hne : a.looseAt (vals[vi]'hvi).toNat ≠ looseUnknown := by rw [hlz]; decide
                      have hlb := hwf.looseValid (vals[vi]'hvi).toNat hvlt hne
                      rw [hlz] at hlb
                      exact (lift_noop _ depth 0 (by simpa using hlb)).symm
                  exact ⟨hwf, Extends.refl a, fun res hr => by
                    cases hr
                    refine ⟨hvlt, ?_⟩
                    rw [hdecId]; unfold substManyExpr
                    simp only [Array.size_map, hm0, Bool.false_eq_true, ↓reduceIte, hltD, hltM, ↓reduceDIte]
                    exact hliftEq⟩
                · cases hlf : liftFast a (vals[vi]'hvi) depth 0 with
                  | error e => rw [hlf] at h; cases h
                  | ok pl =>
                    rcases pl with ⟨a1, lv⟩
                    rw [hlf] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl⟩
                    obtain ⟨hwf1, hext1, hlv, hdlv⟩ := liftFast_spec hwf (hvals vi hvi) hlf
                    have hdlv' : a1.decode lv.toNat = lift (vals.map (fun v => a.decode v.toNat))[vi] depth 0 := by
                      simpa [Array.getElem_map] using hdlv
                    exact ⟨hwf1, hext1, fun res hr => by
                      cases hr
                      refine ⟨hlv, ?_⟩
                      rw [hdecId]; unfold substManyExpr
                      simp only [Array.size_map, hm0, Bool.false_eq_true, ↓reduceIte, hltD, hltM, ↓reduceDIte]
                      exact hdlv'⟩
              · simp only [hltM, ↓reduceDIte] at h
                cases hmv : a.mkVar ((a.nodeAt id.toNat).aux.toNat - vals.size) with
                | error e => rw [hmv] at h; cases h
                | ok pv =>
                  rcases pv with ⟨a1, r1⟩
                  rw [hmv] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl⟩
                  obtain ⟨hwf1, hext1, hr1, hd1⟩ := mkVar_spec hwf hmv
                  exact ⟨hwf1, hext1, fun res hr => by
                    cases hr
                    exact ⟨hr1, by rw [hd1, hdecId]; unfold substManyExpr; simp [Array.size_map, hm0, hltD, hltM]⟩⟩
          · simp only [htv, Bool.false_eq_true, ↓reduceIte] at h
            have hneVar : (a.nodeAt id.toNat).tag ≠ tagVar := fun hc => by rw [hc] at htv; simp at htv
            have ha := hwf.acyclic id.toNat hid
            unfold NodeAcyclic at ha
            by_cases har0 : (tagArity (a.nodeAt id.toNat).tag == 0) = true
            · simp only [har0, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              have harEq : tagArity (a.nodeAt id.toNat).tag = 0 := beq_iff_eq.mp har0
              exact ⟨hwf, Extends.refl a, fun res hr => by
                cases hr
                exact ⟨hid, decode_rebuild_map (mapChildrenEq_substMany (vals.map (fun v => a.decode v.toNat))) hwf hwf hid hid hneVar
                  rfl (by omega) (by omega) (by omega) (by omega) (d := depth)⟩⟩
            · simp only [har0, Bool.false_eq_true, ↓reduceIte] at h
              have harPos0 : tagArity (a.nodeAt id.toNat).tag > 0 := by
                have : tagArity (a.nodeAt id.toNat).tag ≠ 0 := fun hc => by rw [hc] at har0; simp at har0
                omega
              have h0lt : (a.nodeAt id.toNat).c0.toNat < id.toNat := ha.1 harPos0
              simp only [h0lt, ↓reduceDIte] at h
              cases hr0 : substManyFastSmall a (a.nodeAt id.toNat).c0 vals (depth + (tagBinders (a.nodeAt id.toNat).tag).1) (budget - 1) with
              | error e => rw [hr0] at h; cases h
              | ok p0 =>
                rcases p0 with ⟨a1, r1, opt0⟩
                rw [hr0] at h
                obtain ⟨hwf1, hext1, hopt0⟩ := ih _ h0lt _ rfl a vals _ _ a1 r1 opt0 hwf (Nat.lt_trans h0lt hid) hvals hr0
                cases opt0 with
                | none =>
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl⟩
                  exact ⟨hwf1, hext1, fun _ hr => by cases hr⟩
                | some c0' =>
                  dsimp only at h
                  obtain ⟨hc0lt, hd0⟩ := hopt0 c0' rfl
                  by_cases har1 : (tagArity (a.nodeAt id.toNat).tag == 1) = true
                  · simp only [har1, ↓reduceIte] at h
                    have harEq : tagArity (a.nodeAt id.toNat).tag = 1 := beq_iff_eq.mp har1
                    cases hrb : rebuildIfChanged a1 id (a.nodeAt id.toNat) c0' (a.nodeAt id.toNat).c1
                        (a.nodeAt id.toNat).c2 (a.nodeAt id.toNat).c3 with
                    | error e => rw [hrb] at h; cases h
                    | ok pr =>
                      rcases pr with ⟨a2, res2⟩
                      rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl, rfl⟩
                      obtain ⟨hwf2, hext2, hres2lt, hnode2⟩ := rebuild_node_eq hwf1 hext1 hid hrb
                      exact ⟨hwf2, hext1.trans hext2, fun res hr => by
                        cases hr
                        exact ⟨hres2lt, decode_rebuild_map (mapChildrenEq_substMany (vals.map (fun v => a.decode v.toNat))) hwf hwf2 hid hres2lt hneVar hnode2
                          (fun _ => by rw [decode_extends hext2 _ hc0lt]; exact hd0)
                          (by omega) (by omega) (by omega) (d := depth)⟩⟩
                  · simp only [har1, Bool.false_eq_true, ↓reduceIte] at h
                    have harPos1 : tagArity (a.nodeAt id.toNat).tag > 1 := by
                      have : tagArity (a.nodeAt id.toNat).tag ≠ 1 := fun hc => by rw [hc] at har1; simp at har1
                      omega
                    have h1lt : (a.nodeAt id.toNat).c1.toNat < id.toNat := ha.2.1 harPos1
                    simp only [h1lt, ↓reduceDIte] at h
                    have hvals1 : ∀ (j : Nat) (hj : j < vals.size), vals[j].toNat < a1.size :=
                      fun j hj => Nat.lt_of_lt_of_le (hvals j hj) hext1.sizeLe
                    have hmap1 : vals.map (fun v => a1.decode v.toNat) = vals.map (fun v => a.decode v.toNat) := by
                      apply Array.ext; · simp
                      · intro j hj1 hj2; simp only [Array.getElem_map]
                        exact decode_extends hext1 _ (hvals j (by simpa using hj1))
                    cases hr1 : substManyFastSmall a1 (a.nodeAt id.toNat).c1 vals (depth + (tagBinders (a.nodeAt id.toNat).tag).2.1) r1 with
                    | error e => rw [hr1] at h; cases h
                    | ok p1 =>
                      rcases p1 with ⟨a2, r2, opt1⟩
                      rw [hr1] at h
                      obtain ⟨hwf2, hext2, hopt1⟩ := ih _ h1lt _ rfl a1 vals _ _ a2 r2 opt1
                        hwf1 (Nat.lt_of_lt_of_le (Nat.lt_trans h1lt hid) hext1.sizeLe) hvals1 hr1
                      have hext02 := hext1.trans hext2
                      cases opt1 with
                      | none =>
                        simp only [Except.ok.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl, rfl⟩
                        exact ⟨hwf2, hext02, fun _ hr => by cases hr⟩
                      | some c1' =>
                        dsimp only at h
                        obtain ⟨hc1lt, hd1⟩ := hopt1 c1' rfl
                        rw [decode_extends hext1 _ (Nat.lt_trans h1lt hid), hmap1] at hd1
                        by_cases har2 : (tagArity (a.nodeAt id.toNat).tag == 2) = true
                        · simp only [har2, ↓reduceIte] at h
                          have harEq : tagArity (a.nodeAt id.toNat).tag = 2 := beq_iff_eq.mp har2
                          cases hrb : rebuildIfChanged a2 id (a.nodeAt id.toNat) c0' c1'
                              (a.nodeAt id.toNat).c2 (a.nodeAt id.toNat).c3 with
                          | error e => rw [hrb] at h; cases h
                          | ok pr =>
                            rcases pr with ⟨a3, res3⟩
                            rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, rfl, rfl⟩
                            obtain ⟨hwf3, hext3, hres3lt, hnode3⟩ := rebuild_node_eq hwf2 hext02 hid hrb
                            exact ⟨hwf3, hext02.trans hext3, fun res hr => by
                              cases hr
                              exact ⟨hres3lt, decode_rebuild_map (mapChildrenEq_substMany (vals.map (fun v => a.decode v.toNat))) hwf hwf3 hid hres3lt hneVar hnode3
                                (fun _ => by rw [decode_extends (hext2.trans hext3) _ hc0lt]; exact hd0)
                                (fun _ => by rw [decode_extends hext3 _ hc1lt]; exact hd1)
                                (by omega) (by omega) (d := depth)⟩⟩
                        · simp only [har2, Bool.false_eq_true, ↓reduceIte] at h
                          have harPos2 : tagArity (a.nodeAt id.toNat).tag > 2 := by
                            have : tagArity (a.nodeAt id.toNat).tag ≠ 2 := fun hc => by rw [hc] at har2; simp at har2
                            omega
                          have h2lt : (a.nodeAt id.toNat).c2.toNat < id.toNat := ha.2.2.1 harPos2
                          simp only [h2lt, ↓reduceDIte] at h
                          have hvals2 : ∀ (j : Nat) (hj : j < vals.size), vals[j].toNat < a2.size :=
                            fun j hj => Nat.lt_of_lt_of_le (hvals j hj) hext02.sizeLe
                          have hmap2 : vals.map (fun v => a2.decode v.toNat) = vals.map (fun v => a.decode v.toNat) := by
                            apply Array.ext; · simp
                            · intro j hj1 hj2; simp only [Array.getElem_map]
                              exact decode_extends hext02 _ (hvals j (by simpa using hj1))
                          cases hr2 : substManyFastSmall a2 (a.nodeAt id.toNat).c2 vals (depth + (tagBinders (a.nodeAt id.toNat).tag).2.2.1) r2 with
                          | error e => rw [hr2] at h; cases h
                          | ok p2 =>
                            rcases p2 with ⟨a3, r3, opt2⟩
                            rw [hr2] at h
                            obtain ⟨hwf3, hext3, hopt2⟩ := ih _ h2lt _ rfl a2 vals _ _ a3 r3 opt2
                              hwf2 (Nat.lt_of_lt_of_le (Nat.lt_trans h2lt hid) hext02.sizeLe) hvals2 hr2
                            have hext03 := hext02.trans hext3
                            cases opt2 with
                            | none =>
                              simp only [Except.ok.injEq, Prod.mk.injEq] at h
                              rcases h with ⟨rfl, rfl, rfl⟩
                              exact ⟨hwf3, hext03, fun _ hr => by cases hr⟩
                            | some c2' =>
                              dsimp only at h
                              obtain ⟨hc2lt, hd2⟩ := hopt2 c2' rfl
                              rw [decode_extends hext02 _ (Nat.lt_trans h2lt hid), hmap2] at hd2
                              by_cases har3 : (tagArity (a.nodeAt id.toNat).tag == 3) = true
                              · simp only [har3, ↓reduceIte] at h
                                have harEq : tagArity (a.nodeAt id.toNat).tag = 3 := beq_iff_eq.mp har3
                                cases hrb : rebuildIfChanged a3 id (a.nodeAt id.toNat) c0' c1' c2'
                                    (a.nodeAt id.toNat).c3 with
                                | error e => rw [hrb] at h; cases h
                                | ok pr =>
                                  rcases pr with ⟨a4, res4⟩
                                  rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                                  rcases h with ⟨rfl, rfl, rfl⟩
                                  obtain ⟨hwf4, hext4, hres4lt, hnode4⟩ := rebuild_node_eq hwf3 hext03 hid hrb
                                  exact ⟨hwf4, hext03.trans hext4, fun res hr => by
                                    cases hr
                                    exact ⟨hres4lt, decode_rebuild_map (mapChildrenEq_substMany (vals.map (fun v => a.decode v.toNat))) hwf hwf4 hid hres4lt hneVar hnode4
                                      (fun _ => by rw [decode_extends (hext2.trans (hext3.trans hext4)) _ hc0lt]; exact hd0)
                                      (fun _ => by rw [decode_extends (hext3.trans hext4) _ hc1lt]; exact hd1)
                                      (fun _ => by rw [decode_extends hext4 _ hc2lt]; exact hd2)
                                      (by omega) (d := depth)⟩⟩
                              · simp only [har3, Bool.false_eq_true, ↓reduceIte] at h
                                have harPos3 : tagArity (a.nodeAt id.toNat).tag > 3 := by
                                  have : tagArity (a.nodeAt id.toNat).tag ≠ 3 := fun hc => by rw [hc] at har3; simp at har3
                                  omega
                                have h3lt : (a.nodeAt id.toNat).c3.toNat < id.toNat := ha.2.2.2 harPos3
                                simp only [h3lt, ↓reduceDIte] at h
                                have hvals3 : ∀ (j : Nat) (hj : j < vals.size), vals[j].toNat < a3.size :=
                                  fun j hj => Nat.lt_of_lt_of_le (hvals j hj) hext03.sizeLe
                                have hmap3 : vals.map (fun v => a3.decode v.toNat) = vals.map (fun v => a.decode v.toNat) := by
                                  apply Array.ext; · simp
                                  · intro j hj1 hj2; simp only [Array.getElem_map]
                                    exact decode_extends hext03 _ (hvals j (by simpa using hj1))
                                cases hr3 : substManyFastSmall a3 (a.nodeAt id.toNat).c3 vals (depth + (tagBinders (a.nodeAt id.toNat).tag).2.2.2) r3 with
                                | error e => rw [hr3] at h; cases h
                                | ok p3 =>
                                  rcases p3 with ⟨a4, r4, opt3⟩
                                  rw [hr3] at h
                                  obtain ⟨hwf4, hext4, hopt3⟩ := ih _ h3lt _ rfl a3 vals _ _ a4 r4 opt3
                                    hwf3 (Nat.lt_of_lt_of_le (Nat.lt_trans h3lt hid) hext03.sizeLe) hvals3 hr3
                                  have hext04 := hext03.trans hext4
                                  cases opt3 with
                                  | none =>
                                    simp only [Except.ok.injEq, Prod.mk.injEq] at h
                                    rcases h with ⟨rfl, rfl, rfl⟩
                                    exact ⟨hwf4, hext04, fun _ hr => by cases hr⟩
                                  | some c3' =>
                                    dsimp only at h
                                    obtain ⟨hc3lt, hd3⟩ := hopt3 c3' rfl
                                    rw [decode_extends hext03 _ (Nat.lt_trans h3lt hid), hmap3] at hd3
                                    cases hrb : rebuildIfChanged a4 id (a.nodeAt id.toNat) c0' c1' c2' c3' with
                                    | error e => rw [hrb] at h; cases h
                                    | ok pr =>
                                      rcases pr with ⟨a5, res5⟩
                                      rw [hrb] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                                      rcases h with ⟨rfl, rfl, rfl⟩
                                      obtain ⟨hwf5, hext5, hres5lt, hnode5⟩ := rebuild_node_eq hwf4 hext04 hid hrb
                                      exact ⟨hwf5, hext04.trans hext5, fun res hr => by
                                        cases hr
                                        exact ⟨hres5lt, decode_rebuild_map (mapChildrenEq_substMany (vals.map (fun v => a.decode v.toNat))) hwf hwf5 hid hres5lt hneVar hnode5
                                          (fun _ => by rw [decode_extends (hext2.trans (hext3.trans (hext4.trans hext5))) _ hc0lt]; exact hd0)
                                          (fun _ => by rw [decode_extends (hext3.trans (hext4.trans hext5)) _ hc1lt]; exact hd1)
                                          (fun _ => by rw [decode_extends (hext4.trans hext5) _ hc2lt]; exact hd2)
                                          (fun _ => by rw [decode_extends hext5 _ hc3lt]; exact hd3) (d := depth)⟩⟩

theorem substManyFast_spec {a a' : Arena} {id res : NodeId} {vals : Array NodeId}
    (hwf : a.WF) (hid : id.toNat < a.size)
    (hvals : ∀ (j : Nat) (hj : j < vals.size), vals[j].toNat < a.size)
    (h : substManyFast a id vals = .ok (a', res)) :
    a'.WF ∧ a.Extends a' ∧ res.toNat < a'.size ∧
    a'.decode res.toNat = substManyExpr (a.decode id.toNat) (vals.map (fun v => a.decode v.toNat)) 0 := by
  unfold substManyFast at h
  by_cases hemp : vals.isEmpty = true
  · simp only [hemp, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hsz : vals.size = 0 := by simpa [Array.isEmpty] using hemp
    exact ⟨hwf, Extends.refl a, hid, by unfold substManyExpr; simp [hsz]⟩
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h1 : (vals.size == 1) = true
    · simp only [h1, ↓reduceDIte] at h
      have hsz1 : vals.size = 1 := beq_iff_eq.mp h1
      obtain ⟨hwf1, hext1, hr1, hd1⟩ := substFast_spec hwf hid (hvals 0 (by omega)) h
      refine ⟨hwf1, hext1, hr1, ?_⟩
      have hmap : vals.map (fun v => a.decode v.toNat) = (#[]).push (a.decode (vals[0]'(by omega)).toNat) := by
        apply Array.ext
        · simp [hsz1]
        · intro j hj1 hj2
          have hj0 : j = 0 := by simp at hj2; omega
          subst hj0; simp
      rw [hmap, substManyExpr_push, substManyExpr_empty]
      exact hd1
    · simp only [h1, Bool.false_eq_true, ↓reduceDIte] at h
      by_cases hcl : (a.looseAt id.toNat != looseUnknown && ((a.looseAt id.toNat).toNat == 0)) = true
      · simp only [hcl, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcl
        have hlb := hwf.looseValid id.toNat hid hcl.1
        rw [hcl.2] at hlb
        exact ⟨hwf, Extends.refl a, hid, (substManyExpr_noop _ _ 0 hlb).symm⟩
      · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · cases hsm : substManyFastSmall a id vals 0 16 with
          | error e => rw [hsm] at h; cases h
          | ok ps =>
            rcases ps with ⟨a1, rem, opt⟩
            rw [hsm] at h
            obtain ⟨hwf1, hext1, hopt⟩ := substManyFastSmall_spec id a vals 0 16 a1 rem opt hwf hid hvals hsm
            cases opt with
            | some r1 =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨hr1, hd1⟩ := hopt r1 rfl
              exact ⟨hwf1, hext1, hr1, hd1⟩
            | none =>
              dsimp only at h
              have hvals1 : ∀ (j : Nat) (hj : j < vals.size), vals[j].toNat < a1.size :=
                fun j hj => Nat.lt_of_lt_of_le (hvals j hj) hext1.sizeLe
              have hmap1 : vals.map (fun v => a1.decode v.toNat) = vals.map (fun v => a.decode v.toNat) := by
                apply Array.ext; · simp
                · intro j hj1 hj2; simp only [Array.getElem_map]
                  exact decode_extends hext1 _ (hvals j (by simpa using hj1))
              cases haux : substManyFastAux a1 id vals 0 {} {} with
              | error e => rw [haux] at h; cases h
              | ok p =>
                rcases p with ⟨a2, r2, m2, l2⟩
                rw [haux] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                obtain ⟨hwf2, hext2, hr2, _, hd2⟩ :=
                  substManyFastAux_spec id a1 vals 0 {} {} a2 r2 m2 l2 hwf1
                    (Nat.lt_of_lt_of_le hid hext1.sizeLe) hvals1
                    ⟨fun _ _ hm => by simp at hm, fun _ _ hl => by simp at hl⟩ haux
                rw [decode_extends hext1 _ hid, hmap1] at hd2
                exact ⟨hwf2, hext1.trans hext2, hr2, hd2⟩
        · cases haux : substManyFastAux a id vals 0 {} {} with
          | error e => rw [haux] at h; cases h
          | ok p =>
            rcases p with ⟨a2, r2, m2, l2⟩
            rw [haux] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            obtain ⟨hwf2, hext2, hr2, _, hd2⟩ :=
              substManyFastAux_spec id a vals 0 {} {} a2 r2 m2 l2 hwf hid hvals
                ⟨fun _ _ hm => by simp at hm, fun _ _ hl => by simp at hl⟩ haux
            exact ⟨hwf2, hext2, hr2, hd2⟩

theorem subst2Fast_spec {a a' : Arena} {id v1 v0 res : NodeId}
    (hwf : a.WF) (hid : id.toNat < a.size) (hv1 : v1.toNat < a.size) (hv0 : v0.toNat < a.size)
    (h : subst2Fast a id v1 v0 = .ok (a', res)) :
    a'.WF ∧ a.Extends a' ∧ res.toNat < a'.size ∧
    a'.decode res.toNat = subst2 (a.decode id.toNat) (a.decode v1.toNat) (a.decode v0.toNat) := by
  unfold subst2Fast at h
  have hvals : ∀ (j : Nat) (hj : j < (#[v1, v0] : Array NodeId).size), (#[v1, v0] : Array NodeId)[j].toNat < a.size := by
    intro j hj
    match j with
    | 0 => exact hv1
    | 1 => exact hv0
    | _ + 2 => simp at hj; omega
  obtain ⟨hwf', hext', hr', hd'⟩ := substManyFast_spec hwf hid hvals h
  refine ⟨hwf', hext', hr', ?_⟩
  have hmap : (#[v1, v0] : Array NodeId).map (fun v => a.decode v.toNat) =
      (((#[] : Array Expr).push (a.decode v1.toNat)).push (a.decode v0.toNat)) := by
    apply Array.ext
    · simp
    · intro j hj1 hj2
      match j with
      | 0 => simp
      | 1 => simp
      | _ + 2 => simp at hj1; omega
  rw [hmap, substManyExpr_push, substManyExpr_push, substManyExpr_empty] at hd'
  exact hd'

theorem subst3Fast_spec {a a' : Arena} {id v2 v1 v0 res : NodeId}
    (hwf : a.WF) (hid : id.toNat < a.size) (hv2 : v2.toNat < a.size)
    (hv1 : v1.toNat < a.size) (hv0 : v0.toNat < a.size)
    (h : subst3Fast a id v2 v1 v0 = .ok (a', res)) :
    a'.WF ∧ a.Extends a' ∧ res.toNat < a'.size ∧
    a'.decode res.toNat = subst3 (a.decode id.toNat) (a.decode v2.toNat) (a.decode v1.toNat) (a.decode v0.toNat) := by
  unfold subst3Fast at h
  have hvals : ∀ (j : Nat) (hj : j < (#[v2, v1, v0] : Array NodeId).size), (#[v2, v1, v0] : Array NodeId)[j].toNat < a.size := by
    intro j hj
    match j with
    | 0 => exact hv2
    | 1 => exact hv1
    | 2 => exact hv0
    | _ + 3 => simp at hj; omega
  obtain ⟨hwf', hext', hr', hd'⟩ := substManyFast_spec hwf hid hvals h
  refine ⟨hwf', hext', hr', ?_⟩
  have hmap : (#[v2, v1, v0] : Array NodeId).map (fun v => a.decode v.toNat) =
      ((((#[] : Array Expr).push (a.decode v2.toNat)).push (a.decode v1.toNat)).push (a.decode v0.toNat)) := by
    apply Array.ext
    · simp
    · intro j hj1 hj2
      match j with
      | 0 => simp
      | 1 => simp
      | 2 => simp
      | _ + 3 => simp at hj1; omega
  rw [hmap, substManyExpr_push, substManyExpr_push, substManyExpr_push, substManyExpr_empty] at hd'
  exact hd'

-- ============================================================================
-- Section 6: Derived `mkFinFast`, `mkVecFast`, `mkNthFast` specs
-- ============================================================================

private theorem bind_ok_inv {α β : Type} {x : Except Error α} {f : α → Except Error β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

theorem mkFinFast_spec {a a' : Arena} {len res : NodeId}
    (hwf : a.WF) (hlen : len.toNat < a.size) (h : mkFinFast a len = .ok (a', res)) :
    a'.WF ∧ a.Extends a' ∧ res.toNat < a'.size ∧ a'.decode res.toNat = mkFin (a.decode len.toNat) := by
  unfold mkFinFast at h
  obtain ⟨⟨a1, s0⟩, hs0, h⟩ := bind_ok_inv h
  obtain ⟨hwf1, he1, hs0lt, hds0⟩ := mkSort_spec hwf hs0
  obtain ⟨⟨a2, e0⟩, he0, h⟩ := bind_ok_inv h
  obtain ⟨hwf2, he2, he0lt, hde0⟩ := mkEmpty_spec hwf1 he0
  obtain ⟨⟨a3, u0⟩, hu0, h⟩ := bind_ok_inv h
  obtain ⟨hwf3, he3, hu0lt, hdu0⟩ := mkUnit_spec hwf2 hu0
  obtain ⟨⟨a4, v0⟩, hv0, h⟩ := bind_ok_inv h
  obtain ⟨hwf4, he4, hv0lt, hdv0⟩ := mkVar_spec hwf3 hv0
  obtain ⟨⟨a5, sm⟩, hsm, h⟩ := bind_ok_inv h
  obtain ⟨hwf5, he5, hsmlt, hdsm⟩ := mkSum_spec hwf4 (Nat.lt_of_lt_of_le hu0lt he4.sizeLe) hv0lt hsm
  have he15 := he2.trans (he3.trans (he4.trans he5))
  have he25 := he3.trans (he4.trans he5)
  have he05 := he1.trans he15
  obtain ⟨hwf6, he6, hr6, hd6⟩ := mkElimNat_spec hwf5
    (Nat.lt_of_lt_of_le hs0lt he15.sizeLe) (Nat.lt_of_lt_of_le he0lt he25.sizeLe)
    hsmlt (Nat.lt_of_lt_of_le hlen he05.sizeLe) h
  refine ⟨hwf6, he05.trans he6, hr6, ?_⟩
  rw [hd6, decode_extends he15 _ hs0lt, hds0, decode_extends he25 _ he0lt, hde0,
      hdsm, decode_extends he4 _ hu0lt, hdu0, hdv0, decode_extends he05 _ hlen]; rfl

theorem mkVecFast_spec {a a' : Arena} {l : Level} {elem len res : NodeId}
    (hwf : a.WF) (helem : elem.toNat < a.size) (hlen : len.toNat < a.size)
    (h : mkVecFast a l elem len = .ok (a', res)) :
    a'.WF ∧ a.Extends a' ∧ res.toNat < a'.size ∧
    a'.decode res.toNat = mkVec l (a.decode elem.toNat) (a.decode len.toNat) := by
  unfold mkVecFast at h
  obtain ⟨⟨a1, s⟩, hs, h⟩ := bind_ok_inv h
  obtain ⟨hwf1, he1, hslt, hds⟩ := mkSort_spec hwf hs
  obtain ⟨⟨a2, u⟩, hu, h⟩ := bind_ok_inv h
  obtain ⟨hwf2, he2, hult, hdu⟩ := mkUnit_spec hwf1 hu
  obtain ⟨⟨a3, el2⟩, hel2, h⟩ := bind_ok_inv h
  have he02 := he1.trans he2
  obtain ⟨hwf3, he3, hel2lt, hdel2⟩ := liftFast_spec hwf2 (Nat.lt_of_lt_of_le helem he02.sizeLe) hel2
  rw [decode_extends he02 _ helem] at hdel2
  obtain ⟨⟨a4, v1⟩, hv1, h⟩ := bind_ok_inv h
  obtain ⟨hwf4, he4, hv1lt, hdv1⟩ := mkVar_spec hwf3 hv1
  obtain ⟨⟨a5, sig⟩, hsig, h⟩ := bind_ok_inv h
  obtain ⟨hwf5, he5, hsiglt, hdsig⟩ := mkSigma_spec hwf4 (Nat.lt_of_lt_of_le hel2lt he4.sizeLe) hv1lt hsig
  have he15 := he2.trans (he3.trans (he4.trans he5))
  have he25 := he3.trans (he4.trans he5)
  have he05 := he1.trans he15
  obtain ⟨hwf6, he6, hr6, hd6⟩ := mkElimNat_spec hwf5
    (Nat.lt_of_lt_of_le hslt he15.sizeLe) (Nat.lt_of_lt_of_le hult he25.sizeLe)
    hsiglt (Nat.lt_of_lt_of_le hlen he05.sizeLe) h
  refine ⟨hwf6, he05.trans he6, hr6, ?_⟩
  rw [hd6, decode_extends he15 _ hslt, hds, decode_extends he25 _ hult, hdu,
      hdsig, decode_extends he4 _ hel2lt, hdel2, hdv1, decode_extends he05 _ hlen]; rfl

theorem mkNthFast_spec {a a' : Arena} {l : Level} {elem len cs idx res : NodeId}
    (hwf : a.WF) (helem : elem.toNat < a.size) (hlen : len.toNat < a.size)
    (hcs : cs.toNat < a.size) (hidx : idx.toNat < a.size)
    (h : mkNthFast a l elem len cs idx = .ok (a', res)) :
    a'.WF ∧ a.Extends a' ∧ res.toNat < a'.size ∧
    a'.decode res.toNat = mkNth l (a.decode elem.toNat) (a.decode len.toNat) (a.decode cs.toNat) (a.decode idx.toNat) := by
  unfold mkNthFast at h
  obtain ⟨⟨a1, v0⟩, hv0, h⟩ := bind_ok_inv h; obtain ⟨wf1, e1, v0l, dv0⟩ := mkVar_spec hwf hv0
  obtain ⟨⟨a2, v1⟩, hv1, h⟩ := bind_ok_inv h; obtain ⟨wf2, e2, v1l, dv1⟩ := mkVar_spec wf1 hv1
  obtain ⟨⟨a3, v2⟩, hv2, h⟩ := bind_ok_inv h; obtain ⟨wf3, e3, v2l, dv2⟩ := mkVar_spec wf2 hv2
  obtain ⟨⟨a4, v3⟩, hv3, h⟩ := bind_ok_inv h; obtain ⟨wf4, e4, v3l, dv3⟩ := mkVar_spec wf3 hv3
  obtain ⟨⟨a5, z⟩, hz, h⟩ := bind_ok_inv h; obtain ⟨wf5, e5, zl, dz⟩ := mkZero_spec wf4 hz
  have e05 := e1.trans (e2.trans (e3.trans (e4.trans e5)))
  obtain ⟨⟨a6, el1⟩, hel1, h⟩ := bind_ok_inv h
  obtain ⟨wf6, e6, el1l, del1⟩ := liftFast_spec wf5 (Nat.lt_of_lt_of_le helem e05.sizeLe) hel1
  rw [decode_extends e05 _ helem] at del1
  have e06 := e05.trans e6
  obtain ⟨⟨a7, el2⟩, hel2, h⟩ := bind_ok_inv h
  obtain ⟨wf7, e7, el2l, del2⟩ := liftFast_spec wf6 (Nat.lt_of_lt_of_le helem e06.sizeLe) hel2
  rw [decode_extends e06 _ helem] at del2
  have e07 := e06.trans e7
  obtain ⟨⟨a8, el3⟩, hel3, h⟩ := bind_ok_inv h
  obtain ⟨wf8, e8, el3l, del3⟩ := liftFast_spec wf7 (Nat.lt_of_lt_of_le helem e07.sizeLe) hel3
  rw [decode_extends e07 _ helem] at del3
  have e08 := e07.trans e8
  obtain ⟨⟨a9, el5⟩, hel5, h⟩ := bind_ok_inv h
  obtain ⟨wf9, e9, el5l, del5⟩ := liftFast_spec wf8 (Nat.lt_of_lt_of_le helem e08.sizeLe) hel5
  rw [decode_extends e08 _ helem] at del5
  have e09 := e08.trans e9
  have e19 := e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans e9))))))
  have e29 := e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans e9)))))
  have e39 := e4.trans (e5.trans (e6.trans (e7.trans (e8.trans e9))))
  have e49 := e5.trans (e6.trans (e7.trans (e8.trans e9)))
  have e59 := e6.trans (e7.trans (e8.trans e9))
  have e69 := e7.trans (e8.trans e9)
  have e79 := e8.trans e9
  -- motive
  obtain ⟨⟨a10, mv1⟩, hmv1, h⟩ := bind_ok_inv h
  obtain ⟨wf10, e10, mv1l, dmv1⟩ := mkVecFast_spec wf9 (Nat.lt_of_lt_of_le el1l e69.sizeLe) (Nat.lt_of_lt_of_le v0l e19.sizeLe) hmv1
  rw [decode_extends e69 _ el1l, del1, decode_extends e19 _ v0l, dv0] at dmv1
  obtain ⟨⟨a11, mf1⟩, hmf1, h⟩ := bind_ok_inv h
  obtain ⟨wf11, e11, mf1l, dmf1⟩ := mkFinFast_spec wf10 (Nat.lt_of_lt_of_le v1l (e29.trans e10).sizeLe) hmf1
  rw [decode_extends (e29.trans e10) _ v1l, dv1] at dmf1
  obtain ⟨⟨a12, mp1⟩, hmp1, h⟩ := bind_ok_inv h
  obtain ⟨wf12, e12, mp1l, dmp1⟩ := mkPi_spec wf11 mf1l (Nat.lt_of_lt_of_le el3l (e9.trans (e10.trans e11)).sizeLe) hmp1
  rw [dmf1, decode_extends (e9.trans (e10.trans e11)) _ el3l, del3] at dmp1
  obtain ⟨⟨a13, motive⟩, hmot, h⟩ := bind_ok_inv h
  obtain ⟨wf13, e13, motl, dmot⟩ := mkPi_spec wf12 (Nat.lt_of_lt_of_le mv1l (e11.trans e12).sizeLe) mp1l hmot
  rw [decode_extends (e11.trans e12) _ mv1l, dmv1, dmp1] at dmot
  have e9_13 := e10.trans (e11.trans (e12.trans e13))
  -- base
  obtain ⟨⟨a14, bv1⟩, hbv1, h⟩ := bind_ok_inv h
  obtain ⟨wf14, e14, bv1l, dbv1⟩ := mkVecFast_spec wf13 (Nat.lt_of_lt_of_le helem (e09.trans e9_13).sizeLe) (Nat.lt_of_lt_of_le zl (e59.trans e9_13).sizeLe) hbv1
  rw [decode_extends (e09.trans e9_13) _ helem, decode_extends (e59.trans e9_13) _ zl, dz] at dbv1
  obtain ⟨⟨a15, bf1⟩, hbf1, h⟩ := bind_ok_inv h
  obtain ⟨wf15, e15, bf1l, dbf1⟩ := mkFinFast_spec wf14 (Nat.lt_of_lt_of_le zl (e59.trans (e9_13.trans e14)).sizeLe) hbf1
  rw [decode_extends (e59.trans (e9_13.trans e14)) _ zl, dz] at dbf1
  obtain ⟨⟨a16, bee⟩, hbee, h⟩ := bind_ok_inv h
  obtain ⟨wf16, e16, beel, dbee⟩ := mkElimEmpty_spec wf15
    (Nat.lt_of_lt_of_le el3l (e9.trans (e9_13.trans (e14.trans e15))).sizeLe)
    (Nat.lt_of_lt_of_le v0l (e19.trans (e9_13.trans (e14.trans e15))).sizeLe) hbee
  rw [decode_extends (e9.trans (e9_13.trans (e14.trans e15))) _ el3l, del3,
      decode_extends (e19.trans (e9_13.trans (e14.trans e15))) _ v0l, dv0] at dbee
  obtain ⟨⟨a17, bl1⟩, hbl1, h⟩ := bind_ok_inv h
  obtain ⟨wf17, e17, bl1l, dbl1⟩ := mkLam_spec wf16 (Nat.lt_of_lt_of_le bf1l e16.sizeLe) beel hbl1
  rw [decode_extends e16 _ bf1l, dbf1, dbee] at dbl1
  obtain ⟨⟨a18, base⟩, hbase, h⟩ := bind_ok_inv h
  obtain ⟨wf18, e18, basel, dbase⟩ := mkLam_spec wf17 (Nat.lt_of_lt_of_le bv1l (e15.trans (e16.trans e17)).sizeLe) bl1l hbase
  rw [decode_extends (e15.trans (e16.trans e17)) _ bv1l, dbv1, dbl1] at dbase
  have e13_18 := e14.trans (e15.trans (e16.trans (e17.trans e18)))
  have e9_18 := e9_13.trans e13_18
  -- step
  obtain ⟨⟨a19, sv1⟩, hsv1, h⟩ := bind_ok_inv h
  obtain ⟨wf19, e19', sv1l, dsv1⟩ := mkSucc_spec wf18 (Nat.lt_of_lt_of_le v1l (e29.trans e9_18).sizeLe) hsv1
  rw [decode_extends (e29.trans e9_18) _ v1l, dv1] at dsv1
  obtain ⟨⟨a20, sv2⟩, hsv2, h⟩ := bind_ok_inv h
  obtain ⟨wf20, e20, sv2l, dsv2⟩ := mkSucc_spec wf19 (Nat.lt_of_lt_of_le v2l (e39.trans (e9_18.trans e19')).sizeLe) hsv2
  rw [decode_extends (e39.trans (e9_18.trans e19')) _ v2l, dv2] at dsv2
  obtain ⟨⟨a21, stv⟩, hstv, h⟩ := bind_ok_inv h
  obtain ⟨wf21, e21, stvl, dstv⟩ := mkVecFast_spec wf20
    (Nat.lt_of_lt_of_le el2l (e79.trans (e9_18.trans (e19'.trans e20))).sizeLe)
    (Nat.lt_of_lt_of_le sv1l e20.sizeLe) hstv
  rw [decode_extends (e79.trans (e9_18.trans (e19'.trans e20))) _ el2l, del2,
      decode_extends e20 _ sv1l, dsv1] at dstv
  obtain ⟨⟨a22, stf⟩, hstf, h⟩ := bind_ok_inv h
  obtain ⟨wf22, e22, stfl, dstf⟩ := mkFinFast_spec wf21 (Nat.lt_of_lt_of_le sv2l e21.sizeLe) hstf
  rw [decode_extends e21 _ sv2l, dsv2] at dstf
  have e9_22 := e9_18.trans (e19'.trans (e20.trans (e21.trans e22)))
  obtain ⟨⟨a23, fv2⟩, hfv2, h⟩ := bind_ok_inv h
  obtain ⟨wf23, e23, fv2l, dfv2⟩ := mkFst_spec wf22 (Nat.lt_of_lt_of_le v2l (e39.trans e9_22).sizeLe) hfv2
  rw [decode_extends (e39.trans e9_22) _ v2l, dv2] at dfv2
  obtain ⟨⟨a24, snv2⟩, hsnv2, h⟩ := bind_ok_inv h
  obtain ⟨wf24, e24, snv2l, dsnv2⟩ := mkSnd_spec wf23 (Nat.lt_of_lt_of_le v2l (e39.trans (e9_22.trans e23)).sizeLe) hsnv2
  rw [decode_extends (e39.trans (e9_22.trans e23)) _ v2l, dv2] at dsnv2
  obtain ⟨⟨a25, ap1⟩, hap1, h⟩ := bind_ok_inv h
  obtain ⟨wf25, e25, ap1l, dap1⟩ := mkApp_spec wf24
    (Nat.lt_of_lt_of_le v3l (e49.trans (e9_22.trans (e23.trans e24))).sizeLe) snv2l hap1
  rw [decode_extends (e49.trans (e9_22.trans (e23.trans e24))) _ v3l, dv3, dsnv2] at dap1
  obtain ⟨⟨a26, ap2⟩, hap2, h⟩ := bind_ok_inv h
  obtain ⟨wf26, e26, ap2l, dap2⟩ := mkApp_spec wf25 ap1l
    (Nat.lt_of_lt_of_le v0l (e19.trans (e9_22.trans (e23.trans (e24.trans e25)))).sizeLe) hap2
  rw [dap1, decode_extends (e19.trans (e9_22.trans (e23.trans (e24.trans e25)))) _ v0l, dv0] at dap2
  have e22_26 := e23.trans (e24.trans (e25.trans e26))
  obtain ⟨⟨a27, cs'⟩, hcs', h⟩ := bind_ok_inv h
  obtain ⟨wf27, e27, cs'l, dcs'⟩ := mkCase_spec wf26
    (Nat.lt_of_lt_of_le el5l (e9_22.trans e22_26).sizeLe)
    (Nat.lt_of_lt_of_le fv2l (e24.trans (e25.trans e26)).sizeLe)
    ap2l
    (Nat.lt_of_lt_of_le v0l (e19.trans (e9_22.trans e22_26)).sizeLe) hcs'
  rw [decode_extends (e9_22.trans e22_26) _ el5l, del5,
      decode_extends (e24.trans (e25.trans e26)) _ fv2l, dfv2, dap2,
      decode_extends (e19.trans (e9_22.trans e22_26)) _ v0l, dv0] at dcs'
  obtain ⟨⟨a28, sl1⟩, hsl1, h⟩ := bind_ok_inv h
  obtain ⟨wf28, e28, sl1l, dsl1⟩ := mkLam_spec wf27 (Nat.lt_of_lt_of_le stfl (e22_26.trans e27).sizeLe) cs'l hsl1
  rw [decode_extends (e22_26.trans e27) _ stfl, dstf, dcs'] at dsl1
  obtain ⟨⟨a29, step⟩, hstep, h⟩ := bind_ok_inv h
  obtain ⟨wf29, e29', stepl, dstep⟩ := mkLam_spec wf28 (Nat.lt_of_lt_of_le stvl (e22.trans (e22_26.trans (e27.trans e28))).sizeLe) sl1l hstep
  rw [decode_extends (e22.trans (e22_26.trans (e27.trans e28))) _ stvl, dstv, dsl1] at dstep
  -- final elimNat + apps
  have e18_29 := e19'.trans (e20.trans (e21.trans (e22.trans (e22_26.trans (e27.trans (e28.trans e29'))))))
  have e13_29 := e13_18.trans e18_29
  have e0_29 := e09.trans (e9_13.trans e13_29)
  obtain ⟨⟨a30, en⟩, hen, h⟩ := bind_ok_inv h
  obtain ⟨wf30, e30, enl, den⟩ := mkElimNat_spec wf29
    (Nat.lt_of_lt_of_le motl e13_29.sizeLe)
    (Nat.lt_of_lt_of_le basel e18_29.sizeLe)
    stepl (Nat.lt_of_lt_of_le hlen e0_29.sizeLe) hen
  rw [decode_extends e13_29 _ motl, dmot, decode_extends e18_29 _ basel, dbase,
      dstep, decode_extends e0_29 _ hlen] at den
  obtain ⟨⟨a31, r1⟩, hr1, h⟩ := bind_ok_inv h
  obtain ⟨wf31, e31, r1l, dr1⟩ := mkApp_spec wf30 enl (Nat.lt_of_lt_of_le hcs (e0_29.trans e30).sizeLe) hr1
  rw [den, decode_extends (e0_29.trans e30) _ hcs] at dr1
  obtain ⟨wf32, e32, r2l, dr2⟩ := mkApp_spec wf31 r1l (Nat.lt_of_lt_of_le hidx (e0_29.trans (e30.trans e31)).sizeLe) h
  rw [dr1, decode_extends (e0_29.trans (e30.trans e31)) _ hidx] at dr2
  exact ⟨wf32, e0_29.trans (e30.trans (e31.trans e32)), r2l, dr2⟩

end CoreKernel.Spec
