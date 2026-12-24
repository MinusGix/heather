import K1.Model
import K1.Declare

/-! Putting levels into what a data type adds gives what it adds at those levels. So one check
with level parameters is a check at every instance (`Once.lean`). -/

namespace K1.Nominal

variable {σ τ : Nat → Level} {b : IndBlock} {base k : Nat} {ls us : List Level}

theorem level_comp (hσ : ∀ i, (σ i).Canonical) (a : Level) (τ : Nat → Level) :
    (a.subst τ).subst σ = a.subst fun i => (τ i).subst σ :=
  (Level.eq_iff_eval (Level.canonical_subst _ hσ)
    (Level.canonical_subst _ fun _ => Level.canonical_subst _ hσ)).mpr fun v => by
      simp only [Level.eval_subst]

theorem levels_comp (hσ : ∀ i, (σ i).Canonical) (e : Expr) (τ : Nat → Level) :
    (e.substLevel τ).substLevel σ = e.substLevel fun i => (τ i).subst σ := by
  induction e <;> simp_all [Expr.substLevel, level_comp hσ]

theorem at'_map (ls : List Level) (i : Nat) :
    (at' ls i).subst σ = at' (ls.map (·.subst σ)) i := by
  simp only [at', List.getElem?_map]
  cases ls[i]? <;> rfl

theorem levels_inst (hσ : ∀ i, (σ i).Canonical) (e : Expr) (ls : List Level) :
    (e.substLevel (at' ls)).substLevel σ = e.substLevel (at' (ls.map (·.subst σ))) := by
  rw [levels_comp hσ]; exact congrArg (e.substLevel ·) (funext fun i => at'_map ls i)

theorem level_inst (hσ : ∀ i, (σ i).Canonical) (a : Level) (ls : List Level) :
    (a.subst (at' ls)).subst σ = a.subst (at' (ls.map (·.subst σ))) := by
  rw [level_comp hσ]; exact congrArg (a.subst ·) (funext fun i => at'_map ls i)

def IndBlock.substLevel (σ : Nat → Level) (b : IndBlock) : IndBlock :=
  ⟨substDomains σ b.params, b.members.map (.substLevel σ)⟩

def CoIndDecl.substLevel (σ : Nat → Level) (d : CoIndDecl) : CoIndDecl :=
  ⟨substDomains σ d.params, substDomains σ d.indices, d.sort.subst σ,
    d.fields.map fun f => (f.1.substLevel σ, f.2.subst σ)⟩

section inst
variable (hσ : ∀ i, (σ i).Canonical)
include hσ

theorem domains_inst (ts : List Domain) (ls : List Level) :
    substDomains σ (substDomains (at' ls) ts) = substDomains (at' (ls.map (·.subst σ))) ts := by
  simp [substDomains, levels_inst hσ, level_inst hσ]

theorem field_inst (f : FieldDecl) (ls : List Level) :
    (f.substLevel (at' ls)).substLevel σ = f.substLevel (at' (ls.map (·.subst σ))) := by
  cases f <;> simp [FieldDecl.substLevel, levels_inst hσ]

theorem member_inst (d : IndDecl) (ls : List Level) :
    (d.substLevel (at' ls)).substLevel σ = d.substLevel (at' (ls.map (·.subst σ))) := by
  simp [IndDecl.substLevel, CtorDecl.substLevel, domains_inst hσ, level_inst hσ, field_inst hσ,
    levels_inst hσ, Function.comp_def]

theorem block_inst (b : IndBlock) (ls : List Level) :
    (b.inst ls).substLevel σ = b.inst (ls.map (·.subst σ)) := by
  simp [IndBlock.inst, IndBlock.substLevel, domains_inst hσ, member_inst hσ, Function.comp_def]

theorem record_inst (d : CoIndDecl) (ls : List Level) :
    (d.inst ls).substLevel σ = d.inst (ls.map (·.subst σ)) := by
  simp [CoIndDecl.inst, CoIndDecl.substLevel, domains_inst hσ, field_inst hσ, level_inst hσ, Function.comp_def]
end inst

/-! ## Telescopes -/

theorem levels_replace (e : Expr) (args : List Expr) (up c : Nat) :
    (e.replace args up c).substLevel σ = (e.substLevel σ).replace (args.map (.substLevel σ)) up c := by
  apply levels_map
  intro d i
  simp only [List.length_map]
  split
  · rfl
  split
  · simp [levels_shift]
  · rfl

theorem levels_pis (ts : List Expr) (e : Expr) :
    (pis ts e).substLevel σ = pis (ts.map (.substLevel σ)) (e.substLevel σ) := by
  induction ts <;> simp_all [pis, Expr.substLevel]

theorem levels_lams (ts : List Expr) (e : Expr) :
    (lams ts e).substLevel σ = lams (ts.map (.substLevel σ)) (e.substLevel σ) := by
  induction ts <;> simp_all [lams, Expr.substLevel]

theorem levels_slots (n s l : Nat) : (slots n s l).map (.substLevel σ) = slots n s l := by
  simp [slots, Expr.substLevel, Function.comp_def]

theorem levels_shiftTele (n c : Nat) (ts : List Expr) :
    (shiftTele n c ts).map (.substLevel σ) = shiftTele n c (ts.map (.substLevel σ)) := by
  induction ts generalizing c <;> simp_all [shiftTele, levels_shift]

theorem levels_replaceTele (args : List Expr) (c : Nat) (ts : List Expr) :
    (replaceTele args c ts).map (.substLevel σ) =
      replaceTele (args.map (.substLevel σ)) c (ts.map (.substLevel σ)) := by
  induction ts generalizing c <;> simp_all [replaceTele, levels_replace]

theorem levels_stack (j : Nat) (ts : List Expr) :
    (stack j ts).map (.substLevel σ) = stack j (ts.map (.substLevel σ)) := by
  induction ts generalizing j <;> simp_all [stack, levels_shift]

theorem levels_spine (e : Expr) :
    (e.substLevel σ).spine = (e.spine.1.substLevel σ, e.spine.2.map (.substLevel σ)) := by
  induction e <;> simp_all [Expr.spine, Expr.substLevel]

theorem levels_fieldTy (ls : List Level) (p n : Nat) (f : FieldDecl) :
    (fieldTy base ls p n f).substLevel σ =
      fieldTy base (ls.map (·.subst σ)) p n (f.substLevel σ) := by
  cases f with
  | Plain => rfl
  | Rec j ts is =>
    exact (levels_pis ts _).trans (by
      simp [fieldTy, FieldDecl.substLevel, levels_apps, pis, Expr.substLevel, Function.comp_def])

theorem levels_fieldTys (ls : List Level) (p n : Nat) (fs : List Field) :
    (fieldTys base ls p n fs).map (.substLevel σ) =
      fieldTys base (ls.map (·.subst σ)) p n (fs.map fun f => (f.1.substLevel σ, f.2.subst σ)) := by
  induction fs generalizing n <;> simp_all [fieldTys, levels_fieldTy]

def RecField.substLevel (σ : Nat → Level) (f : RecField) : RecField :=
  ⟨f.slot, f.member, f.tele.map (.substLevel σ), f.indices.map (.substLevel σ)⟩

theorem levels_recFields (r : Nat) (fs : List Field) :
    recFields r (fs.map fun f => (f.1.substLevel σ, f.2.subst σ)) =
      (recFields r fs).map (.substLevel σ) := by
  induction fs generalizing r with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨f | _, _⟩ := f
    · exact ih (r+1)
    · exact congrArg (_ :: ·) (ih (r+1))

theorem levels_recursive (ts is actual : List Expr) (f x : Expr) :
    (recursive ts is actual f x).substLevel σ = recursive (ts.map (.substLevel σ))
      (is.map (.substLevel σ)) (actual.map (.substLevel σ)) (f.substLevel σ) (x.substLevel σ) := by
  simp [recursive, levels_lams, levels_replaceTele, levels_apps, Expr.substLevel, levels_shift, levels_slots,
    levels_replace, Function.comp_def]

/-! ## Inductive blocks -/

namespace IndBlock

theorem levels_tele (b : IndBlock) : (b.substLevel σ).tele = b.tele.map (.substLevel σ) := by
  simp [tele, IndBlock.substLevel, substDomains, Function.comp_def]

theorem levels_ctors (b : IndBlock) : (b.substLevel σ).allCtors =
    b.allCtors.map fun x => (x.1, x.2.substLevel σ) := by
  simp only [allCtors, IndBlock.substLevel, List.map_flatten]
  congr 1
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, List.getElem?_mapIdx]
  cases b.members[i]? <;> simp [IndDecl.substLevel]

theorem params_len (b : IndBlock) : (b.substLevel σ).params.length = b.params.length := by
  simp [IndBlock.substLevel, substDomains]
theorem members_len (b : IndBlock) : (b.substLevel σ).members.length = b.members.length := by
  simp [IndBlock.substLevel]
theorem ctors_len (b : IndBlock) : (b.substLevel σ).allCtors.length = b.allCtors.length := by
  simp [levels_ctors]

theorem levels_self (i : Nat) (d : IndDecl) : (b.self base ls i d).substLevel σ =
    (b.substLevel σ).self base (ls.map (·.subst σ)) i (d.substLevel σ) := by
  simp [self, levels_apps, levels_slots, Expr.substLevel, params_len, IndDecl.substLevel, substDomains]

theorem levels_familyTy (d : IndDecl) :
    (b.familyTy d).substLevel σ = (b.substLevel σ).familyTy (d.substLevel σ) := by
  simp [familyTy, levels_pis, levels_tele, Expr.substLevel, IndDecl.substLevel, substDomains, Function.comp_def]

theorem levels_ctorTy (i : Nat) (c : CtorDecl) : (b.ctorTy base ls i c).substLevel σ =
    (b.substLevel σ).ctorTy base (ls.map (·.subst σ)) i (c.substLevel σ) := by
  simp [ctorTy, levels_pis, levels_tele, levels_apps, levels_slots, levels_fieldTys, Expr.substLevel, params_len,
    CtorDecl.substLevel]

theorem levels_motiveTy (v : Level) (i : Nat) (d : IndDecl) : (b.motiveTy base ls v i d).substLevel σ =
    (b.substLevel σ).motiveTy base (ls.map (·.subst σ)) (v.subst σ) i (d.substLevel σ) := by
  simp [motiveTy, levels_pis, levels_self, Expr.substLevel]
  simp [IndDecl.substLevel, substDomains, Function.comp_def]

theorem levels_hypTy (k h : Nat) (f : RecField) : (b.hypTy k h f).substLevel σ =
    (b.substLevel σ).hypTy k h (f.substLevel σ) := by
  simp [hypTy, levels_pis, levels_shiftTele, levels_apps, levels_slots, levels_shift, Expr.substLevel, members_len,
    RecField.substLevel, Function.comp_def]

theorem levels_hypTys (k h : Nat) (fs : List RecField) : (b.hypTys k h fs).map (.substLevel σ) =
    (b.substLevel σ).hypTys k h (fs.map (.substLevel σ)) := by
  induction fs generalizing h <;> simp_all [hypTys, levels_hypTy]

theorem hypTys_len (b : IndBlock) (k h : Nat) (fs : List RecField) : (b.hypTys k h fs).length = fs.length := by
  induction fs generalizing h <;> simp_all [hypTys]

theorem levels_minorTy (j : Nat) (c : Nat × CtorDecl) : (b.minorTy base ls j c).substLevel σ =
    (b.substLevel σ).minorTy base (ls.map (·.subst σ)) j (c.1, c.2.substLevel σ) := by
  simp only [minorTy, CtorDecl.substLevel, levels_recFields, hypTys_len, params_len, members_len,
    List.length_map, levels_pis, List.map_append, levels_shiftTele, levels_fieldTys, levels_hypTys, Expr.substLevel,
    levels_apps, levels_slots, List.map_map, Function.comp_def, levels_shift]

theorem levels_common (v : Level) : (b.common base ls v).map (.substLevel σ) =
    (b.substLevel σ).common base (ls.map (·.subst σ)) (v.subst σ) := by
  simp only [common, List.map_append, levels_tele, levels_stack, levels_ctors]
  congr 2
  · congr 1
    apply List.ext_getElem?
    intro i
    simp only [IndBlock.substLevel, List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
    cases b.members[i]? <;> simp [levels_motiveTy, IndBlock.substLevel]
  · congr 1
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
    cases b.allCtors[i]? <;> simp [levels_minorTy]

theorem levels_recTy (v : Level) (i : Nat) (d : IndDecl) : (b.recTy base ls v i d).substLevel σ =
    (b.substLevel σ).recTy base (ls.map (·.subst σ)) (v.subst σ) i (d.substLevel σ) := by
  simp only [recTy, levels_pis, List.map_append, levels_common, levels_shiftTele, List.map_cons, List.map_nil,
    levels_self, levels_apps, levels_slots, Expr.substLevel, members_len, ctors_len]
  simp [IndDecl.substLevel, substDomains, Function.comp_def]

theorem levels_iota (hσ : ∀ i, (σ i).Canonical) (b : IndBlock) (levels i : Nat) (us : List Level)
    (args : List Expr) (x : Expr) :
    b.iota base levels i (us.map (·.subst σ)) (args.map (.substLevel σ)) (x.substLevel σ) =
      (b.iota base levels i us args x).map (.substLevel σ) := by
  simp only [iota, levels_spine]
  generalize x.spine = s
  obtain ⟨h, vals⟩ := s
  cases h with
  | Const c ls =>
    simp only [Expr.substLevel, ← block_inst hσ, levels_ctors, List.getElem?_map]
    cases (b.inst ls).allCtors[c - (base + b.members.length)]? with
    | none => rfl
    | some x =>
      cases args[b.params.length + b.members.length + (c - (base + b.members.length))]? with
      | none => rfl
      | some minor =>
        simp only [Option.map_some', CtorDecl.substLevel, List.length_map, levels_recFields]
        split
        · simp only [Option.map_some', levels_apps, List.map_append, List.map_drop, List.map_map, Function.comp_def,
            levels_recursive, Expr.substLevel, List.map_take, RecField.substLevel, List.getD_eq_getElem?_getD,
            List.getElem?_map]
          congr 4
          funext f
          congr 1
          cases vals[b.params.length + f.slot]? <;> rfl
        · rfl
  | _ => rfl

theorem levels_projections (ps : List Expr) (n : Nat) : (projections base ls ps n).map (.substLevel σ) =
    projections base (ls.map (·.subst σ)) (ps.map (.substLevel σ)) n := by
  simp [projections, levels_apps, Expr.substLevel, Function.comp_def]

theorem levels_projTy (i : Nat) (t : Expr) : (b.projTy base ls i t).substLevel σ =
    (b.substLevel σ).projTy base (ls.map (·.subst σ)) i (t.substLevel σ) := by
  simp only [projTy, levels_pis, List.map_append, List.map_cons, List.map_nil, levels_tele, levels_apps, levels_slots,
    Expr.substLevel, params_len, levels_replace, List.map_map, Function.comp_def]
  congr 2
  have := levels_projections (σ := σ) (base := base) (ls := ls) (slots (b.params.length + 1) 0 b.params.length) i
  rw [levels_slots] at this
  simp [← this, Expr.substLevel, Function.comp_def]

theorem levels_project (b : IndBlock) (levels i : Nat) (x : Expr) :
    b.project base levels i (x.substLevel σ) = (b.project base levels i x).map (.substLevel σ) := by
  simp only [project, levels_spine]
  generalize x.spine = s
  obtain ⟨h, vals⟩ := s
  cases h with
  | Const c ls => simp only [Expr.substLevel, List.length_map, List.getElem?_map]; split <;> rfl
  | _ => rfl

end IndBlock

/-! ## Coinductive records -/

namespace CoIndDecl
variable {d : CoIndDecl}

theorem params_len (d : CoIndDecl) : (d.substLevel σ).params.length = d.params.length := by
  simp [CoIndDecl.substLevel, substDomains]
theorem indices_len (d : CoIndDecl) : (d.substLevel σ).indices.length = d.indices.length := by
  simp [CoIndDecl.substLevel, substDomains]
theorem fields_len (d : CoIndDecl) : (d.substLevel σ).fields.length = d.fields.length := by
  simp [CoIndDecl.substLevel]
theorem params_map (d : CoIndDecl) :
    (d.substLevel σ).params.map Prod.fst = (d.params.map Prod.fst).map (.substLevel σ) := by
  simp [CoIndDecl.substLevel, substDomains, Function.comp_def]
theorem indices_map (d : CoIndDecl) :
    (d.substLevel σ).indices.map Prod.fst = (d.indices.map Prod.fst).map (.substLevel σ) := by
  simp [CoIndDecl.substLevel, substDomains, Function.comp_def]

theorem levels_tele (d : CoIndDecl) : (d.substLevel σ).tele = d.tele.map (.substLevel σ) := by
  simp only [tele, params_map, indices_map, List.map_append]

theorem levels_self : (d.self base ls).substLevel σ = (d.substLevel σ).self base (ls.map (·.subst σ)) := by
  simp only [self, levels_apps, levels_slots, Expr.substLevel, params_len, indices_len]

theorem levels_familyTy (d : CoIndDecl) : d.familyTy.substLevel σ = (d.substLevel σ).familyTy := by
  simp only [familyTy, levels_pis, levels_tele, Expr.substLevel]; rfl

theorem levels_projTy (f : FieldDecl) : (d.projTy base ls f).substLevel σ =
    (d.substLevel σ).projTy base (ls.map (·.subst σ)) (f.substLevel σ) := by
  simp only [projTy, levels_pis, List.map_append, List.map_cons, List.map_nil, levels_tele, levels_self,
    levels_shift, levels_fieldTy, params_len, indices_len]

theorem levels_stepTy (f : FieldDecl) : (d.stepTy f).substLevel σ = (d.substLevel σ).stepTy (f.substLevel σ) := by
  cases f <;> simp only [stepTy, FieldDecl.substLevel, levels_pis, levels_shift, levels_shiftTele, levels_apps,
    indices_len, List.length_map, Expr.substLevel, List.map_map, Function.comp_def]

theorem levels_inputs (d : CoIndDecl) : d.inputs.map (.substLevel σ) = (d.substLevel σ).inputs := by
  simp only [inputs, List.map_append, List.map_cons, List.map_nil, levels_shiftTele, levels_apps, levels_slots,
    indices_len, indices_map, Expr.substLevel]

theorem levels_corecTy (v : Level) : (d.corecTy base ls v).substLevel σ =
    (d.substLevel σ).corecTy base (ls.map (·.subst σ)) (v.subst σ) := by
  have fields : (d.substLevel σ).fields.map (fun f => pis (d.substLevel σ).inputs ((d.substLevel σ).stepTy f.1)) =
      (d.fields.map fun f => pis d.inputs (d.stepTy f.1)).map (.substLevel σ) := by
    rw [List.map_map, show (d.substLevel σ).fields = d.fields.map _ from rfl, List.map_map]
    refine List.map_congr_left fun f _ => ?_
    simp only [Function.comp, levels_pis, levels_inputs, levels_stepTy]
  simp only [corecTy, levels_pis, List.map_append, List.map_cons, levels_stack, fields, params_map, indices_map,
    levels_shift, levels_inputs, levels_self, indices_len, fields_len, Expr.substLevel]

theorem levels_observe (hσ : ∀ i, (σ i).Canonical) (d : CoIndDecl) (levels i : Nat) (x : Expr) :
    d.observe base levels i (x.substLevel σ) = (d.observe base levels i x).map (.substLevel σ) := by
  simp only [observe, levels_spine]
  generalize x.spine = s
  obtain ⟨h, vals⟩ := s
  cases h with
  | Const c us =>
    simp only [Expr.substLevel, ← List.map_take, ← record_inst hσ]
    rw [show ((d.inst (us.take levels)).substLevel σ).fields = (d.inst (us.take levels)).fields.map _ from rfl,
      List.getElem?_map]
    have get (j : Nat) : (vals.map (.substLevel σ)).getD j .Zero = (vals.getD j .Zero).substLevel σ := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases vals[j]? <;> rfl
    cases (d.inst (us.take levels)).fields[i]? with
    | none => rfl
    | some f =>
      obtain ⟨f, u⟩ := f
      simp only [Option.map_some', List.length_map]
      split
      · cases f <;> simp only [FieldDecl.substLevel, Option.map_some', levels_apps, get, List.map_drop,
          levels_recursive, List.map_append, List.map_take, Expr.substLevel]
      · rfl
  | _ => rfl

end CoIndDecl

/-! ## Signatures -/

/-- What a declaration adds commutes with putting in levels. -/
structure Added.Natural (a : Added) : Prop where
  ty : ∀ {σ : Nat → Level}, (∀ i, (σ i).Canonical) → ∀ i ls,
    (a.ty i ls).substLevel σ = a.ty i (ls.map (·.subst σ))
  rule : ∀ {σ : Nat → Level}, (∀ i, (σ i).Canonical) → ∀ i ls args x,
    a.rule i (ls.map (·.subst σ)) (args.map (.substLevel σ)) (x.substLevel σ) =
      (a.rule i ls args x).map (.substLevel σ)
  struct : ∀ {σ : Nat → Level}, (∀ i, (σ i).Canonical) → ∀ i ls ps,
    a.struct i (ls.map (·.subst σ)) (ps.map (.substLevel σ)) =
      (a.struct i ls ps).map (List.map (.substLevel σ))

theorem added_natural (b : IndBlock) (base k : Nat) : (b.added base k).Natural where
  ty hσ i ls := by
    simp only [IndBlock.added, ← List.map_take, ← block_inst hσ, IndBlock.levels_ctors, List.getElem?_map]
    rw [show ((b.inst (ls.take k)).substLevel _).members = (b.inst (ls.take k)).members.map _ from rfl]
    simp only [List.getElem?_map, ← at'_map]
    cases (b.inst (ls.take k)).members[i]? with
    | some => exact IndBlock.levels_familyTy _
    | none =>
      cases (b.inst (ls.take k)).allCtors[i - b.members.length]? with
      | some => exact IndBlock.levels_ctorTy ..
      | none =>
        cases (b.inst (ls.take k)).members[i - (b.members.length + b.allCtors.length)]? with
        | some => exact IndBlock.levels_recTy ..
        | none => rfl
  rule hσ i ls args x := b.levels_iota hσ ..
  struct _ _ _ _ := rfl

theorem struct_natural (b : IndBlock) (base k : Nat) : (b.structAdded base k).Natural where
  ty hσ i ls := by
    simp only [IndBlock.structAdded, ← block_inst hσ, IndBlock.levels_ctors]
    rw [show ((b.inst ls).substLevel _).members = (b.inst ls).members.map _ from rfl]
    cases (b.inst ls).members <;> cases (b.inst ls).allCtors <;> rcases i with _ | _ | i <;>
      simp only [List.map_nil, List.map_cons, IndBlock.levels_familyTy, IndBlock.levels_ctorTy, Expr.substLevel]
    all_goals
      rw [IndBlock.levels_projTy, CtorDecl.substLevel, ← levels_fieldTys]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      congr 1
      cases (fieldTys _ _ _ _ _)[i]? <;> rfl
  rule _ i _ _ x := b.levels_project ..
  struct _ i ls ps := by
    simp only [IndBlock.structAdded, List.length_map]
    split
    · simp only [Option.map_some', IndBlock.levels_projections]
    · rfl

theorem record_natural (d : CoIndDecl) (base k : Nat) : (d.added base k).Natural where
  ty hσ i ls := by
    simp only [CoIndDecl.added, ← List.map_take, ← record_inst hσ, ← at'_map]
    cases i with
    | zero => exact CoIndDecl.levels_familyTy _
    | succ i =>
      simp only
      rw [show ((d.inst (ls.take k)).substLevel _).fields = (d.inst (ls.take k)).fields.map _ from rfl,
        List.getElem?_map]
      cases (d.inst (ls.take k)).fields[i]? with
      | some => exact CoIndDecl.levels_projTy _
      | none => exact CoIndDecl.levels_corecTy _
  rule hσ i _ _ x := d.levels_observe hσ ..
  struct _ _ _ _ := rfl

end K1.Nominal

namespace K1
open Nominal

/-- The same for a whole signature. -/
structure Signature.Natural (D : Signature) : Prop where
  ty : ∀ {σ : Nat → Level}, (∀ i, (σ i).Canonical) → ∀ i ls,
    (D.typeAt i ls).substLevel σ = D.typeAt i (ls.map (·.subst σ))
  body : ∀ {σ : Nat → Level}, (∀ i, (σ i).Canonical) → ∀ i ls,
    D.bodyAt i (ls.map (·.subst σ)) = (D.bodyAt i ls).map (.substLevel σ)
  rule : ∀ {σ : Nat → Level}, (∀ i, (σ i).Canonical) → ∀ i ls args x,
    D.rule i (ls.map (·.subst σ)) (args.map (.substLevel σ)) (x.substLevel σ) =
      (D.rule i ls args x).map (.substLevel σ)
  struct : ∀ {σ : Nat → Level}, (∀ i, (σ i).Canonical) → ∀ i ls ps,
    D.struct i (ls.map (·.subst σ)) (ps.map (.substLevel σ)) =
      (D.struct i ls ps).map (List.map (.substLevel σ))

theorem Signature.Natural.extend {D : Signature} {n : Nat} {a : Added} (h : D.Natural) (ha : a.Natural) :
    (D.extend n a).Natural where
  ty hσ i ls := by simp only [Signature.extend]; split <;> first | exact ha.ty hσ .. | exact h.ty hσ ..
  body hσ i ls := by simp only [Signature.extend]; split <;> first | exact rfl | exact h.body hσ ..
  rule hσ i ls args x := by simp only [Signature.extend]; split <;> first | exact ha.rule hσ .. | exact h.rule hσ ..
  struct hσ i ls ps := by simp only [Signature.extend]; split <;> first | exact ha.struct hσ .. | exact h.struct hσ ..

end K1
