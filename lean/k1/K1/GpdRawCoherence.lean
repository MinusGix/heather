import K1.GpdRawInterp

namespace K1.GpdRaw

open Raw Gpd.Interp.Test.Spine

/-! Reflection of computation through a collapsed environment. Track the
precise forcing context that reaches a path slot. There is no descent
into arguments, motives, branches, or under a binder. -/

inductive Frozen (ρ : Env) : Expr → Prop where
  | slot : ρ i = .Refl T a → Frozen ρ (.J m b (.Var i))
  | app : Frozen ρ f → Frozen ρ (.App f a)
  | fst : Frozen ρ p → Frozen ρ (.Fst p)
  | snd : Frozen ρ p → Frozen ρ (.Snd p)
  | path : Frozen ρ p → Frozen ρ (.J m b p)
  | packed : Frozen ρ p → Frozen ρ (.ElimSquash m b p)
  | inner : Frozen ρ p → Frozen ρ (.UnsquashEmpty p)
  | target : Frozen ρ p → Frozen ρ (.ElimNat m b s p)

variable {G : Ctx} {σ : List Cell} {ρ : Env} {f g : Expr}

theorem Frozen.stuck (h : Frozen ρ f) : ∀ g, ¬ Step bare f g := by
  induction h <;> intro g s <;> cases s <;>
    first | solve | apply_assumption; assumption | rename_i h; cases h | rename_i h _; cases h

private theorem inert (e : ∀ i, Sample (ρ i) ∨ ρ i = .Nat ∨ (∃ j, ρ i = .Var j) ∨ ∃ A x y, ρ i = .Id A x y) (i : Nat) :
    ∀ z, ¬ Step bare (ρ i) z := by
  intro z h
  rcases e i with s|s|⟨_,s⟩|⟨_,_,_,s⟩
  · generalize ρ i = t at s h
    cases s <;> cases h
  all_goals rw [s] at h; cases h

def Progress (ρ : Env) (f : Expr) := (∃ g, Step bare f g) ∨ Frozen ρ f

private theorem Progress.lift {F : Expr → Expr} (h : Progress ρ f)
    (step : ∀ {a b}, Step bare a b → Step bare (F a) (F b))
    (block : ∀ {a}, Frozen ρ a → Frozen ρ (F a)) : Progress ρ (F f) :=
  h.imp (fun ⟨_,s⟩ => ⟨_,step s⟩) block

theorem inert_progress_id (e : ∀ i, Sample (ρ i) ∨ ρ i = .Nat ∨ (∃ j, ρ i = .Var j) ∨ ∃ A x y, ρ i = .Id A x y) {t : Expr} (s : Step bare t g)
    (eq : inst ρ f = t) : Progress ρ f := by
  have orig := s
  induction s generalizing f <;> cases f <;>
    first | rw [inst_var] at eq; rw [← eq] at orig; exact False.elim (inert e _ _ orig)
          | injection eq
  case delta.Const => rename_i h _ _ _ _ _; cases h.1
  case rule.App => contradiction
  case appFn.App =>
    rename_i st ih x a ex ea
    exact (ih (f := x) ex st).lift (F := fun t => .App t a) .appFn .app
  case fstArg.Fst =>
    rename_i st ih x ex
    exact (ih (f := x) ex st).lift (F := fun t => .Fst t) .fstArg .fst
  case sndArg.Snd =>
    rename_i st ih x ex
    exact (ih (f := x) ex st).lift (F := fun t => .Snd t) .sndArg .snd
  case path.J =>
    rename_i st ih b s x eb es ex
    exact (ih (f := x) ex st).lift (F := fun t => .J b s t) .path .path
  case packed.ElimSquash =>
    rename_i st ih b s x eb es ex
    exact (ih (f := x) ex st).lift (F := fun t => .ElimSquash b s t) .packed .packed
  case inner.UnsquashEmpty =>
    rename_i st ih x ex
    exact (ih (f := x) ex st).lift (F := fun t => .UnsquashEmpty t) .inner .inner
  case target.ElimNat =>
    rename_i st ih m b s x em eb es ex
    exact (ih (f := x) ex st).lift (F := fun t => .ElimNat m b s t) .target .target
  case beta.App =>
    rename_i x _ h _
    cases x <;> try solve | contradiction
    case Var i =>
      change inst ρ (.Var i) = _ at h
      rw [inst_var] at h
      rcases e i with r|r|⟨_,r⟩|⟨_,_,_,r⟩ <;> rw [h] at r <;> cases r
    exact .inl ⟨_,.beta⟩
  case fst.Fst =>
    rename_i x h
    cases x <;> try solve | contradiction
    case Var i =>
      change inst ρ (.Var i) = _ at h
      rw [inst_var] at h
      rcases e i with r|r|⟨_,r⟩|⟨_,_,_,r⟩ <;> rw [h] at r <;> cases r
    exact .inl ⟨_,.fst⟩
  case snd.Snd =>
    rename_i x h
    cases x <;> try solve | contradiction
    case Var i =>
      change inst ρ (.Var i) = _ at h
      rw [inst_var] at h
      rcases e i with r|r|⟨_,r⟩|⟨_,_,_,r⟩ <;> rw [h] at r <;> cases r
    exact .inl ⟨_,.snd⟩
  case j.J =>
    rename_i x _ _ h
    cases x <;> try solve | contradiction
    case Var i =>
      change inst ρ (.Var i) = _ at h
      rw [inst_var] at h
      exact .inr (.slot h)
    exact .inl ⟨_,.j⟩
  case squash.ElimSquash =>
    rename_i x _ _ h
    cases x <;> try solve | contradiction
    case Var i =>
      change inst ρ (.Var i) = _ at h
      rw [inst_var] at h
      rcases e i with r|r|⟨_,r⟩|⟨_,_,_,r⟩ <;> rw [h] at r <;> cases r
    exact .inl ⟨_,.squash⟩
  case unpack.UnsquashEmpty =>
    rename_i x h
    cases x <;> try solve | contradiction
    case Var i =>
      change inst ρ (.Var i) = _ at h
      rw [inst_var] at h
      rcases e i with r|r|⟨_,r⟩|⟨_,_,_,r⟩ <;> rw [h] at r <;> cases r
    exact .inl ⟨_,.unpack⟩
  case zero.ElimNat =>
    rename_i x _ _ _ h
    cases x <;> try solve | contradiction
    case Var i =>
      change inst ρ (.Var i) = _ at h
      rw [inst_var] at h
      rcases e i with r|r|⟨_,r⟩|⟨_,_,_,r⟩ <;> rw [h] at r <;> cases r
    exact .inl ⟨_,.zero⟩
  case litZero.ElimNat =>
    rename_i x _ _ _ h
    cases x <;> try solve | contradiction
    case Var i =>
      change inst ρ (.Var i) = _ at h
      rw [inst_var] at h
      rcases e i with r|r|⟨_,r⟩|⟨_,_,_,r⟩ <;> rw [h] at r <;> cases r
    injection h with r; cases r
    exact .inl ⟨_,.litZero⟩
  case succ.ElimNat =>
    rename_i x _ _ _ h
    cases x <;> try solve | contradiction
    case Var i =>
      change inst ρ (.Var i) = _ at h
      rw [inst_var] at h
      rcases e i with r|r|⟨_,r⟩|⟨_,_,_,r⟩ <;> rw [h] at r <;> cases r
    exact .inl ⟨_,.succ⟩
  case litSucc.ElimNat =>
    rename_i x _ _ _ h
    cases x <;> try solve | contradiction
    case Var i =>
      change inst ρ (.Var i) = _ at h
      rw [inst_var] at h
      rcases e i with r|r|⟨_,r⟩|⟨_,_,_,r⟩ <;> rw [h] at r <;> cases r
    injection h with r; cases r
    exact .inl ⟨_,.litSucc⟩

theorem inert_progress (e : ∀ i, Sample (ρ i) ∨ ρ i = .Nat ∨ ∃ j, ρ i = .Var j) {t : Expr} (s : Step bare t g)
    (eq : inst ρ f = t) : Progress ρ f :=
  inert_progress_id (fun i => (e i).imp_right (Or.imp_right Or.inl)) s eq

theorem sample_progress (e : ∀ i, Sample (ρ i) ∨ ∃ j, ρ i = .Var j) {t : Expr} (s : Step bare t g)
    (eq : inst ρ f = t) : Progress ρ f :=
  inert_progress (fun i => (e i).imp_right Or.inr) s eq

theorem Collapse.progress (e : Collapse G σ ρ) {t : Expr} (s : Step bare t g)
    (eq : inst ρ f = t) : Progress ρ f :=
  sample_progress (fun i => (e.slot i).imp_right fun h => ⟨_,h⟩) s eq

/-- An open path either computes to a constructor or slot, or gets stuck
precisely at a variable J under a sequence of forcing positions. -/
inductive Result (ρ : Env) : Expr → Prop where
  | refl : Result ρ (.Refl T a)
  | var : ρ i = .Refl T a → Result ρ (.Var i)
  | frozen {z} : Frozen ρ z → Result ρ z

private theorem Collapse.finish (e : Collapse G σ ρ) {t u : Expr}
    (w : Whnf bare t u) (eq : inst ρ f = t) (r : ∃ T a, u = .Refl T a) :
    ∃ z, Whnf bare f z ∧ Result ρ z := by
  induction w generalizing f with
  | done =>
    obtain ⟨T,a,rfl⟩ := r
    cases f <;> try contradiction
    · rw [inst_var] at eq
      exact ⟨_,.done (by intro _ s; cases s),.var eq⟩
    · exact ⟨_,.done (by intro _ s; cases s),.refl⟩
  | more s _ ih =>
    rcases e.progress s eq with ⟨g,k⟩|h
    · have p := inst_step (fun _ => rfl) ρ k
      rw [eq] at p
      obtain ⟨z,w,b⟩ := ih (f := g) (step_unique p s) r
      exact ⟨z,.more k w,b⟩
    · exact ⟨_,.done h.stuck,.frozen h⟩

theorem Collapse.reflect_path (e : Collapse G σ ρ) (h : Raw.path (inst ρ f)) :
    ∃ z, Whnf bare f z ∧ Result ρ z := by
  obtain ⟨_,_,w⟩ := h
  exact e.finish w rfl ⟨_,_,rfl⟩

theorem Collapse.open_path (e : Collapse G σ ρ)
    (h : HasType bare G f (.Id T a b)) :
    ∃ z, Whnf bare f z ∧ Result ρ z := by
  exact e.reflect_path (e.normalize h)

end K1.GpdRaw
