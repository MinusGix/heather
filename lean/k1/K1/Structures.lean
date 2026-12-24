import K1.Admit

/-! Structures with η. A structure is a block with one member, no indices and one
constructor with plain fields, so its values are trees without children. A projection
reads a component of the label, and the label is the whole tree. -/

namespace K1.Model
open ZFSet Nominal Classical
noncomputable section

variable {ν : Nat → Nat} {D : Signature} {g δ : Globals} {ρ : Env} {base k i j n U : Nat}
  {us ls : List Level} {e b : IndBlock} {ps as xs : List V} {m : IndDecl} {d : CtorDecl} {x y : V}

theorem appSet_empty (a : V) : appSet emptySet a = emptySet :=
  dif_neg fun ⟨_, h⟩ => mem_emptySet h

theorem appSet_outside {A : V} {h : V → V} {a : V} (ha : ¬ a ∈' A) : appSet (lamSet A h) a = emptySet :=
  dif_neg fun ⟨_, hb⟩ => by
    obtain ⟨a', ha', e⟩ := mem_lamSet.mp hb
    exact ha ((pairSet_inj e).1 ▸ ha')

theorem appSets_empty (as : List V) : appSets emptySet as = emptySet := by
  induction as with
  | nil => rfl
  | cons a as ih => exact (congrArg (appSets · as) (appSet_empty a)).trans ih

/-- Only arguments that fit give a set with elements. -/
theorem lamT_fit {T : Tel} {h : List V → V} (len : as.length = T.length)
    (hx : x ∈' appSets (lamT T ρ h) as) : Fit T ρ as := by
  induction T generalizing ρ as h with
  | nil => cases as with | nil => exact .nil | cons => cases len
  | cons t T ih => cases as with
    | nil => cases len
    | cons a as =>
      have hx : x ∈' appSets (appSet (lamSet (t ρ) fun x => lamT T (push x ρ) fun as => h (x :: as)) a) as := hx
      by_cases ha : a ∈' t ρ
      · rw [appSet_lamSet ha] at hx
        exact .cons ha (ih (Nat.succ.inj len) hx)
      · rw [appSet_outside ha, appSets_empty] at hx
        exact (mem_emptySet hx).elim

theorem Fit.get {ts : List Expr} {t : Expr} (fit : Fit (sem ν δ ts) ρ xs) (ht : ts[j]? = some t)
    (hx : xs[j]? = some x) : x ∈' eval ν δ (pushes (xs.take j) ρ) t := by
  induction ts generalizing ρ xs j with
  | nil => cases ht
  | cons s ts ih => cases fit with
    | cons ha fit => cases j with
      | zero => cases ht; cases hx; exact ha
      | succ j => exact ih (ρ := push _ ρ) fit ht hx

/-- The shape that the kernel asks for. -/
structure Shape (b : IndBlock) (m : IndDecl) (d : CtorDecl) : Prop where
  members : b.members = [m]
  indices : m.indices = []
  ctors : m.ctors = [d]
  plain : ∀ f ∈ d.fields, ∃ t, f.1 = .Plain t

theorem Shape.allCtors (s : Shape b m d) : b.allCtors = [(0, d)] := by
  simp [IndBlock.allCtors, s.members, s.ctors]

theorem Shape.inst (s : Shape b m d) (ls : List Level) :
    Shape (b.inst ls) (m.substLevel (at' ls)) (d.substLevel (at' ls)) where
  members := by simp [IndBlock.inst, s.members]
  indices := by simp [IndDecl.substLevel, s.indices, substDomains]
  ctors := by simp [IndDecl.substLevel, s.ctors]
  plain := by
    intro f hf
    obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
    obtain ⟨t, ht⟩ := s.plain f' hf'
    exact ⟨_, by rw [ht]; rfl⟩

theorem plain_label (G : V → V) {F : List Field} (h : ∀ f ∈ F, ∃ t, f.1 = .Plain t) :
    labelTel ν g F = fieldTel ν g G F := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    obtain ⟨⟨f, u⟩, h⟩ := f, h
    obtain ⟨t, rfl⟩ := h _ List.mem_cons_self
    exact congrArg (_ :: ·) (ih fun f hf => h f (List.mem_cons_of_mem _ hf))

theorem plain_erase {F : List Field} (h : ∀ f ∈ F, ∃ t, f.1 = .Plain t) (len : xs.length = F.length) :
    erase ν g F ρ xs = xs := by
  induction F generalizing ρ xs with
  | nil => cases xs with | nil => rfl | cons => cases len
  | cons f F ih =>
    obtain ⟨f, u⟩ := f
    obtain ⟨t, rfl⟩ := h _ List.mem_cons_self
    cases xs with
    | nil => cases len
    | cons x xs =>
      exact congrArg (x :: ·) (ih (fun f hf => h f (List.mem_cons_of_mem _ hf)) (Nat.succ.inj len))

theorem plain_pos {F : List Field} (h : ∀ f ∈ F, ∃ t, f.1 = .Plain t) (xs : List V) :
    pos ν g F ρ xs = emptySet := by
  induction F generalizing ρ xs with
  | nil => cases xs <;> rfl
  | cons f F ih =>
    obtain ⟨f, u⟩ := f
    obtain ⟨t, rfl⟩ := h _ List.mem_cons_self
    cases xs with
    | nil => rfl
    | cons x xs => exact ih (fun f hf => h f (List.mem_cons_of_mem _ hf)) xs

/-- Component `j` of `k`. -/
def comp (k j : Nat) (x : V) : V := (untup k (sndSet (fstSet x))).getD j emptySet

def projVal (ν : Nat → Nat) (g : Globals) (e : IndBlock) (k j : Nat) : V :=
  lamT (sem ν g e.tele) baseEnv fun ps => lamSet (trees ν g e ps (ix 0 [])) (comp k j)

theorem comp_label {f : V} (len : xs.length = k) : comp k j (pairSet (label i xs) f) = xs.getD j emptySet := by
  subst len
  rw [comp, fstSet_pairSet, label, sndSet_pairSet, untup_tup]

namespace Shape
variable (s : Shape e m d)
include s

theorem member : e.members[0]? = some m := by rw [s.members]; rfl
theorem ctor : e.allCtors[0]? = some (0, d) := by rw [s.allCtors]; rfl

/-- The elements of a structure. -/
theorem inv (h : x ∈' trees ν g e ps (ix 0 [])) : ∃ xs f, x = pairSet (label 0 xs) f ∧
    xs.length = d.fields.length ∧ Fit (fieldTel ν g (trees ν g e ps) d.fields) (pushes ps baseEnv) xs ∧
    ∃ B, f ∈' piSet emptySet B := by
  obtain ⟨c, i, d', ls, f, hc, fit, rfl, -, hf⟩ := trees_inv h
  have : c = 0 := by
    have := (List.getElem?_eq_some_iff.mp hc).1
    rw [s.allCtors] at this; simpa using this
  subst this
  cases s.ctor.symm.trans hc
  rw [plain_label (trees ν g e ps) s.plain] at fit
  rw [plain_pos s.plain] at hf
  exact ⟨ls, f, rfl, fit.length.trans (fieldTel_length ..), fit, _, hf⟩

theorem fam_value (hp : Fit (sem ν g e.tele) baseEnv ps) :
    appSets (famVal ν g e 0 m) ps = trees ν g e ps (ix 0 []) := by
  rw [famVal, lamT_beta hp, idxTel, s.indices]; rfl

theorem node_comp (hx : xs.length = d.fields.length) :
    comp d.fields.length j (node ν g ps d 0 xs) = xs.getD j emptySet := by
  rw [node, plain_erase s.plain hx, comp_label hx]

end Shape

theorem projVal_app (hp : Fit (sem ν g e.tele) baseEnv ps) (hx : x ∈' trees ν g e ps (ix 0 [])) :
    appSet (appSets (projVal ν g e k j) ps) x = comp k j x := by
  rw [projVal, lamT_beta hp, appSet_lamSet hx]

section
variable (h : Checked ν g δ U base us e) (s : Shape e m d)
  (proj : ∀ j, j < d.fields.length → δ (base + 2 + j) us = projVal ν g e d.fields.length j)
include h s

theorem self_same (hp : Fit (sem ν g e.tele) baseEnv ps) (ρ : Env) :
    eval ν δ (pushes ps ρ) (apps (.Const base us) (slots e.params.length 0 e.params.length)) =
      trees ν g e ps (ix 0 []) := by
  have lp := params_length hp
  rw [eval_apps, eval_slots lp _ _ (by omega), List.drop_zero, List.take_of_length_le (by omega),
    ← s.fam_value hp]
  exact congrArg (appSets · ps) (h.fam s.member)

include proj

theorem proj_type {t : Expr} (hj : j < d.fields.length)
    (ht : (fieldTys base us e.params.length e.params.length d.fields)[j]? = some t) (ρ : Env) :
    projVal ν g e d.fields.length j ∈' eval ν δ ρ (e.projTy base us j t) := by
  rw [IndBlock.projTy, eval_pis_append, (h.tele_same ρ).piT fun ps _ => rfl]
  refine lamT_mem fun ps hp => ?_
  have lp := params_length hp
  show _ ∈' piSet (eval ν δ (pushes ps ρ) _) fun x => eval ν δ (push x (pushes ps ρ)) _
  rw [self_same h s hp]
  refine lamSet_mem_piSet fun x hx => ?_
  have rep := replaced_pushes (ν := ν) (γ := δ)
    ((IndBlock.projections base us (slots (e.params.length + 1) 0 e.params.length) j).map fun f => .App f (.Var 0))
    1 [] (push x (pushes ps ρ))
  refine (congrArg (_ ∈' ·) (eval_replace rep t)).mpr ?_
  obtain ⟨xs, f, rfl, lx, fit, -⟩ := s.inv hx
  have prev : ((IndBlock.projections base us (slots (e.params.length + 1) 0 e.params.length) j).map
      fun f => Expr.App f (.Var 0)).map (eval ν δ (push (pairSet (label 0 xs) f) (pushes ps ρ))) =
        xs.take j := by
    apply List.ext_getElem
    · simp [IndBlock.projections, lx]; omega
    · intro i h₁ h₂
      have hi : i < j := by simpa [IndBlock.projections] using h₁
      have sl : (slots (e.params.length + 1) 0 e.params.length).map
          (eval ν δ (push (pairSet (label 0 xs) f) (pushes ps ρ))) = ps := by
        have := eval_slots (ν := ν) (γ := δ) (as := ps ++ [pairSet (label 0 xs) f])
          (n := e.params.length + 1) (by simp [lp]) 0 e.params.length (by omega) ρ
        rw [pushes_append, List.drop_zero, List.take_left' lp] at this
        exact this
      simp only [IndBlock.projections, List.getElem_map, List.getElem_range, List.getElem_take]
      rw [eval, eval_apps, sl]
      refine (congrArg (fun p => appSet (appSets p ps) _) (proj i (by omega))).trans ?_
      refine (projVal_app hp hx).trans ((comp_label lx).trans ?_)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have fit' := (h.fields_start s.ctor hp ρ).symm.fit fit
  rw [comp_label lx, prev]
  have hx' : xs[j]? = some (xs.getD j emptySet) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  exact fit'.get ht hx'

end

/-! ## The constants -/

def structVal (ν : Nat → Nat) (g : Globals) (b : IndBlock) (i : Nat) (ls : List Level) : V :=
  let e := b.inst ls
  match i, e.members, e.allCtors with
  | 0, d :: _, _ => famVal ν g e 0 d
  | 1, _, (_, d) :: _ => ctorVal ν g e 0 d
  | i+2, _, (_, d) :: _ => projVal ν g e d.fields.length i
  | _, _, _ => emptySet

def structGlobals (ν : Nat → Nat) (g : Globals) (base k : Nat) (b : IndBlock) : Globals := fun i ls =>
  if base ≤ i ∧ i < base + (b.structAdded base k).count then structVal ν g b (i - base) ls else g i ls

/-- When a projection reduces, and to what. -/
theorem project_some {a y : Expr} (s : Shape b m d) (h : b.project base k i a = some y) :
    ∃ (ls : List Level) (vals : List Expr), a = apps (.Const (base + 1) ls) vals ∧ ls.length = k ∧
      vals.length = b.params.length + d.fields.length ∧ vals[b.params.length + i]? = some y := by
  have sp := apps_spine a
  simp only [IndBlock.project, s.allCtors, List.headD_cons] at h
  split at h
  · next c ls vals eq =>
    rw [eq] at sp
    split at h
    · next cond =>
      obtain ⟨rfl, l, lv⟩ := cond
      exact ⟨ls, vals, sp.symm, l, lv, h⟩
    · cases h
  · cases h

/-- Structures are admitted soundly. -/
theorem struct_valid (old : Extends ν D g base)
    (chk : IndChecked ν D base k (b.structAdded base k).count b) (s : Shape b m d) :
    Extends ν (D.extend base (b.structAdded base k)) (structGlobals ν g base k b)
      (base + (b.structAdded base k).count) := by
  intro δ usable agree used
  have count : (b.structAdded base k).count = 2 + d.fields.length := by
    simp [IndBlock.structAdded, s.allCtors]
  have before : ∀ i, i < base → g i = δ i := fun i hi => by
    rw [← agree i (by omega)]; funext ls; rw [structGlobals, if_neg (by omega)]
  have here {i ls} (hi : i < 2 + d.fields.length) : δ (base + i) ls = structVal ν g b i ls := by
    rw [← agree _ (by omega), structGlobals, if_pos (by omega), Nat.add_sub_cancel_left]
  have lf (us : List Level) : (d.substLevel (at' us)).fields.length = d.fields.length := by
    simp [CtorDecl.substLevel]
  have lp (us : List Level) : (b.inst us).params.length = b.params.length := (inst_lengths b us).1
  have fam0 (us) : δ base us = famVal ν g (b.inst us) 0 (m.substLevel (at' us)) := by
    have := here (i := 0) (ls := us) (by omega)
    simpa [structVal, (s.inst us).members] using this
  have ctor0 (us) : δ (base + 1) us = ctorVal ν g (b.inst us) 0 (d.substLevel (at' us)) := by
    have := here (i := 1) (ls := us) (by omega)
    simpa [structVal, (s.inst us).allCtors] using this
  have proj (us) (j) (hj : j < d.fields.length) :
      δ (base + 2 + j) us = projVal ν g (b.inst us) d.fields.length j := by
    have := here (i := j + 2) (ls := us) (by omega)
    rw [Nat.add_assoc, Nat.add_comm 2]
    simpa only [structVal, (s.inst us).allCtors, lf] using this
  have checked {us : List Level} (len : us.length = k) (valid : ∀ l ∈ us, Valid D l)
      (use : Uses D base (b.structAdded base k).count k us) :
      Checked ν g δ D.universes base us (b.inst us) := by
    have t := chk us len valid use
    have s' := s.inst us
    refine { positive_header t.positive before with
      scopes := fun c i d hc => ?_, ok := fun ps hp => block_ok old chk len valid use hp,
      fam := fun {i m'} hm => ?_, ctor := fun {c i d'} hc => ?_ }
    · obtain ⟨m, hm, hd⟩ := ctor_member hc
      exact fields_free ((t.positive.2 _ (List.mem_of_getElem? hm)).2 d hd).2
    · have := (List.getElem?_eq_some_iff.mp hm).1
      have : i = 0 := by rw [s'.members] at this; simpa using this
      subst this
      cases s'.member.symm.trans hm
      exact fam0 us
    · have := (List.getElem?_eq_some_iff.mp hc).1
      have : c = 0 := by rw [s'.allCtors] at this; simpa using this
      subst this
      cases s'.ctor.symm.trans hc
      rw [s'.members]
      exact ctor0 us
  have proj' (us) (j) (hj : j < (d.substLevel (at' us)).fields.length) :
      δ (base + 2 + j) us = projVal ν g (b.inst us) (d.substLevel (at' us)).fields.length j := by
    rw [lf] at hj ⊢; exact proj us j hj
  have use' {i ls} (hi : i < (b.structAdded base k).count) (h : usable (base + i) ls) : D.usable (base + i) ls :=
    used _ _ (by omega) h
  refine (old δ usable before fun i ls lt h => used i ls (by omega) h).extend (a := b.structAdded base k) (fun i ls hi len valid use ρ => ?_)
    (fun i ls args x y hi len valid use ht hr ρ fits => ?_)
    (fun i ls qs fs hi len valid _ hs ρ x y hx hy same => ?_)
  · have full {us : List Level} (len : us.length = k) : us.take k = us := List.take_of_length_le (by omega)
    have ck := checked len valid ⟨i, ls, hi, full len, use' hi use⟩
    have s' := s.inst ls
    match i, hi with
    | 0, _ =>
      have := ck.family_type s'.member ρ (T := fun ps is => trees ν g (b.inst ls) ps (ix 0 is))
        fun ps is hp _ => trees_small (ck.ok ps hp) s'.member
      rw [Nat.add_zero, fam0]
      simpa only [IndBlock.structAdded, s'.members] using this
    | 1, _ =>
      have := ck.ctor_type s'.ctor ρ
      rw [ctor0]
      simpa only [IndBlock.structAdded, s'.allCtors] using this
    | j+2, hi =>
      have hj : j < d.fields.length := by omega
      have hj' : j < (d.substLevel (at' ls)).fields.length := by rw [lf]; exact hj
      obtain ⟨t, ht⟩ : ∃ t, (fieldTys base ls (b.inst ls).params.length (b.inst ls).params.length
          (d.substLevel (at' ls)).fields)[j]? = some t :=
        ⟨_, List.getElem?_eq_getElem (by rw [fieldTys_length]; exact hj')⟩
      have := proj_type ck s' (proj' ls) hj' ht ρ
      have eq : δ (base + (j + 2)) ls = projVal ν g (b.inst ls) d.fields.length j := by
        rw [Nat.add_comm j, ← Nat.add_assoc, proj ls j hj]
      rw [eq]
      rw [lp] at ht
      simpa only [IndBlock.structAdded, s'.allCtors, List.getD_eq_getElem?_getD, ht, Option.getD_some,
        lf] using this
  · simp only [IndBlock.structAdded] at ht hr
    split at ht
    · cases ht
    next ge =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ge)
    rw [Nat.add_sub_cancel_left] at hr
    have hj : j < d.fields.length := by omega
    obtain ⟨ls', vals, rfl, len', lv, hy⟩ := project_some s hr
    have valid' : ∀ l ∈ ls', Valid D l := (Fits.args fits.2.1).1.1
    have full {us : List Level} (len : us.length = k) : us.take k = us := List.take_of_length_le (by omega)
    have ck := checked len valid ⟨_, ls, hi, full len, use' hi use⟩
    have ck' := checked len' valid' ⟨1, ls', by omega, full len', use' (by omega) (Fits.args fits.2.1).1.2⟩
    have s₁ := s.inst ls
    have s₂ := s.inst ls'
    rw [← Nat.add_assoc] at fits ⊢
    -- the projection's arguments
    have hj₁ : j < (d.substLevel (at' ls)).fields.length := by rw [lf]; exact hj
    obtain ⟨t, htj⟩ : ∃ t, (fieldTys base ls (b.inst ls).params.length (b.inst ls).params.length
        (d.substLevel (at' ls)).fields)[j]? = some t :=
      ⟨_, List.getElem?_eq_getElem (by rw [fieldTys_length]; exact hj₁)⟩
    have ty := proj_type ck s₁ (proj' ls) hj₁ htj ρ
    rw [lf, ← proj ls j hj, IndBlock.projTy, eval_pis] at ty
    have fitP := Fits.fit (f := .Const (base + 2 + j) ls)
      (args := args ++ [apps (.Const (base + 1) ls') vals]) (ρ := ρ) (by rwa [apps_snoc]) ty (by
        simp [sem, IndBlock.tele, lp, (Option.some.inj ht).symm])
    rw [List.map_append, sem_append] at fitP
    obtain ⟨ps, _, eq, hp, last⟩ := fitP.split
    have hp := (ck.tele_same ρ).fit hp
    cases last with
    | cons hX last =>
    cases last
    obtain ⟨eqA, eqX⟩ := List.append_inj' eq rfl
    have eqX := (List.cons.inj eqX).1
    have hX := (congrArg (_ ∈' ·) (self_same ck s₁ hp ρ)).mp hX
    -- the constructor's arguments
    have ty' := ck'.ctor_type s₂.ctor ρ
    rw [IndBlock.ctorTy, eval_pis, ← ctor0 ls'] at ty'
    have fitC := Fits.fit fits.2.1 (by rw [eval]; exact ty')
      (by simp [sem, IndBlock.tele, fieldTys_length, lv, lp, lf])
    rw [sem_append] at fitC
    obtain ⟨ps', xs, eqV, hp', hx⟩ := fitC.split
    have hp' := (ck'.tele_same ρ).fit hp'
    have hx := (ck'.fields_start s₂.ctor hp' ρ).fit hx
    have lx : xs.length = (d.substLevel (at' ls')).fields.length := hx.length.trans (fieldTel_length ..)
    have node := ck'.ctor_app s₂.ctor hp' hx
    rw [s₂.members] at node
    rw [eval, eval_apps, eval, eqA, proj ls j hj, eqX, projVal_app hp hX, ← eqX, eval_apps, eval, eqV]
    refine (congrArg (comp _ j) node).trans ?_
    rw [← lf ls', s₂.node_comp lx]
    have := congrArg (Option.map (eval ν δ ρ)) hy
    rw [← List.getElem?_map, eqV, ← lp ls', ← params_length hp', List.getElem?_append_right
      (Nat.le_add_right ..), Nat.add_sub_cancel_left] at this
    rw [List.getD_eq_getElem?_getD, this]; rfl
  · simp only [IndBlock.structAdded, s.allCtors, List.headD_cons] at hs
    split at hs
    · next cond =>
      obtain ⟨rfl, lq⟩ := cond
      cases hs
      have s' := s.inst ls
      have fit : Fit (sem ν g (b.inst ls).tele) baseEnv (qs.map (eval ν δ ρ)) := by
        rw [eval_apps, eval, Nat.add_zero, fam0, famVal] at hx
        exact lamT_fit (by simp [sem, IndBlock.tele, lp, lq]) hx
      have val : eval ν δ ρ (apps (.Const (base + 0) ls) qs) =
          trees ν g (b.inst ls) (qs.map (eval ν δ ρ)) (ix 0 []) := by
        rw [eval_apps, eval, Nat.add_zero, fam0, s'.fam_value fit]
      rw [val] at hx hy
      have comps (j) (hj : j < d.fields.length) : comp d.fields.length j x = comp d.fields.length j y := by
        have := same j (apps (.Const (base + 2 + j) ls) qs) (by
          rw [IndBlock.projections, List.getElem?_map, List.getElem?_range hj]; rfl)
        rwa [eval_apps, eval, proj ls j hj, projVal_app fit hx, projVal_app fit hy] at this
      obtain ⟨xs, f, rfl, lx, -, _, hf⟩ := s'.inv hx
      obtain ⟨ys, f', rfl, ly, -, _, hf'⟩ := s'.inv hy
      rw [lf] at lx ly
      have : xs = ys := by
        refine List.ext_getElem (lx.trans ly.symm) fun j h₁ h₂ => ?_
        have := comps j (by omega)
        rw [comp_label lx, comp_label ly] at this
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂]
          using this
      subst this
      obtain ⟨_, _, rfl⟩ := mem_piSet.mp hf
      obtain ⟨_, _, rfl⟩ := mem_piSet.mp hf'
      exact congrArg (pairSet _) (lamSet_congr rfl fun a ha => (mem_emptySet ha).elim)
    · cases hs

end
end K1.Model
