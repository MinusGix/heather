import K1.Records

/-! The constants of a coinductive record: the generated types hold, a projection of a
`Corec` is a step, and the kernel's checks are enough. -/

namespace K1.Model
open ZFSet Nominal Classical
noncomputable section

variable {ν : Nat → Nat} {D : Signature} {g δ : Globals} {ρ : Env} {base k i j n U : Nat}
  {us us' ls : List Level} {v : Level} {b e e' : CoIndDecl} {ps ps' as is is' Gs : List V} {S x w z : V}
  {f f' : FieldDecl} {ts js : List Expr}

/-- The family of a record is that of a block without constructors. -/
def coBlock (e : CoIndDecl) : IndBlock := ⟨e.params, [⟨e.indices, e.sort, []⟩]⟩

section
variable (ν : Nat → Nat) (g : Globals) (e : CoIndDecl)

def coFam : V := lamT (sem ν g (coBlock e).tele) baseEnv fun ps =>
  lamT (coIdx ν g e) (pushes ps baseEnv) (records ν g e ps)

def coProj (j : Nat) : V := lamT (sem ν g (coBlock e).tele) baseEnv fun ps =>
  lamT (coIdx ν g e) (pushes ps baseEnv) fun is => lamSet (records ν g e ps is) (observeAt ν g e ps is j)

def corecVal (l : Nat) : V := lamT (sem ν g (coBlock e).tele) baseEnv fun ps =>
  lamSet (stateSet ν g e ps l) fun S => lamT (constTel (stepSets ν g e ps S)) baseEnv fun Gs =>
    lamT (coIdx ν g e) (pushes ps baseEnv) fun is =>
      lamSet (appSets S is) (corecOf ν g e ps Gs (tup is))

end

/-- A record at given levels, with what the checks give. -/
structure CoChecked (ν : Nat → Nat) (g δ : Globals) (U base : Nat) (us : List Level) (e : CoIndDecl) :
    Prop where
  header : Header g δ U base (coBlock e)
  scopes : ∀ f ∈ e.fields,
    CheckField ⟨base, U⟩ [e.indices.length] (e.params.length + e.indices.length) [] f.1
  ok : ∀ ps, Fit (sem ν g (coBlock e).tele) baseEnv ps → CoOk ν g e ps
  fam : δ base us = coFam ν g e

namespace CoChecked
variable (h : CoChecked ν g δ U base us e)
include h

theorem idx_same (hp : Fit (sem ν g (coBlock e).tele) baseEnv ps) (ρ : Env) :
    Same (sem ν δ (e.indices.map Prod.fst)) (pushes ps ρ) (coIdx ν g e) (pushes ps baseEnv) :=
  h.header.idx_same (i := 0) (m := ⟨e.indices, e.sort, []⟩) rfl hp ρ

theorem fam_app (hp : Fit (sem ν g (coBlock e).tele) baseEnv ps)
    (hi : Fit (coIdx ν g e) (pushes ps baseEnv) is) :
    appSets (δ base us) (ps ++ is) = records ν g e ps is := by
  rw [h.fam, appSets_append, coFam, lamT_beta hp, lamT_beta hi]

theorem self_eval (hp : Fit (sem ν g (coBlock e).tele) baseEnv ps)
    (hi : Fit (coIdx ν g e) (pushes ps baseEnv) is) (ρ : Env) :
    eval ν δ (pushes is (pushes ps ρ)) (e.self base us) = records ν g e ps is := by
  have len : (ps ++ is).length = e.params.length + e.indices.length := by
    rw [List.length_append, params_length hp, coIdx_length hi]; rfl
  rw [CoIndDecl.self, eval_apps, ← pushes_append, eval_slots len _ _ (by omega), List.drop_zero, ← len,
    List.take_length]
  exact h.fam_app hp hi

omit h in
theorem agree (hp : Fit (sem ν g (coBlock e).tele) baseEnv ps)
    (hi : Fit (coIdx ν g e) (pushes ps baseEnv) is) (ρ : Env) :
    Agree (e.params.length + e.indices.length) [] (coEnv ps is) (pushes is (pushes ps ρ)) := by
  have := agree_closed (ps ++ is) baseEnv ρ (bad := [])
  rwa [List.length_append, params_length hp, coIdx_length hi, pushes_append, pushes_append] at this

theorem member {m : Nat} (hf : (FieldDecl.Rec m ts js, v) ∈ e.fields) :
    m = 0 ∧ js.length = e.indices.length := by
  have := (h.scopes _ hf).1
  cases m with
  | zero => exact ⟨rfl, (Option.some.inj this).symm⟩
  | succ => cases this

theorem field_eval (hp : Fit (sem ν g (coBlock e).tele) baseEnv ps)
    (hi : Fit (coIdx ν g e) (pushes ps baseEnv) is) (hf : (f, v) ∈ e.fields) (ρ : Env) :
    eval ν δ (pushes is (pushes ps ρ))
      (fieldTy base us e.params.length (e.params.length + e.indices.length) f) =
        fieldSet ν g (records ν g e ps) (coEnv ps is) f := by
  have a := agree hp hi ρ
  have free := h.scopes _ hf
  cases f with
  | Plain t => exact (eval_raw free h.header.old a).symm
  | Rec m ts js =>
    obtain ⟨rfl, lj⟩ := h.member hf
    have same := raw_tele (ν := ν) h.header.old free.2.1 a
    refine (eval_pis ts _ _).trans (same.symm.piT fun ds fit => ?_)
    have fit := same.symm.fit fit
    have lenT : ds.length = ts.length := by simpa [sem] using fit.length
    have total : (ps ++ (is ++ ds)).length = e.params.length + e.indices.length + ts.length := by
      rw [List.length_append, List.length_append, params_length hp, coIdx_length hi, lenT, ← Nat.add_assoc]; rfl
    have args : (List.range e.params.length).map
        (fun i => Expr.Var (e.params.length + e.indices.length + ts.length - 1 - i)) =
        slots (e.params.length + e.indices.length + ts.length) 0 e.params.length := by simp [slots]
    have front : (slots (e.params.length + e.indices.length + ts.length) 0 e.params.length).map
        (eval ν δ (pushes ds (pushes is (pushes ps ρ)))) = ps := by
      rw [← pushes_append, ← pushes_append, eval_slots total _ _ (by omega), List.drop_zero]
      exact List.take_left' (params_length hp)
    rw [args, eval_apps, List.map_append, front, ← raw_indices h.header.old (lenT ▸ free.2.2) (a.pushes ds)]
    exact h.fam_app hp (((h.ok ps hp).child hi hf).2 ds fit)

/-- The type of a projection. -/
theorem proj_type (hf : e.fields[j]? = some (f, v)) (ρ : Env) :
    coProj ν g e j ∈' eval ν δ ρ (e.projTy base us f) := by
  rw [CoIndDecl.projTy, CoIndDecl.tele, List.append_assoc, eval_pis_append]
  refine (congrArg (_ ∈' ·) ((h.header.tele_same ρ).piT fun ps _ => rfl)).mpr (lamT_mem fun ps hp => ?_)
  rw [eval_pis_append]
  refine (congrArg (_ ∈' ·) ((h.idx_same hp ρ).piT fun is _ => rfl)).mpr (lamT_mem fun is hi => ?_)
  show _ ∈' piSet (eval ν δ (pushes is (pushes ps ρ)) _) fun x => eval ν δ (push x (pushes is (pushes ps ρ))) _
  rw [h.self_eval hp hi]
  refine lamSet_mem_piSet fun x hx => ?_
  show _ ∈' eval ν δ (pushes [] (pushes [x] (pushes is (pushes ps ρ)))) (Expr.shift _ 1 0)
  rw [eval_shift' (n := 1) (c := 0) rfl rfl, pushes, h.field_eval hp hi (List.mem_of_getElem? hf)]
  exact observe_mem hx (coIdx_length hi) (fieldAt_nat hf)

/-! ## The type of `Corec` -/

theorem shifted_idx (hp : Fit (sem ν g (coBlock e).tele) baseEnv ps) (S : V) (ρ : Env) :
    Same (sem ν δ (shiftTele 1 0 (e.indices.map Prod.fst))) (push S (pushes ps ρ))
      (coIdx ν g e) (pushes ps baseEnv) :=
  (shiftTele_same (fun i => shift_pushes [S] [] (pushes ps ρ) i) _).trans (h.idx_same hp ρ)

omit h in
theorem state_eval (li : is.length = e.indices.length) (S : V) (ρ : Env) :
    eval ν δ (pushes is (push S ρ)) (apps (.Var e.indices.length)
      (slots e.indices.length 0 e.indices.length)) = appSets S is := by
  rw [eval_apps, eval_slots li _ _ (by omega), List.drop_zero, ← li, List.take_length, eval, pushes_at,
    dif_neg (by omega), Nat.sub_self]
  rfl

/-- A Π over the indices and a state, after the state family. -/
theorem inputs_eval (hp : Fit (sem ν g (coBlock e).tele) baseEnv ps) (S : V) (ρ : Env) (t : Expr) :
    eval ν δ (push S (pushes ps ρ)) (pis e.inputs t) =
      piT (coIdx ν g e) (pushes ps baseEnv) fun is => piSet (appSets S is) fun w =>
        eval ν δ (push w (pushes is (push S (pushes ps ρ)))) t := by
  rw [CoIndDecl.inputs, eval_pis_append]
  refine (h.shifted_idx hp S ρ).piT fun is hi => ?_
  have hi := (h.shifted_idx hp S ρ).fit hi
  exact piSet_congr (state_eval (coIdx_length hi) S _) fun _ _ => rfl

theorem inputs_split (hp : Fit (sem ν g (coBlock e).tele) baseEnv ps)
    (fit : Fit (sem ν δ e.inputs) (push S (pushes ps ρ)) as) : ∃ is w, as = is ++ [w] ∧
      Fit (coIdx ν g e) (pushes ps baseEnv) is ∧ w ∈' appSets S is := by
  rw [CoIndDecl.inputs, sem_append] at fit
  obtain ⟨is, _, rfl, hi, last⟩ := fit.split
  have hi := (h.shifted_idx hp S ρ).fit hi
  cases last with
  | cons hw last =>
    cases last
    exact ⟨is, _, rfl, hi, state_eval (coIdx_length hi) S _ ▸ hw⟩

/-- What a step returns. -/
theorem step_eval (hp : Fit (sem ν g (coBlock e).tele) baseEnv ps)
    (hi : Fit (coIdx ν g e) (pushes ps baseEnv) is) (hf : (f, v) ∈ e.fields) (ρ : Env) :
    eval ν δ (push w (pushes is (push S (pushes ps ρ)))) (e.stepTy f) =
      fieldSet ν g (appSets S) (coEnv ps is) f := by
  have a := agree hp hi ρ
  have li := coIdx_length hi
  have free := h.scopes _ hf
  cases f with
  | Plain t =>
    show eval ν δ (pushes [] (pushes [w] (pushes is (pushes [S] (pushes ps ρ))))) _ = _
    rw [CoIndDecl.stepTy, eval_shift' (n := 1) (c := 0) rfl rfl, pushes,
      eval_shift' (n := 1) rfl li]
    exact (eval_raw free h.header.old a).symm
  | Rec m ts js =>
    have s₁ := shiftTele_same (ν := ν) (γ := δ)
      (fun i => shift_pushes [w] [] (pushes is (pushes [S] (pushes ps ρ))) i)
      (shiftTele 1 e.indices.length ts)
    have s₂ := shiftTele_same (ν := ν) (γ := δ) (n := 1) (c := e.indices.length)
      (fun i => li ▸ shift_pushes [S] is (pushes ps ρ) i) ts
    have same := (s₁.trans s₂).trans (raw_tele (ν := ν) h.header.old free.2.1 a).symm
    rw [CoIndDecl.stepTy]
    refine (eval_pis _ _ _).trans (same.piT fun ds fit => ?_)
    have fit := same.fit fit
    have lenT : ds.length = ts.length := by simpa [sem] using fit.length
    have state : eval ν δ (pushes ds (push w (pushes is (push S (pushes ps ρ)))))
        (.Var (e.indices.length + 1 + ts.length)) = S := by
      rw [eval, pushes_at, dif_neg (by omega), show e.indices.length + 1 + ts.length - ds.length =
        e.indices.length + 1 by omega]
      show pushes is (push S (pushes ps ρ)) e.indices.length = S
      rw [pushes_at, dif_neg (by omega), li, Nat.sub_self]; rfl
    rw [eval_apps, List.map_map]
    refine congr (congrArg appSets state) ?_
    rw [raw_indices h.header.old (lenT ▸ free.2.2) (a.pushes ds)]
    refine List.map_congr_left fun t _ => ?_
    show eval ν δ (pushes ds (pushes [w] (pushes is (push S (pushes ps ρ))))) _ = _
    rw [eval_shift' (n := 1) rfl lenT, ← pushes_append]
    show eval ν δ (pushes (is ++ ds) (pushes [S] (pushes ps ρ))) _ = _
    rw [eval_shift' (n := 1) rfl (by rw [List.length_append, li, lenT]), pushes_append]

/-- The steps, after the state family. -/
theorem steps_same (hp : Fit (sem ν g (coBlock e).tele) baseEnv ps) (S : V) (ρ ρ' : Env) :
    Same (sem ν δ (stack 0 (e.fields.map fun f => pis e.inputs (e.stepTy f.1)))) (push S (pushes ps ρ))
      (constTel (stepSets ν g e ps S)) ρ' := by
  refine Checked.stack_const ρ' ((List.map_map ..).trans (List.map_congr_left fun f hf => ?_))
  refine (h.inputs_eval hp S ρ _).trans ((Same.refl _ _).piT fun is hi => ?_)
  exact piSet_congr rfl fun w _ => h.step_eval (v := f.2) hp hi hf ρ

/-- The result of `Corec`, after the steps. -/
theorem corec_result (hp : Fit (sem ν g (coBlock e).tele) baseEnv ps) (lG : Gs.length = e.fields.length)
    (S : V) (ρ : Env) : eval ν δ (pushes Gs (push S (pushes ps ρ)))
      ((pis e.inputs (((e.self base us).shift 1 e.indices.length).shift 1 0)).shift e.fields.length 0) =
      piT (coIdx ν g e) (pushes ps baseEnv) fun is => piSet (appSets S is) fun _ => records ν g e ps is := by
  show eval ν δ (pushes [] (pushes Gs _)) _ = _
  rw [eval_shift' (c := 0) lG rfl, pushes, h.inputs_eval hp]
  refine (Same.refl _ _).piT fun is hi => piSet_congr rfl fun w _ => ?_
  show eval ν δ (pushes [] (pushes [w] (pushes is (pushes [S] (pushes ps ρ))))) _ = _
  rw [eval_shift' (n := 1) (c := 0) rfl rfl, pushes, eval_shift' (n := 1) rfl (coIdx_length hi)]
  exact h.self_eval hp hi ρ

theorem state_same (hp : Fit (sem ν g (coBlock e).tele) baseEnv ps) (ρ : Env) :
    eval ν δ (pushes ps ρ) (pis (e.indices.map Prod.fst) (.Sort v)) = stateSet ν g e ps (rank ν v) :=
  (eval_pis ..).trans ((h.idx_same hp ρ).piT fun _ _ => rfl)

omit h in
theorem steps_length (h : Fit (constTel (stepSets ν g e ps S)) ρ Gs) : Gs.length = e.fields.length := by
  simpa [stepSets] using constTel_length h

theorem corec_type (ρ : Env) : corecVal ν g e (rank ν v) ∈' eval ν δ ρ (e.corecTy base us v) := by
  rw [CoIndDecl.corecTy, eval_pis_append]
  refine (congrArg (_ ∈' ·) ((h.header.tele_same ρ).piT fun ps _ => rfl)).mpr (lamT_mem fun ps hp => ?_)
  show _ ∈' piSet (eval ν δ (pushes ps ρ) _) fun S => eval ν δ (push S (pushes ps ρ)) (pis (stack 0 _) _)
  rw [h.state_same hp]
  refine lamSet_mem_piSet fun S _ => ?_
  rw [eval_pis]
  refine (congrArg (_ ∈' ·) ((h.steps_same hp S ρ baseEnv).piT fun Gs hG =>
    h.corec_result hp (steps_length ((h.steps_same hp S ρ baseEnv).fit hG)) S ρ)).mpr ?_
  exact lamT_mem fun Gs hG => lamT_mem fun is hi => lamSet_mem_piSet fun w hw =>
    corec_mem (h.ok ps hp) hG hi hw

omit h in
theorem corecVal_app {l : Nat} (hp : Fit (sem ν g (coBlock e).tele) baseEnv ps)
    (hS : S ∈' stateSet ν g e ps l) (hG : Fit (constTel (stepSets ν g e ps S)) baseEnv Gs)
    (hi : Fit (coIdx ν g e) (pushes ps baseEnv) is) (hw : w ∈' appSets S is) :
    appSet (appSets (appSets (corecVal ν g e l) (ps ++ S :: Gs)) is) w =
      corecOf ν g e ps Gs (tup is) w := by
  rw [appSets_append, corecVal, lamT_beta hp]
  show appSet (appSets (appSets (appSet (lamSet _ _) S) Gs) is) w = _
  rw [appSet_lamSet hS, lamT_beta hG, lamT_beta hi, appSet_lamSet hw]

end CoChecked

theorem apps_append (f : Expr) (as bs : List Expr) : apps f (as ++ bs) = apps (apps f as) bs :=
  List.foldl_append

/-- The arguments of a `Corec`, in parts. -/
theorem corec_args {l : Limits} {c : Nat} {A B : List Expr} (h : CoChecked ν g δ U base us e)
    (hc : δ c us' = corecVal ν g e (rank ν v))
    (fits : Fits l ν δ ρ (apps (.Const c us') (A ++ B))) (lA : A.length = e.params.length + 1 + e.fields.length)
    (lB : B.length = e.indices.length + 1) : ∃ ps S Gs is w, A.map (eval ν δ ρ) = ps ++ S :: Gs ∧
      B.map (eval ν δ ρ) = is ++ [w] ∧ Fit (sem ν g (coBlock e).tele) baseEnv ps ∧
      S ∈' stateSet ν g e ps (rank ν v) ∧ Fit (constTel (stepSets ν g e ps S)) baseEnv Gs ∧
      Fit (coIdx ν g e) (pushes ps baseEnv) is ∧ w ∈' appSets S is := by
  have ty := h.corec_type (v := v) ρ
  rw [CoIndDecl.corecTy, eval_pis, ← hc] at ty
  rw [apps_append] at fits
  have fitA := Fits.fit (Fits.args fits).1 ty (by simp [sem, stack_length, lA]; omega)
  have tyB := piT_app ty fitA
  rw [sem_append] at fitA
  obtain ⟨ps, _, eA, hp, rest⟩ := fitA.split
  have hp := (h.header.tele_same ρ).fit hp
  cases rest with
  | @cons _ _ _ S Gs hS hG =>
  have hS := (congrArg (_ ∈' ·) (h.state_same (v := v) hp ρ)).mp hS
  have hG := (h.steps_same hp S ρ baseEnv).fit hG
  rw [eA, pushes_append] at tyB
  have eq : eval ν δ (pushes (S :: Gs) (pushes ps ρ)) ((pis e.inputs (((e.self base us).shift 1
      e.indices.length).shift 1 0)).shift e.fields.length 0) = eval ν δ (push S (pushes ps ρ))
        (pis e.inputs (((e.self base us).shift 1 e.indices.length).shift 1 0)) := by
    show eval ν δ (pushes [] (pushes Gs (push S (pushes ps ρ)))) _ = _
    rw [eval_shift' (c := 0) (CoChecked.steps_length hG) rfl]; rfl
  rw [eq, eval_pis] at tyB
  have fitB := Fits.fit fits (by rw [eval_apps, eA]; exact tyB) (by
    simp [sem, CoIndDecl.inputs, shiftTele_length, lB])
  obtain ⟨is, w, eB, hi, hw⟩ := h.inputs_split hp fitB
  exact ⟨ps, S, Gs, is, w, eA, eB, hp, hS, hG, hi, hw⟩

/-- The next observation, as `observe` builds it. -/
def nextTerm (e : CoIndDecl) (head : Expr) (vals : List Expr) (j : Nat) (f : FieldDecl) : Expr :=
  let p := e.params.length
  let pre := p + 1 + e.fields.length
  let next := apps (vals.getD (p + 1 + j) .Zero) (vals.drop pre)
  match f with
  | .Plain _ => next
  | .Rec _ ts js => recursive ts js (vals.take p ++ (vals.drop pre).take e.indices.length)
      (apps head (vals.take pre)) next

/-- Two instances of a field. -/
def Alike : FieldDecl → FieldDecl → Prop
  | .Plain _, .Plain _ => True
  | .Rec _ ts _, .Rec _ ts' _ => ts.length = ts'.length
  | _, _ => False

/-- ι is true for a projection at levels `us` and a `Corec` at levels `us'`. -/
theorem observe_eval {l : Limits} {cp cc : Nat} {vs : List Level} {u u' : Level} {args vals : List Expr}
    (h : CoChecked ν g δ U base us e) (h' : CoChecked ν g δ U base us' e')
    (hproj : δ cp us = coProj ν g e j) (hcorec : δ cc vs = corecVal ν g e' (rank ν v))
    (hf : e.fields[j]? = some (f, u)) (hf' : e'.fields[j]? = some (f', u')) (twin : Alike f f')
    (len : args.length = e.params.length + e.indices.length)
    (len' : vals.length = e'.params.length + 1 + e'.fields.length + e'.indices.length + 1)
    (fits : Fits l ν δ ρ (.App (apps (.Const cp us) args) (apps (.Const cc vs) vals))) :
    eval ν δ ρ (.App (apps (.Const cp us) args) (apps (.Const cc vs) vals)) =
      eval ν δ ρ (nextTerm e' (.Const cc vs) vals j f') := by
  -- the projection's arguments
  have ty := h.proj_type hf ρ
  rw [← hproj, CoIndDecl.projTy, eval_pis] at ty
  have fitP := Fits.fit (f := .Const cp us) (args := args ++ [apps (.Const cc vs) vals]) (ρ := ρ)
    (by rwa [apps_snoc]) ty (by simp [sem, CoIndDecl.tele, len, Nat.add_assoc])
  rw [CoIndDecl.tele, List.append_assoc, List.map_append, sem_append] at fitP
  obtain ⟨ps, _, eq, hp, rest⟩ := fitP.split
  have hp := (h.header.tele_same ρ).fit hp
  rw [sem_append] at rest
  obtain ⟨is, _, rfl, hi, last⟩ := rest.split
  have hi := (h.idx_same hp ρ).fit hi
  cases last with
  | cons hX last =>
  cases last
  have hX := (congrArg (_ ∈' ·) (h.self_eval hp hi ρ)).mp hX
  rw [← List.append_assoc] at eq
  obtain ⟨eqA, eqX⟩ := List.append_inj' eq rfl
  have eqX := (List.cons.inj eqX).1
  -- the arguments of `Corec`
  obtain ⟨ps', S, Gs, is', w, eqP, eqI, hp', hS, hG, hi', hw⟩ := corec_args (v := v) h' hcorec
    (A := vals.take (e'.params.length + 1 + e'.fields.length))
    (B := vals.drop (e'.params.length + 1 + e'.fields.length))
    (by rw [List.take_append_drop]; exact fits.2.1) (by rw [List.length_take]; omega)
    (by rw [List.length_drop]; omega)
  have lp' : ps'.length = e'.params.length := params_length hp'
  have li' := coIdx_length hi'
  have eqV : vals.map (eval ν δ ρ) = (ps' ++ S :: Gs) ++ (is' ++ [w]) := by
    rw [← eqP, ← eqI, ← List.map_append, List.take_append_drop]
  have made : eval ν δ ρ (apps (.Const cc vs) vals) = corecOf ν g e' ps' Gs (tup is') w := by
    rw [eval_apps, eqV, appSets_append, appSets_snoc, eval, hcorec]
    exact CoChecked.corecVal_app hp' hS hG hi' hw
  rw [← eqX, made] at hX
  have left : eval ν δ ρ (.App (apps (.Const cp us) args) (apps (.Const cc vs) vals)) =
      observeAt ν g e ps is j (corecOf ν g e' ps' Gs (tup is') w) := by
    rw [eval, made, eval_apps, eqA, eval, hproj, appSets_append, coProj, lamT_beta hp, lamT_beta hi,
      appSet_lamSet hX]
  have next : eval ν δ ρ (apps (vals.getD (e'.params.length + 1 + j) .Zero)
      (vals.drop (e'.params.length + 1 + e'.fields.length))) =
        appSets (Gs.getD j emptySet) (is' ++ [w]) := by
    have lG := CoChecked.steps_length hG
    have hj := (List.getElem?_eq_some_iff.mp hf').1
    have at' : (vals.map (eval ν δ ρ))[e'.params.length + 1 + j]? = some (Gs.getD j emptySet) := by
      rw [eqV, List.append_assoc, ← lp', List.getElem?_append_right (by omega), Nat.add_assoc,
        Nat.add_sub_cancel_left, Nat.add_comm 1, List.cons_append, List.getElem?_cons_succ,
        List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]
      rfl
    rw [eval_apps, eqI]
    refine congrArg (appSets · _) ?_
    rw [List.getElem?_map] at at'
    rw [List.getD_eq_getElem?_getD]
    cases hy : vals[e'.params.length + 1 + j]? with
    | none => simp [hy] at at'
    | some y => simpa [hy] using at'
  rw [left, observe_corec hX (coIdx_length hi) li' (fieldAt_nat hf) (fieldAt_nat hf') (by
    cases f <;> cases f' <;> exact twin)]
  cases f' with
  | Plain t => exact next.symm
  | Rec m ts js =>
    have free := h'.scopes _ (List.mem_of_getElem? hf')
    have actual : (vals.take e'.params.length ++ (vals.drop (e'.params.length + 1 + e'.fields.length)).take
        e'.indices.length).map (eval ν δ ρ) = ps' ++ is' := by
      rw [List.map_append, List.map_take, List.map_take, eqI, eqV, List.append_assoc,
        List.take_left' lp', List.take_left' li']
    have same := raw_tele (ν := ν) h'.header.old free.2.1 (CoChecked.agree hp' hi' ρ)
    refine Eq.trans ?_ (Checked.recursive_eval ts js _ _ _ ρ).symm
    rw [actual, pushes_append]
    refine same.lamT fun ds fit => ?_
    have lenT : ds.length = ts.length := by simpa [sem] using fit.length
    have idx := ((h'.ok ps' hp').child hi' (List.mem_of_getElem? hf')).2 ds fit
    have st := piT_app (step_mem hf' hG hi' hw) fit
    rw [next, eval_apps, eqP, eval, hcorec,
      ← raw_indices h'.header.old (lenT ▸ free.2.2) ((CoChecked.agree hp' hi' ρ).pushes ds)]
    exact (CoChecked.corecVal_app hp' hS hG idx st).symm

/-! ## The checks -/

/-- What `coind` in `nominal.rs` checks, for a record `e` at levels `us`, like `IndTyped`. -/
structure CoTyped (J J₁ : Ctx → Expr → Expr → Prop) (U base : Nat) (us : List Level) (e : CoIndDecl) :
    Prop where
  positive : CoPositive ⟨base, U⟩ e
  params : Domains J [] e.params
  indices : Domains J (e.params.map Prod.fst).reverse e.indices
  fields : ∀ f ∈ e.fields, J₁ e.tele.reverse
    (fieldTy base us e.params.length (e.params.length + e.indices.length) f.1) (.Sort f.2)

def CoIndChecked (ν : Nat → Nat) (D : Signature) (base k : Nat) (b : CoIndDecl) : Prop :=
  ∀ ls : List Level, ls.length = k → (∀ l ∈ ls, Valid D l) → Uses D base (b.added base k).count k ls →
    CoTyped (HasType ν D) (HasType ν (withFamilies D base (coBlock b) k)) D.universes base ls (b.inst ls)

theorem co_header (pos : CoPositive ⟨base, U⟩ e) (old : ∀ i, i < base → g i = δ i) :
    Header g δ U base (coBlock e) where
  old := old
  params := pos.1.2.1
  indices {i m} hm := by
    cases i with
    | zero => cases hm; exact pos.1.2.2.2.1
    | succ => cases hm

theorem co_ok (old : Extends ν D g base)
    (chk : CoIndChecked ν D base k b) (len : ls.length = k) (valid : ∀ l ∈ ls, Valid D l)
    (use : Uses D base (b.added base k).count k ls) (hp : Fit (sem ν g (coBlock (b.inst ls)).tele) baseEnv ps) : CoOk ν g (b.inst ls) ps := by
  have t := chk ls len valid use
  have okg := old.self
  have ok := low_valid (b := coBlock b) (k := k) (U := D.universes) old fun _ _ valid =>
    Header.at (b := coBlock b) (us := ls) (co_header t.positive low_old) valid
  have head : Header g (lowGlobals ν g base (coBlock b)) D.universes base (coBlock (b.inst ls)) :=
    co_header t.positive low_old
  have hs := t.positive.1.1.1
  have lp : ps.length = (b.inst ls).params.length := params_length hp
  have fam : ∀ {i : Nat} {m : IndDecl}, (coBlock (b.inst ls)).members[i]? = some m →
      lowGlobals ν g base (coBlock b) (base + i) ls = lowVal ν g (coBlock (b.inst ls)) m :=
    fun hm => low_fam (b := coBlock b) hm
  have sat {is} (hi : Fit (coIdx ν g (b.inst ls)) (pushes ps baseEnv) is) :
      Sat ν (lowGlobals ν g base (coBlock b)) (b.inst ls).tele.reverse (pushes (ps ++ is) baseEnv) := by
    have hp' := (head.tele_same (ν := ν) baseEnv).symm.fit hp
    have hi' := (head.idx_same (ν := ν) (i := 0) (m := ⟨(b.inst ls).indices, (b.inst ls).sort, []⟩)
      rfl hp baseEnv).symm.fit hi
    have := sat_pushes (G := []) (ν := ν) trivial (ts := (b.inst ls).tele)
      (by rw [CoIndDecl.tele, sem_append]; exact hp'.append hi')
    simpa using this
  have total {is} (hi : Fit (coIdx ν g (b.inst ls)) (pushes ps baseEnv) is) :
      (ps ++ is).length = (b.inst ls).params.length + (b.inst ls).indices.length := by
    rw [List.length_append, lp, coIdx_length hi]
  refine ⟨?_, fun {is t' u} hi hf => ?_, fun {is j ts js u} hi hf => ?_⟩
  · have satg := sat_pushes (G := []) (ν := ν) (γ := g) trivial hp
    exact domains_small okg t.indices hs (fun a ha => (t.positive.1.2.2.2.2 a ha).2) (by simpa using satg)
  · obtain ⟨⟨_, le⟩, raw⟩ := t.positive.2 _ hf
    have := (sort_value ok (t.fields _ hf) (sat hi)).1
    rw [coEnv, ← pushes_append]
    rw [eval_raw (ν := ν) raw head.old (fun _ _ _ => rfl)]
    exact ULevel_sub (rank_le hs le) (bound _ _) this
  · obtain ⟨⟨_, le⟩, raw⟩ := t.positive.2 _ hf
    obtain ⟨⟨m, hm, small, fits⟩, -⟩ := rec_ok ok head fam hp (total hi) (List.take_left' lp)
      (Nat.le_add_right _ _) raw (fun _ _ _ => rfl) (sat hi) (t.fields _ hf)
    rw [pushes_append] at small fits
    have : j = 0 := by
      have := (List.getElem?_eq_some_iff.mp hm).1
      simpa [coBlock] using this
    subst this
    cases hm
    exact ⟨small.mono (rank_le hs le) (bound _ _), fun ds fit => (fits ds fit).2⟩

/-! ## The constants -/

def coVal (ν : Nat → Nat) (g : Globals) (b : CoIndDecl) (k i : Nat) (ls : List Level) : V :=
  let e := b.inst (ls.take k)
  match i with
  | 0 => coFam ν g e
  | i+1 => if i < b.fields.length then coProj ν g e i else corecVal ν g e (rank ν (at' ls k))

def coGlobals (ν : Nat → Nat) (g : Globals) (base k : Nat) (b : CoIndDecl) : Globals := fun i ls =>
  if base ≤ i ∧ i < base + (b.added base k).count then coVal ν g b k (i - base) ls else g i ls

theorem co_lengths (b : CoIndDecl) (ls : List Level) : (b.inst ls).params.length = b.params.length ∧
    (b.inst ls).indices.length = b.indices.length ∧ (b.inst ls).fields.length = b.fields.length := by
  simp [CoIndDecl.inst, substDomains]

theorem co_field {F : Field} (h : (b.inst ls).fields[j]? = some F) (ls' : List Level) :
    ∃ F', (b.inst ls').fields[j]? = some F' ∧ Alike F'.1 F.1 := by
  simp only [CoIndDecl.inst, List.getElem?_map] at h ⊢
  cases hf : b.fields[j]? with
  | none => simp [hf] at h
  | some f =>
    simp only [hf, Option.map_some', Option.some.injEq] at h ⊢
    subst h
    refine ⟨_, rfl, ?_⟩
    obtain ⟨f, u⟩ := f
    cases f <;> simp [FieldDecl.substLevel, Alike]

theorem observe_some {a y : Expr} (h : b.observe base k i a = some y) :
    ∃ (us : List Level) (vals : List Expr) (F : Field),
      a = apps (.Const (base + 1 + b.fields.length) us) vals ∧ us.length = k + 1 ∧
      vals.length = b.params.length + 1 + b.fields.length + b.indices.length + 1 ∧
      (b.inst (us.take k)).fields[i]? = some F ∧
      y = nextTerm (b.inst (us.take k)) (.Const (base + 1 + b.fields.length) us) vals i F.1 := by
  have sp := apps_spine a
  simp only [CoIndDecl.observe] at h
  split at h
  · next c us vals eq =>
    rw [eq] at sp
    split at h
    · cases h
    · next f u hf =>
      split at h
      · next cond =>
        obtain ⟨rfl, l, lv⟩ := cond
        refine ⟨us, vals, (f, u), sp.symm, l, lv, hf, ?_⟩
        simp only [nextTerm, co_lengths]
        cases f <;> exact (Option.some.inj h).symm
      · cases h
  · cases h

/-- Records are admitted soundly. -/
theorem co_valid (old : Extends ν D g base)
    (chk : CoIndChecked ν D base k b) :
    Extends ν (D.extend base (b.added base k)) (coGlobals ν g base k b) (base + (b.added base k).count) := by
  intro δ usable agree used
  have count : (b.added base k).count = b.fields.length + 2 := rfl
  have before : ∀ i, i < base → g i = δ i := fun i hi => by
    rw [← agree i (by omega)]; funext ls; rw [coGlobals, if_neg (by omega)]
  have here {i ls} (hi : i < b.fields.length + 2) : δ (base + i) ls = coVal ν g b k i ls := by
    rw [← agree _ (by omega), coGlobals, if_pos (by omega), Nat.add_sub_cancel_left]
  have checked {us : List Level} (len : us.length = k) (valid : ∀ l ∈ us, Valid D l)
      (use : Uses D base (b.added base k).count k us) :
      CoChecked ν g δ D.universes base us (b.inst us) := by
    have t := chk us len valid use
    refine ⟨co_header t.positive before, fun f hf => (t.positive.2 f hf).2,
      fun ps hp => co_ok old chk len valid use hp, ?_⟩
    have := here (i := 0) (ls := us) (by omega)
    rwa [coVal, List.take_of_length_le (by omega)] at this
  have projs {us : List Level} {j : Nat} (len : us.length = k) (hj : j < b.fields.length) :
      δ (base + (j + 1)) us = coProj ν g (b.inst us) j := by
    rw [here (by omega), coVal, List.take_of_length_le (by omega)]
    simp only [if_pos hj]
  have made (us : List Level) : δ (base + (b.fields.length + 1)) us =
      corecVal ν g (b.inst (us.take k)) (rank ν (at' us k)) := by
    rw [here (by omega), coVal]
    simp only [if_neg (Nat.lt_irrefl _)]
  have use' {i ls} (hi : i < (b.added base k).count) (h : usable (base + i) ls) : D.usable (base + i) ls :=
    used _ _ (by omega) h
  refine (old δ usable before fun i ls lt h => used i ls (by omega) h).extend (a := b.added base k) (fun i ls hi len valid use ρ => ?_)
    (fun i ls args x y hi len valid use ht hr ρ fits => ?_) (fun _ _ _ _ _ _ _ _ s => nomatch s)
  · have lt : (ls.take k).length = k := by
      have : ls.length = if i < b.fields.length + 1 then k else k + 1 := len
      rw [List.length_take]; split at this <;> omega
    have ck := checked lt (fun l hl => valid l (List.mem_of_mem_take hl)) ⟨i, ls, hi, rfl, use' hi use⟩
    match i, hi, len with
    | 0, _, _ =>
      rw [here (by omega)]
      exact ck.header.family_type (i := 0) (m := ⟨(b.inst (ls.take k)).indices, _, []⟩) rfl ρ
        fun ps is hp hi => records_small (ck.ok ps hp) hi
    | i+1, hi, len =>
      rw [count] at hi
      by_cases hj : i < b.fields.length
      · have len : ls.length = k := by simpa [CoIndDecl.added, hj] using len
        have eq : ls.take k = ls := List.take_of_length_le (by omega)
        rw [eq] at ck
        obtain ⟨F, hF⟩ : ∃ F, (b.inst ls).fields[i]? = some F :=
          ⟨_, List.getElem?_eq_getElem (by rw [(co_lengths b ls).2.2]; exact hj)⟩
        rw [projs len hj]
        simp only [CoIndDecl.added, eq, hF]
        exact ck.proj_type hF ρ
      · obtain rfl : i = b.fields.length := by omega
        rw [made]
        simp only [CoIndDecl.added]
        rw [List.getElem?_eq_none (by rw [(co_lengths ..).2.2]; exact Nat.le_refl _)]
        exact ck.corec_type ρ
  · have hr : b.observe base k (i - 1) x = some y := hr
    have ht' : (if 0 < i ∧ i ≤ b.fields.length then some (b.params.length + b.indices.length)
      else none) = some args.length := ht
    split at ht'
    · next cond =>
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hj : j < b.fields.length := by omega
      have len : ls.length = k := by simpa [CoIndDecl.added, hj] using len
      obtain ⟨us, vals, F, rfl, lu, lv, hF, rfl⟩ := observe_some hr
      have valid' : ∀ l ∈ us, Valid D l := (Fits.args fits.2.1).1.1
      have ck := checked len valid ⟨_, ls, hi, List.take_of_length_le (by omega), use' hi use⟩
      have ck' := checked (us := us.take k) (by rw [List.length_take]; omega)
        (fun l hl => valid' l (List.mem_of_mem_take hl)) ⟨b.fields.length + 1, us, by omega, rfl, by
          have := (Fits.args fits.2.1).1.2
          rw [Nat.add_assoc, Nat.add_comm 1] at this
          exact use' (by omega) this⟩
      obtain ⟨F', hF', twin⟩ := co_field hF ls
      obtain ⟨p₁, r₁, n₁⟩ := co_lengths b ls
      obtain ⟨p₂, r₂, n₂⟩ := co_lengths b (us.take k)
      refine observe_eval (v := at' us k) ck ck' (projs len hj) ?_ hF' hF twin
        (by rw [p₁, r₁]; exact (Option.some.inj ht').symm) (by rw [p₂, r₂, n₂]; exact lv) fits
      rw [Nat.add_assoc, Nat.add_comm 1]
      exact made us
    · cases ht'

end
end K1.Model
