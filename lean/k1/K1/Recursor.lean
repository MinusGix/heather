import K1.Values

/-! The recursors of an inductive block: their value is in the generated type, and ι is true. -/

namespace K1.Model
open ZFSet Nominal Classical
noncomputable section

variable {ν : Nat → Nat} {g δ : Globals} {ρ : Env} {U base : Nat} {us us' rus : List Level}
  {v : Level} {e e' : IndBlock} {ps ps' xs is Cs Ms : List V} {c i j n l : Nat} {d d' : CtorDecl}
  {m : IndDecl} {x z X : V}

theorem sem_append (A B : List Expr) : sem ν δ (A ++ B) = sem ν δ A ++ sem ν δ B := List.map_append

theorem shiftTele_length (n c : Nat) (ts : List Expr) : (shiftTele n c ts).length = ts.length := by
  induction ts generalizing c with
  | nil => rfl
  | cons t ts ih => exact congrArg Nat.succ (ih _)

theorem fieldTys_length (p n : Nat) (F : List Field) : (fieldTys base us p n F).length = F.length := by
  induction F generalizing n with
  | nil => rfl
  | cons t ts ih => exact congrArg Nat.succ (ih _)

theorem stack_length (j : Nat) (ts : List Expr) : (stack j ts).length = ts.length := by
  induction ts generalizing j with
  | nil => rfl
  | cons t ts ih => exact congrArg Nat.succ (ih _)

theorem constTel_length {Ts as : List V} (h : Fit (constTel Ts) ρ as) : as.length = Ts.length := by
  simpa [constTel] using h.length

/-- The value of a recursor at arguments that fit. -/
theorem recVal_app (hp : Fit (sem ν g e.tele) baseEnv ps)
    (hC : Fit (constTel (motiveSets ν g e l ps)) baseEnv Cs)
    (hM : Fit (constTel (minorSets ν g e ps Cs)) baseEnv Ms)
    (hi : Fit (idxTel ν g m) (pushes ps baseEnv) is) (hx : x ∈' trees ν g e ps (ix i is)) :
    appSets (recVal ν g e l i m) (ps ++ (Cs ++ (Ms ++ (is ++ [x])))) = goOf ν g e ps Ms x := by
  rw [appSets_append, appSets_append, appSets_append, appSets_snoc, recVal, lamT_beta hp,
    lamT_beta hC, lamT_beta hM, lamT_beta hi, appSet_lamSet hx]

namespace Checked
variable (h : Checked ν g δ U base us e)
include h

def recTail (e : IndBlock) (base : Nat) (us : List Level) (i : Nat) (m : IndDecl) : List Expr :=
  shiftTele (e.members.length + e.allCtors.length) 0 (m.indices.map Prod.fst ++ [e.self base us i m])

omit h in
theorem tail_same (hC : Cs.length = e.members.length) (hM : Ms.length = e.allCtors.length) (ρ : Env) :
    Same (sem ν δ (recTail e base us i m)) (pushes Ms (pushes Cs (pushes ps ρ)))
      (sem ν δ (m.indices.map Prod.fst ++ [e.self base us i m])) (pushes ps ρ) := by
  rw [← pushes_append]
  exact shiftTele_same (fun i => (shift_pushes (Cs ++ Ms) [] (pushes ps ρ) i).trans
    (by rw [List.length_append, hC, hM]; rfl)) _

omit h in
theorem recTy_split : e.recTy base us v i m = pis (e.tele ++
    (stack 0 (e.members.mapIdx (e.motiveTy base us v)) ++
      (stack 0 (e.allCtors.mapIdx (e.minorTy base us)) ++ recTail e base us i m)))
    (apps (.Var (m.indices.length + 1 + e.allCtors.length + e.members.length - 1 - i))
      (slots (m.indices.length + 1) 0 (m.indices.length + 1))) := by
  simp only [IndBlock.recTy, IndBlock.common, List.append_assoc, recTail]

theorem rec_eval (hm : e.members[i]? = some m) (ρ : Env) : eval ν δ ρ (e.recTy base us v i m) =
    piT (sem ν g e.tele) baseEnv fun ps => piT (constTel (motiveSets ν g e (rank ν v) ps)) baseEnv
      fun Cs => piT (constTel (minorSets ν g e ps Cs)) baseEnv fun _ =>
        piT (idxTel ν g m) (pushes ps baseEnv) fun is =>
          piSet (trees ν g e ps (ix i is)) fun x => motiveAt e Cs (ix i is) x := by
  rw [recTy_split, eval_pis_append]
  refine (h.tele_same ρ).piT fun ps hp => ?_
  have hp := (h.tele_same ρ).fit hp
  rw [eval_pis_append]
  have s₁ := h.motives_same (v := v) hp ρ baseEnv
  refine s₁.piT fun Cs hC => ?_
  have lC : Cs.length = e.members.length := by
    simpa [motiveSets] using constTel_length (s₁.fit hC)
  rw [eval_pis_append]
  have s₂ := h.minors_same hp lC ρ baseEnv
  refine s₂.piT fun Ms hM => ?_
  have lM : Ms.length = e.allCtors.length := by
    simpa [minorSets] using constTel_length (s₂.fit hM)
  rw [eval_pis, (tail_same lC lM ρ).piT fun _ _ => rfl, sem_append, piT_append]
  refine (h.idx_same hm hp ρ).piT fun is hi => ?_
  have hi := (h.idx_same hm hp ρ).fit hi
  have li := idx_length hi
  refine piSet_congr (h.self_eval hm hp hi ρ) fun x _ => ?_
  have hiC : i < Cs.length := by rw [lC]; exact (List.getElem?_eq_some_iff.mp hm).1
  have flat : pushes (is ++ [x]) (pushes Ms (pushes Cs (pushes ps ρ))) =
      pushes (Ms ++ (is ++ [x])) (pushes Cs (pushes ps ρ)) := (pushes_append ..).symm
  show eval ν δ (pushes (is ++ [x]) (pushes Ms (pushes Cs (pushes ps ρ)))) _ = _
  rw [eval_apps, motiveAt_ix hm li, eval_slots (by simp [li]) _ _ (by omega), flat, ← lC]
  refine congr (congrArg appSets (eval_outer Cs _ _ (by simp [li, lM]; omega) hiC)) ?_
  rw [List.drop_zero, List.take_of_length_le (by simp [li])]

theorem rec_type (hm : e.members[i]? = some m) (ρ : Env) :
    recVal ν g e (rank ν v) i m ∈' eval ν δ ρ (e.recTy base us v i m) := by
  rw [h.rec_eval hm]
  refine lamT_mem fun ps hp => lamT_mem fun Cs hC => lamT_mem fun Ms hM => lamT_mem fun is hi =>
    lamSet_mem_piSet fun x hx => ?_
  refine (goOf_spec h.scopes ps Ms).2 (motiveAt e Cs) (fun c i d xs hs hc hx hh => ?_) _ _ hx
  have := constTel_fit hM (T := _) (i := c) (by rw [minorSets, List.getElem?_mapIdx, hc]; rfl)
  rw [step, appSets_append]
  exact piT_app (piT_app this hx) hh

/-- The arguments of a recursor, in parts. -/
theorem rec_args (hm : e.members[i]? = some m) {as : List V}
    (fit : Fit (sem ν δ (e.tele ++ (stack 0 (e.members.mapIdx (e.motiveTy base us v)) ++
      (stack 0 (e.allCtors.mapIdx (e.minorTy base us)) ++ recTail e base us i m)))) ρ as) :
    ∃ ps Cs Ms is x, as = ps ++ (Cs ++ (Ms ++ (is ++ [x]))) ∧
      Fit (sem ν g e.tele) baseEnv ps ∧
      Fit (constTel (motiveSets ν g e (rank ν v) ps)) baseEnv Cs ∧
      Fit (constTel (minorSets ν g e ps Cs)) baseEnv Ms ∧
      Fit (idxTel ν g m) (pushes ps baseEnv) is ∧ x ∈' trees ν g e ps (ix i is) := by
  rw [sem_append] at fit
  obtain ⟨ps, _, rfl, hp, fit⟩ := fit.split
  have hp := (h.tele_same ρ).fit hp
  rw [sem_append] at fit
  obtain ⟨Cs, _, rfl, hC, fit⟩ := fit.split
  have hC := (h.motives_same hp ρ baseEnv).fit hC
  have lC : Cs.length = e.members.length := by simpa [motiveSets] using constTel_length hC
  rw [sem_append] at fit
  obtain ⟨Ms, _, rfl, hM, fit⟩ := fit.split
  have hM := (h.minors_same hp lC ρ baseEnv).fit hM
  have lM : Ms.length = e.allCtors.length := by simpa [minorSets] using constTel_length hM
  have fit := (tail_same lC lM ρ).fit fit
  rw [sem_append] at fit
  obtain ⟨is, _, rfl, hi, fit⟩ := fit.split
  have hi := (h.idx_same hm hp ρ).fit hi
  cases fit with
  | cons hx last =>
    cases last
    exact ⟨ps, Cs, Ms, is, _, rfl, hp, hC, hM, hi, h.self_eval hm hp hi ρ ▸ hx⟩

omit h in
/-- One hypothesis of ι. -/
theorem recursive_eval (ts is actual : List Expr) (builder child : Expr) (ρ : Env) :
    eval ν δ ρ (recursive ts is actual builder child) =
      lamT (sem ν δ ts) (pushes (actual.map (eval ν δ ρ)) ρ) fun ds =>
        appSet (appSets (eval ν δ ρ builder)
          (is.map (eval ν δ (pushes ds (pushes (actual.map (eval ν δ ρ)) ρ)))))
          (appSets (eval ν δ ρ child) ds) := by
  have start := replaced_pushes (ν := ν) (γ := δ) actual 0 [] ρ
  have same := replaceTele_same start ts
  rw [recursive, eval_lams]
  refine same.lamT fun ds fit => ?_
  have len : ds.length = ts.length := by simpa [sem] using (same.fit fit).length
  have here := replaced_pushes (ν := ν) (γ := δ) actual 0 ds ρ
  rw [eval, eval_apps, eval_apps, shift_eval, shift_eval, ← len, drop_pushes, List.map_map,
    eval_slots rfl _ _ (by omega), List.drop_zero, List.take_length]
  refine congr (congrArg appSet (congrArg (appSets _) ?_)) rfl
  exact List.map_congr_left fun t _ => eval_replace here t

/-- The hypotheses of ι for the fields after `pre`. `h` is about the constructor's
levels, `e` and `ps` are the recursor's. -/
theorem iota_hyps {go : V → V} {e₁ : IndBlock} {ps₁ : List V} {vals prefix' : List Expr} {R : Nat}
    (app : ∀ j is y, y ∈' trees ν g e₁ ps₁ (ix j is) → (arities e)[j]? = some is.length →
      appSets (δ (R + j) rus) (prefix'.map (eval ν δ ρ) ++ (is ++ [y])) = go y)
    {F : List Field} {bad : List Nat} {pre suf : List V}
    (hp : ps.length = e.params.length)
    (hv : vals.map (eval ν δ ρ) = ps ++ (pre ++ suf))
    (free : Free ⟨base, U⟩ (arities e) (e.params.length + pre.length) bad F)
    (fit : Fit (fieldTel ν g (trees ν g e₁ ps₁) F) (pushes pre (pushes ps baseEnv)) suf) :
    (recFields pre.length F).map (fun f => eval ν δ ρ (recursive f.tele f.indices
      (vals.take (e.params.length + f.slot)) (apps (.Const (R + f.member) rus) prefix')
      (vals.getD (e.params.length + f.slot) .Zero))) =
    hypsOf ν g go F (pushes pre (pushes ps baseEnv)) suf := by
  induction F generalizing bad pre suf with
  | nil => cases fit; rfl
  | cons f F ih =>
    obtain ⟨f, u⟩ := f
    cases suf with
    | nil => cases f <;> cases fit
    | cons x suf =>
      have rest (bad') (free' : Free ⟨base, U⟩ (arities e) (e.params.length + pre.length + 1) bad' F)
          (fit' : Fit (fieldTel ν g (trees ν g e₁ ps₁) F) (push x (pushes pre (pushes ps baseEnv))) suf) :=
        ih (pre := pre ++ [x]) (bad := bad') (by simpa using hv)
          (by simpa [Nat.add_assoc] using free') (by rwa [pushes_append])
      rw [pushes_append, show (pre ++ [x]).length = pre.length + 1 by simp] at rest
      cases f with
      | Plain t => cases fit with | cons hx fit => exact rest _ free.2 fit
      | Rec j ts is => cases fit with
        | cons hx fit =>
          refine congr (congrArg List.cons ?_) (rest _ free.2 fit)
          have pick : (vals.map (eval ν δ ρ))[e.params.length + pre.length]? = some x := by
            rw [hv, ← hp, ← List.append_assoc, ← List.length_append,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          have child : eval ν δ ρ (vals.getD (e.params.length + pre.length) .Zero) = x := by
            rw [List.getElem?_map] at pick
            rw [List.getD_eq_getElem?_getD]
            cases hy : vals[e.params.length + pre.length]? with
            | none => simp [hy] at pick
            | some y => simpa [hy] using pick
          have front : (vals.take (e.params.length + pre.length)).map (eval ν δ ρ) = ps ++ pre := by
            rw [List.map_take, hv, ← List.append_assoc, List.take_left' (by simp [hp])]
          have closed : Agree (e.params.length + pre.length) bad (pushes pre (pushes ps baseEnv))
              (pushes pre (pushes ps ρ)) := by
            have := agree_closed (ps ++ pre) baseEnv ρ (bad := bad)
            rwa [List.length_append, hp, pushes_append, pushes_append] at this
          refine (recursive_eval ..).trans ?_
          rw [front, child, pushes_append]
          refine (raw_tele h.old free.1.2.1 closed).symm.lamT fun ds fit => ?_
          have fit := (raw_tele h.old free.1.2.1 closed).symm.fit fit
          have lenT : ds.length = ts.length := by simpa [sem] using fit.length
          rw [eval_apps, eval, ← raw_indices h.old (lenT ▸ free.1.2.2) (closed.pushes ds),
            ← appSets_snoc, appSets_append, ← appSets_append, ← appSets_append]
          exact app j _ _ (piT_app hx fit) (by rw [List.length_map]; exact free.1.1)

end Checked

/-- ι is true for the recursor at levels `us` and the constructor at levels `us'`. -/
theorem iota_eval (h : Checked ν g δ U base us e) (h' : Checked ν g δ U base us' e')
    (hrec : ∀ {j : Nat} {m : IndDecl}, e.members[j]? = some m →
      δ (base + e.members.length + e.allCtors.length + j) rus = recVal ν g e (rank ν v) j m)
    (arity : arities e = arities e')
    (lenM : e.members.length = e'.members.length)
    (hm : e.members[i]? = some m) (hc : e.allCtors[c]? = some (i, d))
    (hc' : e'.allCtors[c]? = some (i, d')) (twin : Twin d.fields d'.fields)
    {args vals : List Expr} {minor : Expr}
    (len : args.length = e.prefixLen + m.indices.length)
    (len' : vals.length = e'.params.length + d'.fields.length)
    (hminor : args[e.params.length + e.members.length + c]? = some minor)
    (fits : Fits U ν δ ρ (.App (apps (.Const (base + e.members.length + e.allCtors.length + i) rus) args)
      (apps (.Const (base + e.members.length + c) us') vals))) :
    eval ν δ ρ (.App (apps (.Const (base + e.members.length + e.allCtors.length + i) rus) args)
      (apps (.Const (base + e.members.length + c) us') vals)) =
    eval ν δ ρ (apps minor (vals.drop e'.params.length ++ (recFields 0 d'.fields).map fun f =>
      recursive f.tele f.indices (vals.take (e'.params.length + f.slot))
        (apps (.Const (base + e.members.length + e.allCtors.length + f.member) rus)
          (args.take e.prefixLen))
        (vals.getD (e'.params.length + f.slot) .Zero))) := by
  -- the recursor's arguments
  have typed := h.rec_type (v := v) hm ρ
  rw [Checked.recTy_split, eval_pis] at typed
  have fitR := Fits.fit (f := .Const (base + e.members.length + e.allCtors.length + i) rus)
    (args := args ++ [apps (.Const (base + e.members.length + c) us') vals]) (ρ := ρ)
    (by rwa [apps_snoc]) (by rw [eval, hrec hm]; exact typed)
    (by simp [sem, IndBlock.tele, Checked.recTail, shiftTele_length, stack_length, len,
          IndBlock.prefixLen]; omega)
  obtain ⟨ps, Cs, Ms, is, X, eq, hp, hC, hM, hi, hX⟩ := h.rec_args hm fitR
  have lp := Checked.params_length hp
  have lC : Cs.length = e.members.length := by simpa [motiveSets] using constTel_length hC
  have lM : Ms.length = e.allCtors.length := by simpa [minorSets] using constTel_length hM
  have li := Checked.idx_length hi
  rw [List.map_append, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc] at eq
  obtain ⟨eqA, eqX⟩ := List.append_inj' eq rfl
  have eqX := (List.cons.inj eqX).1
  -- the constructor's arguments
  have typed' := h'.ctor_type hc' ρ
  rw [IndBlock.ctorTy, eval_pis] at typed'
  have fitC := Fits.fit fits.2.1 (by rw [eval, lenM, h'.ctor hc']; exact typed')
    (by simp [sem, IndBlock.tele, fieldTys_length, len'])
  rw [sem_append] at fitC
  obtain ⟨ps', xs, eqV, hp', hx⟩ := fitC.split
  have hp' := (h'.tele_same ρ).fit hp'
  have hx := (h'.fields_start hc' hp' ρ).fit hx
  have node : X = node ν g ps' d' c xs := by
    rw [← eqX, eval_apps, eqV, eval, lenM, h'.ctor_app hc' hp' hx]
  subst node
  obtain ⟨fitE, eqG⟩ := trees_iota (g := g) (γ := g) (fun _ _ => rfl) h'.scopes hc hc' twin hx hX
    (goOf_spec h.scopes ps Ms).1
  -- both sides
  have left : eval ν δ ρ (.App (apps (.Const (base + e.members.length + e.allCtors.length + i) rus) args)
      (apps (.Const (base + e.members.length + c) us') vals)) = goOf ν g e ps Ms (Model.node ν g ps' d' c xs) := by
    rw [eval, eqX, eval_apps, eqA, ← appSets_snoc, eval, hrec hm]
    simpa only [List.append_assoc] using recVal_app hp hC hM hi hX
  have minorEq : eval ν δ ρ minor = Ms.getD c emptySet := by
    have := congrArg (Option.map (eval ν δ ρ)) hminor
    rw [← List.getElem?_map, eqA, List.append_assoc, List.getElem?_append_right
      (by rw [List.length_append]; omega), List.length_append, lp, lC, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [lM]; exact (List.getElem?_eq_some_iff.mp hc).1)] at this
    rw [List.getD_eq_getElem?_getD, this]; rfl
  have front : (args.take e.prefixLen).map (eval ν δ ρ) = ps ++ (Cs ++ Ms) := by
    rw [List.map_take, eqA, List.take_left' (by
      simp only [List.length_append, lp, lC, lM, IndBlock.prefixLen]), List.append_assoc]
  have hyps := h'.iota_hyps (rus := rus) (e₁ := e) (ps₁ := ps) (vals := vals)
    (prefix' := args.take e.prefixLen) (R := base + e.members.length + e.allCtors.length)
    (go := goOf ν g e ps Ms) (ρ := ρ) (fun j is y hy lj => ?_) (pre := []) (suf := xs)
    (Checked.params_length hp') (by simpa using eqV) (h'.scopes c i d' hc').1 fitE
  · rw [left, eqG, eval_apps, minorEq, List.map_append, List.map_drop, eqV,
      List.drop_left' (Checked.params_length hp'), List.map_map]
    exact congrArg (fun hs => appSets _ (xs ++ hs)) hyps.symm
  · rw [← arity, arities, List.getElem?_map] at lj
    cases hj : e.members[j]? with
    | none => simp [hj] at lj
    | some m' =>
      have lj : is.length = m'.indices.length := by simpa [hj] using lj.symm
      rw [front, hrec hj]
      simpa only [List.append_assoc] using
        recVal_app hp hC hM (trees_index (h.ok ps hp) hy hj lj) hy

end
end K1.Model
