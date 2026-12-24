import K1.Block

/-! The values of the constants that an inductive block adds, and the values of the types
that `Declare.lean` generates for them. The values are built from the old globals `g`.
The types are evaluated in globals `δ` that already have the new constants. -/

namespace K1.Model
open ZFSet Nominal Classical
noncomputable section

variable {ν : Nat → Nat} {g δ : Globals} {ρ : Env} {U base : Nat} {us : List Level} {v : Level}
  {e : IndBlock} {ps xs ls hs is Cs Ms : List V} {c i j n : Nat} {d : CtorDecl} {m : IndDecl} {x z : V}

/-! ## Telescopes in parts -/

theorem piT_append (S T : Tel) (ρ : Env) (k : List V → V) :
    piT (S ++ T) ρ k = piT S ρ fun as => piT T (pushes as ρ) fun bs => k (as ++ bs) := by
  induction S generalizing ρ k with
  | nil => rfl
  | cons s S ih => exact congrArg (piSet _) (funext fun x => ih _ _)

theorem eval_pis_append (A B : List Expr) (t : Expr) (ρ : Env) :
    eval ν δ ρ (pis (A ++ B) t) = piT (sem ν δ A) ρ fun as => eval ν δ (pushes as ρ) (pis B t) := by
  rw [pis, List.foldr_append]; exact eval_pis ..

theorem agree_closed (as : List V) (ρ ρ' : Env) {bad : List Nat} :
    Agree as.length bad (pushes as ρ) (pushes as ρ') := by
  intro i hi _
  rw [pushes_at, pushes_at, dif_pos hi, dif_pos hi]

theorem mapIdx_congr {α β : Type _} {l : List α} {f h : Nat → α → β}
    (H : ∀ i a, l[i]? = some a → f i a = h i a) : l.mapIdx f = l.mapIdx h := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_mapIdx, List.getElem?_mapIdx]
  cases e : l[i]? with
  | none => rfl
  | some a => exact congrArg some (H i a e)

theorem map_mapIdx {α β κ : Type _} (l : List α) (f : Nat → α → β) (h : β → κ) :
    (l.mapIdx f).map h = l.mapIdx fun i a => h (f i a) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_mapIdx, List.getElem?_mapIdx, Option.map_map]
  rfl

theorem constTel_fit {Ts as : List V} {ρ : Env} (h : Fit (constTel Ts) ρ as) {i : Nat} {T : V}
    (hT : Ts[i]? = some T) : as.getD i emptySet ∈' T := by
  induction Ts generalizing as ρ i with
  | nil => simp at hT
  | cons S Ts ih => cases h with
    | cons ha h => cases i with
      | zero => cases hT; exact ha
      | succ i => exact ih h hT

/-- A variable for one of the outer arguments. -/
theorem eval_outer (as bs : List V) (ρ : Env) {k j : Nat} (hk : bs.length = k) (hj : j < as.length) :
    eval ν δ (pushes bs (pushes as ρ)) (.Var (k + as.length - 1 - j)) = as.getD j emptySet := by
  subst hk
  rw [eval, pushes_at, dif_neg (by omega), pushes_at, dif_pos (by omega),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact getElem_congr_idx (by omega)

theorem appSets_snoc (f : V) (as : List V) (a : V) :
    appSets f (as ++ [a]) = appSet (appSets f as) a := appSets_append ..

/-! ## Values -/

section
variable (ν : Nat → Nat) (g : Globals) (e : IndBlock)

def idxTel (m : IndDecl) : Tel := sem ν g (m.indices.map Prod.fst)

def famVal (i : Nat) (m : IndDecl) : V :=
  lamT (sem ν g e.tele) baseEnv fun ps => lamT (idxTel ν g m) (pushes ps baseEnv) fun is =>
    trees ν g e ps (ix i is)

def ctorVal (c : Nat) (d : CtorDecl) : V :=
  lamT (sem ν g e.tele) baseEnv fun ps =>
    lamT (fieldTel ν g (trees ν g e ps) d.fields) (pushes ps baseEnv) fun xs => node ν g ps d c xs

/-- The motives as one function of index and tree. -/
def motiveAt (Cs : List V) (z x : V) : V :=
  let i := toNatSet (fstSet z)
  appSets (Cs.getD i emptySet)
    (untup ((e.members[i]?.map fun m => m.indices.length).getD 0) (sndSet z) ++ [x])

def motiveSets (l : Nat) (ps : List V) : List V := e.members.mapIdx fun i m =>
  piT (idxTel ν g m) (pushes ps baseEnv) fun is => piSet (trees ν g e ps (ix i is)) fun _ => ULevel l

def minorSets (ps Cs : List V) : List V := e.allCtors.mapIdx fun c d =>
  piT (fieldTel ν g (trees ν g e ps) d.2.fields) (pushes ps baseEnv) fun xs =>
    piT (constTel (hypSets ν g (motiveAt e Cs) d.2.fields (pushes ps baseEnv) xs)) baseEnv fun _ =>
      motiveAt e Cs (ix d.1 (d.2.results.map (eval ν g (pushes xs (pushes ps baseEnv)))))
        (node ν g ps d.2 c xs)

/-- What `trees_rec` proves about a recursor. -/
def IsRec (ps : List V) (σ : Nat → List V → List V → V) (go : V → V) : Prop :=
  (∀ c i d ls f, e.allCtors[c]? = some (i, d) →
    Fit (labelTel ν g d.fields) (pushes ps baseEnv) ls →
    f ∈' piSet (pos ν g d.fields (pushes ps baseEnv) ls)
      (fun b => trees ν g e ps (next ν g d.fields (pushes ps baseEnv) ls b)) →
    go (pairSet (label c ls) f) =
      σ c (values ν g d.fields (pushes ps baseEnv) ls (appSet f))
        (hyps ν g d.fields (pushes ps baseEnv) ls fun b => go (appSet f b))) ∧
  ∀ C : V → V → V,
    (∀ c i d xs hs, e.allCtors[c]? = some (i, d) →
      Fit (fieldTel ν g (trees ν g e ps) d.fields) (pushes ps baseEnv) xs →
      Fit (constTel (hypSets ν g C d.fields (pushes ps baseEnv) xs)) baseEnv hs →
      σ c xs hs ∈' C (ix i (d.results.map (eval ν g (pushes xs (pushes ps baseEnv)))))
        (node ν g ps d c xs)) →
    ∀ z x, x ∈' trees ν g e ps z → go x ∈' C z x

def step (Ms : List V) (c : Nat) (xs hs : List V) : V := appSets (Ms.getD c emptySet) (xs ++ hs)

instance : Nonempty (V → V) := ⟨id⟩

def goOf (ps Ms : List V) : V → V := epsilon (IsRec ν g e ps (step Ms))

def recVal (l i : Nat) (m : IndDecl) : V :=
  lamT (sem ν g e.tele) baseEnv fun ps => lamT (constTel (motiveSets ν g e l ps)) baseEnv fun Cs =>
    lamT (constTel (minorSets ν g e ps Cs)) baseEnv fun Ms =>
      lamT (idxTel ν g m) (pushes ps baseEnv) fun is =>
        lamSet (trees ν g e ps (ix i is)) (goOf ν g e ps Ms)

end

theorem goOf_spec {p : Prefix} {ar : List Nat} (ok : Scopes e p ar) (ps Ms : List V) :
    IsRec ν g e ps (step Ms) (goOf ν g e ps Ms) :=
  epsilon_spec (trees_rec (fun _ _ => rfl) ok (step Ms))

theorem motiveAt_ix (hm : e.members[i]? = some m) (len : is.length = m.indices.length) :
    motiveAt e Cs (ix i is) x = appSets (Cs.getD i emptySet) (is ++ [x]) := by
  simp only [motiveAt, ix, fstSet_pairSet, sndSet_pairSet, toNatSet_natOfNat, hm, Option.map_some',
    Option.getD_some, ← len, untup_tup]

/-! ## Checked blocks -/

def arities (e : IndBlock) : List Nat := e.members.map fun m => m.indices.length

/-- Parameters and indices only use old globals. -/
structure Header (g δ : Globals) (U base : Nat) (e : IndBlock) : Prop where
  old : ∀ i, i < base → g i = δ i
  params : Nominal.Tele ⟨base, U⟩ 0 [] e.tele
  indices : ∀ {i : Nat} {m : IndDecl}, e.members[i]? = some m →
    Nominal.Tele ⟨base, U⟩ e.params.length [] (m.indices.map Prod.fst)

/-- A block at given levels, with everything that the checks of the kernel give, and
globals `δ` that have its families and constructors. -/
structure Checked (ν : Nat → Nat) (g δ : Globals) (U base : Nat) (us : List Level) (e : IndBlock) :
    Prop extends Header g δ U base e where
  scopes : Scopes e ⟨base, U⟩ (arities e)
  ok : ∀ ps, Fit (sem ν g e.tele) baseEnv ps → BlockOk ν g e ps
  fam : ∀ {i : Nat} {m : IndDecl}, e.members[i]? = some m → δ (base + i) us = famVal ν g e i m
  ctor : ∀ {c i : Nat} {d : CtorDecl}, e.allCtors[c]? = some (i, d) →
    δ (base + e.members.length + c) us = ctorVal ν g e c d

theorem params_length (fit : Fit (sem ν g e.tele) baseEnv ps) : ps.length = e.params.length := by
  simpa [sem, IndBlock.tele] using fit.length

theorem idx_length {ρ : Env} (fit : Fit (idxTel ν g m) ρ is) : is.length = m.indices.length := by
  simpa [idxTel, sem] using fit.length

namespace Header
variable (h : Header g δ U base e)
include h

theorem tele_same (ρ : Env) : Same (sem ν δ e.tele) ρ (sem ν g e.tele) baseEnv :=
  (raw_tele h.old h.params fun _ hi => absurd hi (Nat.not_lt_zero _)).symm

theorem idx_same (hm : e.members[i]? = some m) (hp : Fit (sem ν g e.tele) baseEnv ps) (ρ : Env) :
    Same (sem ν δ (m.indices.map Prod.fst)) (pushes ps ρ) (idxTel ν g m) (pushes ps baseEnv) :=
  (raw_tele h.old (h.indices hm) (params_length hp ▸ agree_closed _ _ _)).symm

/-- The type of a family, with any value `T` that is small enough. -/
theorem family_type (hm : e.members[i]? = some m) (ρ : Env) {T : List V → List V → V}
    (hT : ∀ ps is, Fit (sem ν g e.tele) baseEnv ps → Fit (idxTel ν g m) (pushes ps baseEnv) is →
      T ps is ∈' ULevel (rank ν m.sort)) :
    (lamT (sem ν g e.tele) baseEnv fun ps => lamT (idxTel ν g m) (pushes ps baseEnv) (T ps)) ∈'
      eval ν δ ρ (e.familyTy m) := by
  rw [IndBlock.familyTy, eval_pis_append, (h.tele_same ρ).piT fun ps hp =>
    (eval_pis ..).trans ((h.idx_same hm ((h.tele_same ρ).fit hp) ρ).piT fun is _ => rfl)]
  exact lamT_mem fun ps hp => lamT_mem fun is hi => hT ps is hp hi

end Header

namespace Checked
variable (h : Checked ν g δ U base us e)
include h

theorem fam_app (hm : e.members[i]? = some m) (hp : Fit (sem ν g e.tele) baseEnv ps)
    (hi : Fit (idxTel ν g m) (pushes ps baseEnv) is) :
    appSets (δ (base + i) us) (ps ++ is) = trees ν g e ps (ix i is) := by
  rw [h.fam hm, appSets_append, famVal, lamT_beta hp, lamT_beta hi]

/-- A family applied to the parameters and indices in scope. -/
theorem self_eval (hm : e.members[i]? = some m) (hp : Fit (sem ν g e.tele) baseEnv ps)
    (hi : Fit (idxTel ν g m) (pushes ps baseEnv) is) (ρ : Env) :
    eval ν δ (pushes is (pushes ps ρ)) (e.self base us i m) = trees ν g e ps (ix i is) := by
  have len : (ps ++ is).length = e.params.length + m.indices.length := by
    rw [List.length_append, params_length hp, idx_length hi]
  rw [IndBlock.self, eval_apps, ← pushes_append, eval_slots len _ _ (by omega), List.drop_zero, ← len,
    List.take_length]
  exact h.fam_app hm hp hi

/-- The types of the fields. `as` are the parameters and the fields so far. -/
theorem fields_same {F : List Field} {bad : List Nat} {l : Nat} {R : Env → Prop} {η : Env}
    {as : List V} (hp : Fit (sem ν g e.tele) baseEnv ps) (len : as.length = n)
    (take : as.take e.params.length = ps) (free : Free ⟨base, U⟩ (arities e) n bad F)
    (a : Agree n bad η (pushes as baseEnv))
    (ok : FieldsOk ν g e.members (pushes ps baseEnv) l R F η) (ρ : Env) :
    Same (sem ν δ (fieldTys base us e.params.length n F)) (pushes as ρ)
      (fieldTel ν g (trees ν g e ps) F) (pushes as baseEnv) := by
  have le : e.params.length ≤ n := by
    have := congrArg List.length take
    rw [List.length_take, params_length hp] at this; omega
  induction F generalizing n bad η as with
  | nil => exact .nil
  | cons f F ih =>
    obtain ⟨f, u⟩ := f
    have closed : Agree n bad (pushes as baseEnv) (pushes as ρ) := len ▸ agree_closed _ _ _
    have more (x : V) : (as ++ [x]).length = n + 1 ∧ (as ++ [x]).take e.params.length = ps ∧
        ∀ ρ, push x (pushes as ρ) = pushes (as ++ [x]) ρ := by
      refine ⟨by simp [len], ?_, fun ρ => (pushes_append as [x] ρ).symm⟩
      rw [List.take_append_of_le_length (by omega), take]
    cases f with
    | Plain t =>
      refine .cons (eval_raw free.1 h.old closed).symm fun x hx => ?_
      obtain ⟨l₁, t₁, p₁⟩ := more x
      rw [p₁, p₁]
      refine ih l₁ t₁ free.2 (p₁ baseEnv ▸ a.push x) (ok.2 x ?_) (Nat.le_succ_of_le le)
      have := eval_raw (ν := ν) (γ := g) (δ := g) free.1 (fun i _ => rfl) a
      rw [this, eval_raw free.1 h.old closed]; exact hx
    | Rec j ts is =>
      obtain ⟨⟨m, hm, _, fits⟩, ok⟩ := ok
      have old := raw_tele (ν := ν) h.old free.1.2.1 closed
      refine .cons ?_ fun x hx => ?_
      · refine (eval_pis ts _ _).trans (old.symm.piT fun ds fit => ?_)
        have fit := old.symm.fit fit
        have lenT : ds.length = ts.length := by simpa [sem] using fit.length
        have total : (as ++ ds).length = n + ts.length := by rw [List.length_append, len, lenT]
        have args : (List.range e.params.length).map (fun i => Expr.Var (n + ts.length - 1 - i)) =
            slots (n + ts.length) 0 e.params.length := by simp [slots]
        rw [args, eval_apps, List.map_append, ← pushes_append, eval_slots total _ _ (by omega),
          List.drop_zero, List.take_append_of_le_length (by omega), take, pushes_append,
          ← raw_indices h.old (lenT ▸ free.1.2.2) (closed.pushes ds)]
        refine h.fam_app hm hp ?_
        have fit' := (raw_tele (ν := ν) (g := g) (γ := g) (fun _ _ => rfl) free.1.2.1 a).symm.fit fit
        have := (fits ds fit').2
        rwa [raw_indices (fun _ _ => rfl) (lenT ▸ free.1.2.2) (a.pushes ds)] at this
      · obtain ⟨l₁, t₁, p₁⟩ := more x
        rw [p₁, p₁]
        exact ih l₁ t₁ free.2 (p₁ baseEnv ▸ a.bind _ x) ok (Nat.le_succ_of_le le)

theorem fields_start (hc : e.allCtors[c]? = some (i, d)) (hp : Fit (sem ν g e.tele) baseEnv ps)
    (ρ : Env) : Same (sem ν δ (fieldTys base us e.params.length e.params.length d.fields)) (pushes ps ρ)
      (fieldTel ν g (trees ν g e ps) d.fields) (pushes ps baseEnv) := by
  obtain ⟨m, _, ok⟩ := (h.ok ps hp).ctors hc
  exact h.fields_same hp (params_length hp) (List.take_of_length_le (Nat.le_of_eq (params_length hp)))
    (h.scopes c i d hc).1 (fun _ _ _ => rfl) ok ρ

/-- The results of a constructor fit the indices of its member. -/
theorem results_fit (hc : e.allCtors[c]? = some (i, d)) (hp : Fit (sem ν g e.tele) baseEnv ps)
    (hx : Fit (fieldTel ν g (trees ν g e ps) d.fields) (pushes ps baseEnv) xs) :
    ∃ m, e.members[i]? = some m ∧ Fit (idxTel ν g m) (pushes ps baseEnv)
      (d.results.map (eval ν g (pushes xs (pushes ps baseEnv)))) := by
  obtain ⟨m, hm, ok⟩ := (h.ok ps hp).ctors hc
  refine ⟨m, hm, ?_⟩
  have lab := (fields_label (g := g) (γ := g) (fun _ _ => rfl) (h.scopes c i d hc).1
    (fun _ _ _ => rfl) hx).1
  have := fields_result ok lab
  rwa [results_eq (g := g) (γ := g) (fun _ _ => rfl) h.scopes hc
    (hx.length.trans (fieldTel_length ..))] at this

theorem results_old (hc : e.allCtors[c]? = some (i, d)) (hp : ps.length = e.params.length)
    (hx : xs.length = d.fields.length) (ρ : Env) : d.results.map (eval ν δ (pushes xs (pushes ps ρ))) =
      d.results.map (eval ν g (pushes xs (pushes ps baseEnv))) := by
  rw [← pushes_append, ← pushes_append]
  refine (raw_indices h.old (h.scopes c i d hc).2 ?_).symm
  have := agree_closed (ps ++ xs) baseEnv ρ (bad := used [] d.fields)
  rwa [List.length_append, hp, hx] at this

theorem ctor_type (hc : e.allCtors[c]? = some (i, d)) (ρ : Env) :
    ctorVal ν g e c d ∈' eval ν δ ρ (e.ctorTy base us i d) := by
  have eq : eval ν δ ρ (e.ctorTy base us i d) = piT (sem ν g e.tele) baseEnv fun ps =>
      piT (fieldTel ν g (trees ν g e ps) d.fields) (pushes ps baseEnv) fun xs =>
        trees ν g e ps (ix i (d.results.map (eval ν g (pushes xs (pushes ps baseEnv))))) := by
    rw [IndBlock.ctorTy, eval_pis_append]
    refine (h.tele_same ρ).piT fun ps hp => ?_
    have hp := (h.tele_same ρ).fit hp
    refine (eval_pis ..).trans ((h.fields_start hc hp ρ).piT fun xs hx => ?_)
    have hx := (h.fields_start hc hp ρ).fit hx
    have lp := params_length hp
    have lx := hx.length.trans (fieldTel_length ..)
    have len : (ps ++ xs).length = e.params.length + d.fields.length := by
      rw [List.length_append, lp, lx]
    rw [eval_apps, List.map_append, h.results_old hc lp lx, ← pushes_append,
      eval_slots len _ _ (by omega), List.drop_zero, List.take_left' lp]
    obtain ⟨m, hm, fit⟩ := h.results_fit hc hp hx
    exact h.fam_app hm hp fit
  rw [eq]
  exact lamT_mem fun ps _ => lamT_mem fun xs hx => node_mem (fun _ _ => rfl) h.scopes hc hx

theorem ctor_app (hc : e.allCtors[c]? = some (i, d)) (hp : Fit (sem ν g e.tele) baseEnv ps)
    (hx : Fit (fieldTel ν g (trees ν g e ps) d.fields) (pushes ps baseEnv) xs) :
    appSets (δ (base + e.members.length + c) us) (ps ++ xs) = node ν g ps d c xs := by
  rw [h.ctor hc, appSets_append, ctorVal, lamT_beta hp, lamT_beta hx]

/-! ## The recursor's type -/

omit h in
theorem stack_const {ts : List Expr} {Ts : List V} {ρ : Env} (ρ' : Env)
    (eq : ts.map (eval ν δ ρ) = Ts) : Same (sem ν δ (stack 0 ts)) ρ (constTel Ts) ρ' := by
  have := stack_same (ν := ν) (γ := δ) ts [] ρ ρ'
  rwa [show (ts.map fun t (_ : Env) => eval ν δ ρ t) = constTel Ts by
    rw [← eq, constTel, List.map_map]; rfl] at this

theorem motives_same (hp : Fit (sem ν g e.tele) baseEnv ps) (ρ ρ' : Env) :
    Same (sem ν δ (stack 0 (e.members.mapIdx (e.motiveTy base us v)))) (pushes ps ρ)
      (constTel (motiveSets ν g e (rank ν v) ps)) ρ' := by
  refine stack_const ρ' ((map_mapIdx ..).trans (mapIdx_congr fun i m hm => ?_))
  rw [IndBlock.motiveTy, eval_pis_append]
  refine (h.idx_same hm hp ρ).piT fun is hi => ?_
  exact congrArg (piSet · _) (h.self_eval hm hp ((h.idx_same hm hp ρ).fit hi) ρ)

/-- The types of the hypotheses, after the fields `pre` and the hypotheses `hs`. -/
theorem hyps_same (hC : Cs.length = e.members.length) (hp : ps.length = e.params.length)
    {F : List Field} {bad : List Nat} {pre suf : List V}
    (free : Free ⟨base, U⟩ (arities e) (e.params.length + pre.length) bad F)
    (len : suf.length = F.length) (hs : List V) (ρ ρ' : Env) :
    Same (sem ν δ (e.hypTys (pre ++ suf).length hs.length (recFields pre.length F)))
      (pushes hs (pushes (pre ++ suf) (pushes Cs (pushes ps ρ))))
      (constTel (hypSets ν g (motiveAt e Cs) F (pushes pre (pushes ps baseEnv)) suf)) ρ' := by
  induction F generalizing bad pre suf hs ρ' with
  | nil => exact .nil
  | cons f F ih => cases suf with
    | nil => cases len
    | cons x suf =>
      obtain ⟨f, u⟩ := f
      have len := Nat.succ.inj len
      have assoc : pre ++ x :: suf = (pre ++ [x]) ++ suf := by simp
      have step : (pre ++ [x]).length = pre.length + 1 := by simp
      have rest (bad') (free' : Free ⟨base, U⟩ (arities e) (e.params.length + pre.length + 1) bad' F)
          (hs ρ') := ih (pre := pre ++ [x]) (bad := bad') (by rwa [step]) len hs ρ'
      rw [← assoc, step, pushes_append pre [x]] at rest
      cases f with
      | Plain t => exact rest _ free.2 hs ρ'
      | Rec j ts is =>
        refine .cons ?_ fun y _ => ?_
        · show eval ν δ _ (e.hypTy _ _ ⟨pre.length, j, ts, is⟩) = _
          have closed : Agree (e.params.length + pre.length) bad (pushes pre (pushes ps baseEnv))
              (pushes pre (pushes ps ρ)) := by
            have := agree_closed (ps ++ pre) baseEnv ρ (bad := bad)
            rwa [List.length_append, hp, pushes_append, pushes_append] at this
          have env : pushes hs (pushes (pre ++ x :: suf) (pushes Cs (pushes ps ρ))) =
              pushes ((x :: suf) ++ hs) (pushes pre (pushes Cs (pushes ps ρ))) := by
            simp only [pushes_append]
          have later : ((x :: suf) ++ hs).length = (pre ++ x :: suf).length + hs.length - pre.length := by
            simp only [List.length_append, List.length_cons]; omega
          have same := ((shiftTele_same (ν := ν) (γ := δ) (r := pushes ((x :: suf) ++ hs)
              (pushes pre (pushes Cs (pushes ps ρ)))) (c := 0) (n := ((x :: suf) ++ hs).length)
              (fun i => shift_pushes ((x :: suf) ++ hs) [] (pushes pre (pushes Cs (pushes ps ρ))) i) (shiftTele Cs.length pre.length ts)).trans
            (shiftTele_same (fun i => shift_pushes Cs pre (pushes ps ρ) i) ts)).trans
              (raw_tele h.old free.1.2.1 closed).symm
          rw [IndBlock.hypTy, eval_pis, env, ← later, ← hC]
          refine same.piT fun ds fit => ?_
          have lenT : ds.length = ts.length := by simpa [sem] using (same.fit fit).length
          obtain ⟨m, hm⟩ : ∃ m, e.members[j]? = some m ∧ is.length = m.indices.length := by
            have := free.1.1
            rw [arities, List.getElem?_map] at this
            cases hm : e.members[j]? with
            | none => simp [hm] at this
            | some m => exact ⟨m, rfl, by simpa [hm] using this.symm⟩
          have hj : j < Cs.length := by rw [hC]; exact (List.getElem?_eq_some_iff.mp hm.1).1
          have all : (pre ++ (x :: suf) ++ hs ++ ds).length =
              (pre ++ x :: suf).length + hs.length + ts.length := by
            simp only [List.length_append, lenT]
          rw [motiveAt_ix hm.1 (by rw [List.length_map]; exact hm.2), appSets_snoc, eval, eval_apps,
            eval_apps]
          have flat : pushes ds (pushes ((x :: suf) ++ hs) (pushes pre (pushes Cs (pushes ps ρ)))) =
              pushes (pre ++ (x :: suf) ++ hs ++ ds) (pushes Cs (pushes ps ρ)) := by
            simp only [pushes_append]
          refine congr (congrArg appSet (congr (congrArg appSets ?_) ?_))
            (congr (congrArg appSets ?_) ?_)
          · rw [flat]; exact eval_outer Cs _ _ all hj
          · rw [List.map_map, raw_indices h.old (lenT ▸ free.1.2.2) (closed.pushes ds)]
            refine List.map_congr_left fun t _ => ?_
            refine (eval_shift' rfl lenT _ _).trans ?_
            have := eval_shift' (ν := ν) (γ := δ) (as := Cs) (bs := pre ++ ds) rfl
              (by rw [List.length_append, lenT]) (pushes ps ρ) t
            rwa [pushes_append, pushes_append] at this
          · rw [flat, eval, pushes_at, dif_pos (by rw [all]; simp; omega)]
            simp only [all]
            have : (pre ++ (x :: suf) ++ hs ++ ds)[pre.length]? = some x := by simp
            rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← this]
            congr 1; simp; omega
          · rw [flat, eval_slots all _ _ (Nat.le_refl _)]
            have : (pre ++ x :: suf).length + hs.length = (pre ++ (x :: suf) ++ hs).length := by simp; omega
            rw [this, List.drop_left, ← lenT, List.take_length]
        · have := rest _ free.2 (hs ++ [y]) (push y ρ')
          rwa [show (hs ++ [y]).length = hs.length + 1 by simp, pushes_append hs [y]] at this

theorem minors_same (hp : Fit (sem ν g e.tele) baseEnv ps) (hC : Cs.length = e.members.length)
    (ρ ρ' : Env) : Same (sem ν δ (stack 0 (e.allCtors.mapIdx (e.minorTy base us))))
      (pushes Cs (pushes ps ρ)) (constTel (minorSets ν g e ps Cs)) ρ' := by
  refine stack_const ρ' ((map_mapIdx ..).trans (mapIdx_congr fun c d hc => ?_))
  obtain ⟨i, d⟩ := d
  have lp := params_length hp
  have fs : Same (sem ν δ (shiftTele e.members.length 0
      (fieldTys base us e.params.length e.params.length d.fields))) (pushes Cs (pushes ps ρ))
      (fieldTel ν g (trees ν g e ps) d.fields) (pushes ps baseEnv) :=
    (shiftTele_same (hC ▸ fun i => shift_pushes Cs [] _ i) _).trans (h.fields_start hc hp ρ)
  rw [IndBlock.minorTy, eval_pis_append]
  refine fs.piT fun xs hx => ?_
  have hx := fs.fit hx
  have lx := hx.length.trans (fieldTel_length ..)
  have hy := h.hyps_same (pre := []) (suf := xs) hC lp (h.scopes c i d hc).1 lx [] ρ baseEnv
  simp only [List.nil_append, List.length_nil, pushes, lx] at hy
  refine (eval_pis ..).trans (hy.piT fun hs hh => ?_)
  obtain ⟨m, hm, fit⟩ := h.results_fit hc hp hx
  have lh : hs.length = (e.hypTys d.fields.length 0 (recFields 0 d.fields)).length := by
    simpa [sem] using hh.length
  have hi : i < Cs.length := by rw [hC]; exact (List.getElem?_eq_some_iff.mp hm).1
  have len : (ps ++ Cs ++ xs ++ hs).length = e.params.length + e.members.length + d.fields.length +
      (e.hypTys d.fields.length 0 (recFields 0 d.fields)).length := by
    simp only [List.length_append, lp, hC, lx, lh]
  have flat : pushes hs (pushes xs (pushes Cs (pushes ps ρ))) = pushes (ps ++ Cs ++ xs ++ hs) ρ := by
    simp only [pushes_append]
  rw [motiveAt_ix hm (idx_length fit), appSets_snoc, eval, eval_apps, eval_apps]
  refine congr (congrArg appSet (congr (congrArg appSets ?_) ?_)) ?_
  · rw [← pushes_append, ← hC]
    exact eval_outer Cs (xs ++ hs) _ (by rw [List.length_append, lx, lh]) hi
  · rw [List.map_map, ← h.results_old hc lp lx ρ]
    refine List.map_congr_left fun t _ => ?_
    refine (eval_shift' (bs := []) lh rfl _ _).trans ?_
    exact eval_shift' hC lx _ _
  · rw [List.map_append, flat, eval_slots len _ _ (by omega),
      eval_slots len _ _ (by dsimp only; omega)]
    refine (congrArg (appSets _) (congr (congrArg List.append ?_) ?_)).trans (h.ctor_app hc hp hx)
    · simp [List.append_assoc, List.take_left' lp]
    · rw [List.append_assoc, List.drop_left' (by rw [List.length_append, lp, hC]), List.take_left' lx]

end Checked
end
end K1.Model
