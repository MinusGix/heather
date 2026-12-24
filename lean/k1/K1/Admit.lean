import K1.Recursor

/-! What the kernel checks before it admits an inductive block, and that this is enough
for the model. The field types mention the block's families, so they are checked in a
signature that already has them. To find out that the trees are small, that signature first
gets another model: a family is the largest set of the previous universe. -/

namespace K1.Model
open ZFSet Nominal Classical
noncomputable section

variable {ν : Nat → Nat} {D : Signature} {g γ δ : Globals} {ρ η : Env} {G : Ctx} {base n k i j U : Nat}
  {us ls : List Level} {u v w s : Level} {e : IndBlock} {b : IndBlock} {ps as xs : List V}
  {m : IndDecl} {d : CtorDecl}

/-! ## The checks -/

/-- Each domain is checked under the previous ones. `J` says what has which type. -/
def Domains (J : Ctx → Expr → Expr → Prop) : Ctx → List Domain → Prop
  | _, [] => True
  | G, (t, u) :: ts => J G t (.Sort u) ∧ Domains J (t :: G) ts

/-- So is each field, and then `R`, the check of the results. -/
def FieldsTyped (J : Ctx → Expr → Expr → Prop) (base : Nat) (us : List Level) (p : Nat)
    (R : Ctx → Nat → Prop) : Ctx → Nat → List Field → Prop
  | G, n, [] => R G n
  | G, n, (f, u) :: F => J G (fieldTy base us p n f) (.Sort u) ∧
      FieldsTyped J base us p R (fieldTy base us p n f :: G) (n+1) F

/-- Only the families of a block. -/
def familiesOnly (b : IndBlock) (k : Nat) : Added where
  count := b.members.length
  arity _ := k
  ty i ls := match (b.inst ls).members[i]? with
    | some d => (b.inst ls).familyTy d
    | none => .Nat
  target _ := none
  rule _ _ _ _ := none
  struct _ _ _ := none

/-- While a block is checked, its families are there as names, at any levels. This doesn't
count as a use of the block. -/
def withFamilies (D : Signature) (base : Nat) (b : IndBlock) (k : Nat) : Signature :=
  { D.extend base (familiesOnly b k) with
    usable := fun i ls => base ≤ i ∧ i < base + b.members.length ∨ D.usable i ls }

/-- What `ind` in `nominal.rs` checks, for a block `e` at levels `us` after `base` globals with
`U` level parameters in scope. `J` types terms, and `J₁` those that can name the families. The levels in `e` are the sorts that the checks find. `Positive` has the scope
checks and the bounds on these sorts. -/
structure IndTyped (J J₁ : Ctx → Expr → Expr → Prop) (U base : Nat) (us : List Level) (e : IndBlock) :
    Prop where
  positive : Positive ⟨base, U⟩ e
  params : Domains J [] e.params
  indices : ∀ m ∈ e.members, Domains J e.tele.reverse m.indices
  ctors : ∀ {c i : Nat} {d : CtorDecl}, e.allCtors[c]? = some (i, d) →
    FieldsTyped J₁ base us e.params.length (fun G n => ∃ u, J₁ G
      (apps (.Const (base + i) us) (slots n 0 e.params.length ++ d.results)) (.Sort u))
      e.tele.reverse e.params.length d.fields

/-! ## Adding constants -/

theorem _root_.K1.InstanceOf.old {a : Added} (hi : InstanceOf (D.extend n a) i ls)
    (h : ¬ (n ≤ i ∧ i < n + a.count)) : InstanceOf D i ls :=
  ⟨by simpa only [Signature.extend, if_neg h] using hi.1, hi.2⟩

/-- New constants keep a signature valid, if they are valid themselves. -/
theorem EnvValid.extend {a : Added} (old : EnvValid ν D δ)
    (const : ∀ i ls, i < a.count → ls.length = a.arity i → (∀ l ∈ ls, Valid D l) →
      D.usable (n + i) ls → ∀ ρ,
      δ (n + i) ls ∈' eval ν δ ρ (a.ty i ls))
    (rule : ∀ i ls (args : List Expr) x y, i < a.count → ls.length = a.arity i →
      (∀ l ∈ ls, Valid D l) → D.usable (n + i) ls → a.target i = some args.length → a.rule i ls args x = some y → ∀ ρ,
      Fits D.limits ν δ ρ (.App (apps (.Const (n + i) ls) args) x) →
        eval ν δ ρ (.App (apps (.Const (n + i) ls) args) x) = eval ν δ ρ y)
    (struct : ∀ i ls ps fs, i < a.count → ls.length = a.arity i → (∀ l ∈ ls, Valid D l) →
      D.usable (n + i) ls →
      a.struct i ls ps = some fs → ∀ (ρ : Env) {x y : V},
      x ∈' eval ν δ ρ (apps (.Const (n + i) ls) ps) → y ∈' eval ν δ ρ (apps (.Const (n + i) ls) ps) →
      (∀ (i : Nat) (f : Expr), fs[i]? = some f →
        appSet (eval ν δ ρ f) x = appSet (eval ν δ ρ f) y) → x = y) :
    EnvValid ν (D.extend n a) δ := by
  have new {i ls} (hi : InstanceOf (D.extend n a) i ls) (h : n ≤ i ∧ i < n + a.count) :
      i - n < a.count ∧ ls.length = a.arity (i - n) ∧ (∀ l ∈ ls, Valid D l) ∧ n + (i - n) = i :=
    ⟨by omega, by simpa only [Signature.extend, if_pos h, Option.some_inj, eq_comm] using hi.1,
      hi.2, by omega⟩
  refine ⟨old.top, fun {i ls} hi use ρ => ?_, fun {i ls args x y} hi t r ρ f => ?_,
    fun {i ls ps fs} hi use s ρ x y hx hy => ?_⟩
  · by_cases h : n ≤ i ∧ i < n + a.count
    · obtain ⟨lt, len, valid, eq⟩ := new hi h
      simp only [Signature.extend, if_pos h]
      exact ⟨by simpa only [eq] using const (i - n) ls lt len valid (eq.symm ▸ use) ρ, nofun⟩
    · simpa only [Signature.extend, if_neg h] using old.const (hi.old h) use ρ
  · by_cases h : n ≤ i ∧ i < n + a.count
    · obtain ⟨lt, len, valid, eq⟩ := new hi h
      simp only [Signature.extend, if_pos h] at t r
      have := rule (i - n) ls args x y lt len valid (eq.symm ▸ (Fits.args f.1).1.2) t r ρ
      rw [eq] at this
      exact this f
    · simp only [Signature.extend, if_neg h] at t r
      exact old.rule (hi.old h) t r ρ f
  · by_cases h : n ≤ i ∧ i < n + a.count
    · obtain ⟨lt, len, valid, eq⟩ := new hi h
      simp only [Signature.extend, if_pos h] at s
      have := struct (i - n) ls ps fs lt len valid (eq.symm ▸ use) s ρ (x := x) (y := y)
      rw [eq] at this
      exact this hx hy
    · simp only [Signature.extend, if_neg h] at s
      exact old.struct (hi.old h) use s ρ hx hy

/-! ## Inversion in the model -/

theorem rank_le (hs : s.Canonical) (h : u.isLeq s = true) : rank ν u ≤ rank ν s := by
  have := (Level.isLeq_iff_eval hs).mp h ν
  simp only [rank]; omega

theorem pi_parts (ok : EnvValid ν D γ) {a t : Expr} (h : HasType ν D G (.Pi a t) (.Sort w))
    (hρ : Sat ν γ G ρ) : ∃ u v, HasType ν D G a (.Sort u) ∧ HasType ν D (a :: G) t (.Sort v) ∧
      rank ν u ≤ rank ν w ∧ rank ν v ≤ rank ν w := by
  cases h with
  | direct h => cases h with | pi ha ht => exact ⟨_, _, ha, ht, left_le .., right_le ..⟩
  | change h c => cases h with
    | pi ha ht =>
      have := ULevel_inj (bound _ _) (bound _ _) (fundamental ok c ρ hρ).2
      exact ⟨_, _, ha, ht, this ▸ left_le .., this ▸ right_le ..⟩

theorem sort_value (ok : EnvValid ν D γ) {t : Expr} (h : HasType ν D G t (.Sort u))
    (hρ : Sat ν γ G ρ) : eval ν γ ρ t ∈' ULevel (rank ν u) ∧ Fits D.limits ν γ ρ t :=
  (fundamental ok (.nil h) ρ hρ).1

theorem sat_pushes {ts : List Expr} (hρ : Sat ν γ G ρ) (fit : Fit (sem ν γ ts) ρ as) :
    Sat ν γ (ts.reverse ++ G) (pushes as ρ) := by
  induction ts generalizing G ρ as with
  | nil => cases fit; exact hρ
  | cons t ts ih => cases fit with
    | cons ha fit =>
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (ρ := push _ ρ) (extend hρ ha) fit

/-- The domains of a Π in some universe are in that universe, and so is its codomain. -/
theorem pis_parts (ok : EnvValid ν D γ) {ts : List Expr} {t : Expr}
    (h : HasType ν D G (pis ts t) (.Sort w)) (hρ : Sat ν γ G ρ) :
    Small (rank ν w) (sem ν γ ts) ρ ∧ ∀ ds, Fit (sem ν γ ts) ρ ds →
      ∃ v, HasType ν D (ts.reverse ++ G) t (.Sort v) ∧ rank ν v ≤ rank ν w := by
  induction ts generalizing G ρ w with
  | nil => exact ⟨trivial, fun _ _ => ⟨w, h, Nat.le_refl _⟩⟩
  | cons a ts ih =>
    obtain ⟨u, v, ha, ht, lu, lv⟩ := pi_parts ok h hρ
    refine ⟨⟨ULevel_sub lu (bound _ _) (sort_value ok ha hρ).1, fun x hx =>
      ((ih ht (extend hρ hx)).1).mono lv (bound _ _)⟩, fun ds fit => ?_⟩
    cases fit with
    | cons hx fit =>
      obtain ⟨v', ht', lv'⟩ := (ih ht (extend hρ hx)).2 _ fit
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ⟨v', ht', Nat.le_trans lv' lv⟩

theorem domains_small (ok : EnvValid ν D γ) {ts : List Domain} (h : Domains (HasType ν D) G ts)
    (hs : s.Canonical) (le : ∀ a ∈ ts, a.2.isLeq s = true) (hρ : Sat ν γ G ρ) :
    Small (rank ν s) (sem ν γ (ts.map Prod.fst)) ρ := by
  induction ts generalizing G ρ with
  | nil => trivial
  | cons a ts ih =>
    exact ⟨ULevel_sub (rank_le hs (le a List.mem_cons_self)) (bound _ _) (sort_value ok h.1 hρ).1,
      fun x hx => ih h.2 (fun a ha => le a (List.mem_cons_of_mem _ ha)) (extend hρ hx)⟩

/-! ## The first model of the families -/

/-- An inhabited set that is in universe `l` and in no smaller one. -/
def low : Nat → V
  | 0 => unitSet
  | l+1 => ULevel l

theorem low_mem {l : Nat} (hl : l ≤ 3) : low l ∈' ULevel l := by
  cases l with
  | zero => exact unitSet_mem_ULevel hl
  | succ l => exact ULevel_succ_mem (by omega)

theorem low_le {l k : Nat} (hl : l ≤ 3) (h : low l ∈' ULevel k) : l ≤ k := by
  cases l with
  | zero => exact Nat.zero_le _
  | succ l => exact ULevel_mem_lt (by omega) h

theorem low_inhabited {l : Nat} (hl : l ≤ 3) : emptySet ∈' low l := by
  cases l with
  | zero => exact mem_unitSet.mpr rfl
  | succ l => exact emptySet_mem_ULevel (by omega)

def lowVal (ν : Nat → Nat) (g : Globals) (e : IndBlock) (m : IndDecl) : V :=
  lamT (sem ν g e.tele) baseEnv fun ps =>
    lamT (idxTel ν g m) (pushes ps baseEnv) fun _ => low (rank ν m.sort)

/-- A family that is applied to the parameters and to `is` in a typed term. -/
theorem fam_fits (h : Header g γ U base e) (hm : e.members[i]? = some m)
    (fam : γ (base + i) us = lowVal ν g e m) (hp : Fit (sem ν g e.tele) baseEnv ps)
    (len : as.length = n) (take : as.take e.params.length = ps) (le : e.params.length ≤ n)
    {is : List Expr} (li : is.length = m.indices.length) {l : Limits}
    (fits : Fits l ν γ (pushes as baseEnv)
      (apps (.Const (base + i) us) (slots n 0 e.params.length ++ is))) :
    Fit (idxTel ν g m) (pushes ps baseEnv) (is.map (eval ν γ (pushes as baseEnv))) ∧
    eval ν γ (pushes as baseEnv) (apps (.Const (base + i) us) (slots n 0 e.params.length ++ is)) =
      low (rank ν m.sort) := by
  have front : (slots n 0 e.params.length ++ is).map (eval ν γ (pushes as baseEnv)) =
      ps ++ is.map (eval ν γ (pushes as baseEnv)) := by
    rw [List.map_append, eval_slots len _ _ (by omega), List.drop_zero, take]
  have ty := h.family_type (ν := ν) hm baseEnv (T := fun _ _ => low (rank ν m.sort))
    fun _ _ _ _ => low_mem (bound _ _)
  rw [IndBlock.familyTy, eval_pis] at ty
  have := Fits.fit fits (by rw [eval, fam]; exact ty) (by simp [sem, slots, IndBlock.tele, li])
  rw [front, sem_append] at this
  obtain ⟨bs, cs, eq, hb, hc⟩ := this.split
  have hb := (h.tele_same baseEnv).fit hb
  obtain ⟨rfl, rfl⟩ := List.append_inj eq ((params_length hp).trans (params_length hb).symm)
  have fi := (h.idx_same hm hb baseEnv).fit hc
  exact ⟨fi, by rw [eval_apps, front, eval, fam, appSets_append, lowVal, lamT_beta hp, lamT_beta fi]⟩

/-- A recursive field is small, and its indices fit. In the first model it has an element.
`as` has the parameters and earlier fields in that model, and `η` has labels. -/
theorem rec_ok (ok : EnvValid ν D γ) (h : Header g γ U base e)
    (fam : ∀ {i : Nat} {m : IndDecl}, e.members[i]? = some m → γ (base + i) us = lowVal ν g e m)
    (hp : Fit (sem ν g e.tele) baseEnv ps) (len : as.length = n) (take : as.take e.params.length = ps)
    (le : e.params.length ≤ n) {bad : List Nat} {ts is : List Expr}
    (free : CheckField ⟨base, U⟩ (arities e) n bad (.Rec j ts is))
    (a : Agree n bad η (pushes as baseEnv)) (sat : Sat ν γ G (pushes as baseEnv))
    (ty : HasType ν D G (fieldTy base us e.params.length n (.Rec j ts is)) (.Sort u)) :
    (∃ m : IndDecl, e.members[j]? = some m ∧ Small (rank ν u) (sem ν g ts) η ∧
      ∀ ds, Fit (sem ν g ts) η ds → rank ν m.sort ≤ rank ν u ∧
        Fit (idxTel ν g m) (pushes ps baseEnv) (is.map (eval ν g (pushes ds η)))) ∧
    ∃ x, x ∈' eval ν γ (pushes as baseEnv) (fieldTy base us e.params.length n (.Rec j ts is)) := by
  obtain ⟨small, body⟩ := pis_parts ok (ts := ts) ty sat
  have same := raw_tele (ν := ν) h.old free.2.1 a
  obtain ⟨m, hm, lm⟩ : ∃ m, e.members[j]? = some m ∧ is.length = m.indices.length := by
    have := free.1
    rw [arities, List.getElem?_map] at this
    cases hm : e.members[j]? with
    | none => simp [hm] at this
    | some m => exact ⟨m, rfl, by simpa [hm] using this.symm⟩
  have inner {ds} (fit : Fit (sem ν γ ts) (pushes as baseEnv) ds) :
      ds.length = ts.length ∧ Fit (idxTel ν g m) (pushes ps baseEnv)
        (is.map (eval ν γ (pushes ds (pushes as baseEnv)))) ∧
      eval ν γ (pushes ds (pushes as baseEnv)) (apps (.Const (base + j) us)
        ((List.range e.params.length).map (fun i => Expr.Var (n + ts.length - 1 - i)) ++ is)) =
          low (rank ν m.sort) := by
    obtain ⟨v, hv, -⟩ := body ds fit
    have lenT : ds.length = ts.length := by simpa [sem] using fit.length
    have total : (as ++ ds).length = n + ts.length := by rw [List.length_append, len, lenT]
    have args : (List.range e.params.length).map (fun i => Expr.Var (n + ts.length - 1 - i)) =
        slots (n + ts.length) 0 e.params.length := by simp [slots]
    have fits := (sort_value ok hv (sat_pushes sat fit)).2
    rw [args, ← pushes_append] at fits ⊢
    exact ⟨lenT, fam_fits h hm (fam hm) hp total
      (by rw [List.take_append_of_le_length (by omega), take]) (by omega) lm fits⟩
  refine ⟨⟨m, hm, small_same same.symm small, fun ds fit => ?_⟩,
    lamT (sem ν γ ts) (pushes as baseEnv) fun _ => emptySet, ?_⟩
  · have fit := same.fit fit
    obtain ⟨lenT, fi, val⟩ := inner fit
    obtain ⟨v, hv, lv⟩ := body ds fit
    have := (sort_value ok hv (sat_pushes sat fit)).1
    rw [val] at this
    exact ⟨Nat.le_trans (low_le (bound _ _) this) lv,
      (raw_indices (ν := ν) h.old (lenT ▸ free.2.2) (a.pushes ds)).symm ▸ fi⟩
  · refine (congrArg (_ ∈' ·) (eval_pis ts _ _)).mpr (lamT_mem fun ds fit => ?_)
    rw [(inner fit).2.2]
    exact low_inhabited (bound _ _)

/-- The fields are small, and their indices and the results fit. -/
theorem fields_ok (ok : EnvValid ν D γ) (h : Header g γ U base e)
    (fam : ∀ {i : Nat} {m : IndDecl}, e.members[i]? = some m → γ (base + i) us = lowVal ν g e m)
    (hp : Fit (sem ν g e.tele) baseEnv ps) (hs : s.Canonical) {R : Env → Prop} {res : List Expr}
    {R' : Ctx → Nat → Prop}
    (last : ∀ {G n bad as} {η : Env}, as.length = n → as.take e.params.length = ps →
      e.params.length ≤ n → (∀ t ∈ res, Raw ⟨base, U⟩ n bad t) → Agree n bad η (pushes as baseEnv) →
      Sat ν γ G (pushes as baseEnv) → R' G n → R η)
    {F : List Field} {bad : List Nat} (len : as.length = n) (take : as.take e.params.length = ps)
    (scope : Fields ⟨base, U⟩ (arities e) s n bad res F)
    (a : Agree n bad η (pushes as baseEnv)) (sat : Sat ν γ G (pushes as baseEnv))
    (typed : FieldsTyped (HasType ν D) base us e.params.length R' G n F) :
    FieldsOk ν g e.members (pushes ps baseEnv) (rank ν s) R F η := by
  have le : e.params.length ≤ n := by
    have := congrArg List.length take
    rw [List.length_take, params_length hp] at this; omega
  induction F generalizing n bad η as G with
  | nil => exact last len take le scope a sat typed
  | cons f F ih =>
    obtain ⟨f, u⟩ := f
    obtain ⟨⟨_, ule⟩, free, scope⟩ := scope
    obtain ⟨ty, typed⟩ := typed
    have more (x : V) : (as ++ [x]).length = n + 1 ∧ (as ++ [x]).take e.params.length = ps ∧
        push x (pushes as baseEnv) = pushes (as ++ [x]) baseEnv := by
      refine ⟨by simp [len], ?_, (pushes_append as [x] _).symm⟩
      rw [List.take_append_of_le_length (by omega), take]
    have lu := rank_le (ν := ν) hs ule
    cases f with
    | Plain t =>
      have eq := eval_raw (ν := ν) free h.old a
      refine ⟨eq ▸ ULevel_sub lu (bound _ _) (sort_value ok ty sat).1, fun x hx => ?_⟩
      obtain ⟨l₁, t₁, p₁⟩ := more x
      exact ih l₁ t₁ scope (p₁ ▸ a.push x) (p₁ ▸ extend sat (eq ▸ hx)) typed (by omega)
    | Rec j ts is =>
      obtain ⟨⟨m, hm, small, fits⟩, x, hx⟩ := rec_ok ok h fam hp len take le free a sat ty
      refine ⟨⟨m, hm, small.mono lu (bound _ _), fun ds fit =>
        ⟨Nat.le_trans (fits ds fit).1 lu, (fits ds fit).2⟩⟩, ?_⟩
      obtain ⟨l₁, t₁, p₁⟩ := more x
      exact ih l₁ t₁ scope (p₁ ▸ a.bind _ _) (p₁ ▸ extend sat hx) typed (by omega)

/-! ## Instances of a block -/

theorem inst_ctors (b : IndBlock) (ls : List Level) :
    (b.inst ls).allCtors = b.allCtors.map fun x => (x.1, x.2.substLevel (at' ls)) := by
  simp only [IndBlock.allCtors, IndBlock.inst, List.map_flatten]
  congr 1
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, List.getElem?_mapIdx]
  cases b.members[i]? <;> simp [IndDecl.substLevel]

theorem inst_lengths (b : IndBlock) (ls : List Level) : (b.inst ls).params.length = b.params.length ∧
    (b.inst ls).members.length = b.members.length ∧
    (b.inst ls).allCtors.length = b.allCtors.length := by
  rw [inst_ctors]; simp [IndBlock.inst, substDomains]

theorem inst_arities (b : IndBlock) (ls : List Level) : arities (b.inst ls) = arities b := by
  simp [arities, IndBlock.inst, IndDecl.substLevel, substDomains, Function.comp_def]

theorem inst_member {b : IndBlock} (hm : (b.inst ls).members[i]? = some m) :
    ∃ m', b.members[i]? = some m' ∧ m'.indices.length = m.indices.length := by
  have := congrArg (·[i]?) (inst_arities b ls)
  simp only [arities, List.getElem?_map, hm] at this
  cases hm' : b.members[i]? with
  | none => simp [hm'] at this
  | some m' => exact ⟨m', rfl, by simpa [hm'] using this.symm⟩

theorem inst_twin (F : List Field) (σ τ : Nat → Level) :
    Twin (F.map fun f => (f.1.substLevel σ, f.2.subst σ)) (F.map fun f => (f.1.substLevel τ, f.2.subst τ)) := by
  induction F with
  | nil => exact .nil
  | cons f F ih =>
    obtain ⟨f, u⟩ := f
    cases f with
    | Plain => exact .plain ih
    | Rec => exact .child (by simp) (by simp) ih

/-- The same constructor at two instances. -/
theorem inst_same {b : IndBlock} {ls' : List Level} {c : Nat} {d' : CtorDecl}
    (h : (b.inst ls').allCtors[c]? = some (i, d')) :
    ∃ d, (b.inst ls).allCtors[c]? = some (i, d) ∧ Twin d.fields d'.fields := by
  rw [inst_ctors, List.getElem?_map] at h ⊢
  cases hd : b.allCtors[c]? with
  | none => simp [hd] at h
  | some x =>
    simp only [hd, Option.map_some', Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl, inst_twin ..⟩

theorem ctor_member {c : Nat} (h : e.allCtors[c]? = some (i, d)) :
    ∃ m, e.members[i]? = some m ∧ d ∈ m.ctors := by
  have := List.mem_of_getElem? h
  rw [IndBlock.allCtors, List.mem_flatten] at this
  obtain ⟨l, hl, hd⟩ := this
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hl
  rw [List.getElem?_mapIdx] at hj
  cases hm : e.members[j]? with
  | none => simp [hm] at hj
  | some m =>
    simp only [hm, Option.map_some', Option.some.injEq] at hj
    subst hj
    obtain ⟨c, hc, eq⟩ := List.mem_map.mp hd
    cases eq
    exact ⟨m, hm, hc⟩

/-! ## From the checks to the model -/

theorem fields_free {p : Prefix} {ar bad : List Nat} {res : List Expr} {F : List Field}
    (h : Fields p ar s n bad res F) :
    Free p ar n bad F ∧ ∀ t ∈ res, Raw p (n + F.length) (used bad F) t := by
  induction F generalizing n bad with
  | nil => exact ⟨trivial, h⟩
  | cons f F ih =>
    obtain ⟨f, u⟩ := f
    obtain ⟨free, raw⟩ := ih h.2.2
    refine ⟨⟨h.2.1, free⟩, ?_⟩
    rw [List.length_cons, Nat.add_comm F.length, ← Nat.add_assoc]
    exact raw

theorem positive_header (pos : Positive ⟨base, U⟩ e) (old : ∀ i, i < base → g i = γ i) :
    Header g γ U base e where
  old := old
  params := by
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ pos.1
    exact (pos.2 m hm).1.2.1
  indices hm := (pos.2 _ (List.mem_of_getElem? hm)).1.2.2.2.1

/-- Scopes don't depend on the levels. -/
theorem raw_levels {σ τ : Nat → Level} {p q : Prefix} (hb : p.base = q.base) (hτ : ∀ i, Good q (τ i)) {e : Expr}
    {bad : List Nat} (h : Raw p n bad (e.substLevel σ)) : Raw q n bad (e.substLevel τ) := by
  have good (u : Level) : Good q (u.subst τ) :=
    ⟨u.canonical_subst fun i => (hτ i).1, u.subst_bound fun i => (hτ i).2⟩
  induction e generalizing n bad <;> simp_all [Expr.substLevel, Raw]

theorem tele_levels {σ τ : Nat → Level} {p q : Prefix} (hb : p.base = q.base) (hτ : ∀ i, Good q (τ i))
    {ts : List Domain} {bad : List Nat} (h : Tele p n bad ((substDomains σ ts).map Prod.fst)) :
    Tele q n bad ((substDomains τ ts).map Prod.fst) := by
  induction ts generalizing n bad with
  | nil => trivial
  | cons t ts ih => exact ⟨raw_levels hb hτ h.1, ih h.2⟩

theorem at_good {p : Prefix} {ls : List Level} (h : ∀ l ∈ ls, Good p l) (i : Nat) : Good p (at' ls i) := by
  rw [at']
  cases h' : ls[i]? with
  | none => exact ⟨⟨.nil, nofun⟩, nofun⟩
  | some l => exact h l (List.mem_of_getElem? h')

theorem Header.at {us : List Level} (h : Header g γ U base (b.inst us)) (valid : ∀ l ∈ ls, Good ⟨base, U⟩ l) :
    Header g γ U base (b.inst ls) where
  old := h.old
  params := tele_levels rfl (at_good valid) h.params
  indices {i m} hm := by
    simp only [IndBlock.inst, List.getElem?_map] at hm
    cases hm' : b.members[i]? with
    | none => simp [hm'] at hm
    | some m' =>
      simp only [hm', Option.map_some', Option.some.injEq] at hm
      subst hm
      have := h.indices (i := i) (m := m'.substLevel (at' us)) (by simp [IndBlock.inst, hm'])
      rw [(inst_lengths b us).1] at this
      rw [(inst_lengths b ls).1]
      exact tele_levels rfl (at_good valid) this

/-- The globals of the first model. -/
def lowGlobals (ν : Nat → Nat) (g : Globals) (base : Nat) (b : IndBlock) : Globals := fun i ls =>
  if base ≤ i ∧ i < base + b.members.length then
    match (b.inst ls).members[i - base]? with
    | some m => lowVal ν g (b.inst ls) m
    | none => emptySet
  else g i ls

theorem low_old (i : Nat) (hi : i < base) : g i = lowGlobals ν g base b i := by
  funext ls; rw [lowGlobals, if_neg (by omega)]

theorem low_fam (hm : (b.inst ls).members[i]? = some m) :
    lowGlobals ν g base b (base + i) ls = lowVal ν g (b.inst ls) m := by
  have := (List.getElem?_eq_some_iff.mp hm).1
  rw [(inst_lengths b ls).2.1] at this
  rw [lowGlobals, if_pos (by omega), Nat.add_sub_cancel_left, hm]

/-- The development uses one of `count` constants at the levels `ls`. The last level of a
recursor is another one, for the motives. -/
def Uses (D : Signature) (base count k : Nat) (ls : List Level) : Prop :=
  ∃ i us, i < count ∧ us.take k = ls ∧ D.usable (base + i) us

/-- The checks for all levels that are used. -/
def IndChecked (ν : Nat → Nat) (D : Signature) (base k count : Nat) (b : IndBlock) : Prop :=
  ∀ ls : List Level, ls.length = k → (∀ l ∈ ls, Valid D l) → Uses D base count k ls →
    IndTyped (HasType ν D) (HasType ν (withFamilies D base b k)) D.universes base ls (b.inst ls)

/-- The entries of a signature stay valid with later globals, and also when the development uses
other instances of those. -/
def Extends (ν : Nat → Nat) (D : Signature) (g : Globals) (n : Nat) : Prop :=
  ∀ (δ : Globals) (u : Nat → List Level → Prop), (∀ i, i < n → g i = δ i) →
    (∀ i ls, i < n → u i ls → D.usable i ls) → EnvValid ν { D with usable := u } δ

theorem Extends.self (h : Extends ν D g n) : EnvValid ν D g :=
  h g D.usable (fun _ _ => rfl) fun _ _ _ h => h

theorem low_valid (old : Extends ν D g base)
    (head : ∀ ls : List Level, ls.length = k → (∀ l ∈ ls, Valid D l) →
      Header g (lowGlobals ν g base b) U base (b.inst ls)) :
    EnvValid ν (withFamilies D base b k) (lowGlobals ν g base b) := by
  refine (old _ _ low_old fun i ls lt (h : base ≤ i ∧ i < base + b.members.length ∨ D.usable i ls) =>
    h.resolve_left (by omega)).extend (a := familiesOnly b k)
    (fun i ls hi len valid use ρ => ?_) (fun _ _ _ _ _ _ _ _ _ t => nomatch t)
    (fun _ _ _ _ _ _ _ _ s => nomatch s)
  obtain ⟨m, hm⟩ : ∃ m, (b.inst ls).members[i]? = some m :=
    ⟨_, List.getElem?_eq_getElem (by rw [(inst_lengths b ls).2.1]; exact hi)⟩
  rw [low_fam hm]
  simp only [familiesOnly, hm]
  exact (head ls len valid).family_type hm ρ fun _ _ _ _ => low_mem (bound _ _)

section
variable (old : Extends ν D g base) {count : Nat} (chk : IndChecked ν D base k count b)
include old chk

theorem block_ok (len : ls.length = k) (valid : ∀ l ∈ ls, Valid D l) (use : Uses D base count k ls)
    (hp : Fit (sem ν g (b.inst ls).tele) baseEnv ps) : BlockOk ν g (b.inst ls) ps := by
  have t := chk ls len valid use
  have okg := old.self
  have ok := low_valid (k := k) (U := D.universes) old fun _ _ valid =>
    (positive_header t.positive low_old).at valid
  have head : Header g (lowGlobals ν g base b) D.universes base (b.inst ls) :=
    positive_header t.positive low_old
  have satg : Sat ν g (b.inst ls).tele.reverse (pushes ps baseEnv) := by
    simpa using sat_pushes (G := []) (ν := ν) (γ := g) trivial hp
  have hp' := (head.tele_same (ν := ν) baseEnv).symm.fit hp
  have sat : Sat ν (lowGlobals ν g base b) (b.inst ls).tele.reverse (pushes ps baseEnv) := by
    simpa using sat_pushes (G := []) (ν := ν) trivial hp'
  have lp := params_length hp
  refine ⟨fun hm => ?_, fun {c i d} hc => ?_⟩
  · have hm := List.mem_of_getElem? hm
    have hd := (t.positive.2 _ hm).1
    exact domains_small okg (t.indices _ hm) hd.1.1 (fun a ha => (hd.2.2.2.2 a ha).2) satg
  · obtain ⟨m, hm, hd⟩ := ctor_member hc
    have pos := t.positive.2 _ (List.mem_of_getElem? hm)
    have posd := pos.2 d hd
    refine ⟨m, hm, fields_ok ok head (fun hm => low_fam hm) hp pos.1.1.1 ?_ lp
      (List.take_of_length_le (by omega)) posd.2 (fun _ _ _ => rfl) sat (t.ctors hc)⟩
    intro G n bad as η len take le raw a sat ⟨u, ty⟩
    have := (fam_fits head hm (low_fam hm) hp len take le posd.1 (sort_value ok ty sat).2).1
    rwa [← raw_indices (ν := ν) head.old raw a] at this

end

/-! ## The constants of a block -/

def indVal (ν : Nat → Nat) (g : Globals) (b : IndBlock) (k i : Nat) (ls : List Level) : V :=
  let e := b.inst (ls.take k)
  let m := b.members.length
  let c := b.allCtors.length
  match e.members[i]?, e.allCtors[i - m]?, e.members[i - (m + c)]? with
  | some d, _, _ => famVal ν g e i d
  | none, some (_, d), _ => ctorVal ν g e (i - m) d
  | none, none, some d => recVal ν g e (rank ν (at' ls k)) (i - (m + c)) d
  | none, none, none => emptySet

def indGlobals (ν : Nat → Nat) (g : Globals) (base k : Nat) (b : IndBlock) : Globals := fun i ls =>
  if base ≤ i ∧ i < base + (b.added base k).count then indVal ν g b k (i - base) ls else g i ls

/-- When ι applies, and to what. -/
theorem iota_some {us : List Level} {args : List Expr} {x y : Expr}
    (h : b.iota base k i us args x = some y) : ∃ (c : Nat) (ls : List Level) (vals : List Expr)
      (d : CtorDecl) (minor : Expr),
      x = apps (.Const (base + b.members.length + c) ls) vals ∧ ls.length = k ∧
      (b.inst ls).allCtors[c]? = some (i, d) ∧
      args[b.params.length + b.members.length + c]? = some minor ∧
      vals.length = b.params.length + d.fields.length ∧
      y = apps minor (vals.drop b.params.length ++ (recFields 0 d.fields).map fun f =>
        recursive f.tele f.indices (vals.take (b.params.length + f.slot))
          (apps (.Const (base + b.members.length + b.allCtors.length + f.member) us)
            (args.take b.prefixLen))
          (vals.getD (b.params.length + f.slot) .Zero)) := by
  have sp := apps_spine x
  simp only [IndBlock.iota] at h
  split at h
  · next c ls vals eq =>
    rw [eq] at sp
    split at h
    · next i' d minor hc hm =>
      split at h
      · next cond =>
        obtain ⟨le, rfl, l, lv⟩ := cond
        refine ⟨c - (base + b.members.length), ls, vals, d, minor, ?_, l, hc, hm, lv,
          (Option.some.inj h).symm⟩
        rw [← sp, Nat.add_sub_cancel' le]
      · cases h
    · cases h
  · cases h

/-- Inductive blocks are admitted soundly. -/
theorem ind_valid (old : Extends ν D g base)
    (chk : IndChecked ν D base k (b.added base k).count b) :
    Extends ν (D.extend base (b.added base k)) (indGlobals ν g base k b) (base + (b.added base k).count) := by
  intro δ usable agree used
  have count : (b.added base k).count = b.members.length + b.allCtors.length + b.members.length := rfl
  have before : ∀ i, i < base → g i = δ i := fun i hi => by
    rw [← agree i (by omega)]; funext ls; rw [indGlobals, if_neg (by omega)]
  have here {i ls} (hi : i < (b.added base k).count) : δ (base + i) ls = indVal ν g b k i ls := by
    rw [← agree _ (by omega), indGlobals, if_pos (by omega), Nat.add_sub_cancel_left]
  have lens := inst_lengths b
  have checked {us : List Level} (len : us.length = k) (valid : ∀ l ∈ us, Valid D l)
      (use : Uses D base (b.added base k).count k us) :
      Checked ν g δ D.universes base us (b.inst us) := by
    have t := chk us len valid use
    have take : us.take k = us := List.take_of_length_le (by omega)
    refine { positive_header t.positive before with
      scopes := fun c i d hc => ?_, ok := fun ps hp => block_ok old chk len valid use hp,
      fam := fun {i m} hm => ?_, ctor := fun {c i d} hc => ?_ }
    · obtain ⟨m, hm, hd⟩ := ctor_member hc
      exact fields_free ((t.positive.2 _ (List.mem_of_getElem? hm)).2 d hd).2
    · have := (List.getElem?_eq_some_iff.mp hm).1
      rw [(lens us).2.1] at this
      rw [here (by omega), indVal, take]
      simp only [hm]
    · have := (List.getElem?_eq_some_iff.mp hc).1
      rw [(lens us).2.2] at this
      rw [(lens us).2.1, Nat.add_assoc, here (by omega), indVal, take, Nat.add_sub_cancel_left]
      simp only [hc, List.getElem?_eq_none (show (b.inst us).members.length ≤ _ by
        rw [(lens us).2.1]; exact Nat.le_add_right _ c)]
  have recs {ls : List Level} {j : Nat} {m : IndDecl}
      (hm : (b.inst (ls.take k)).members[j]? = some m) :
      δ (base + (b.inst (ls.take k)).members.length + (b.inst (ls.take k)).allCtors.length + j) ls =
        recVal ν g (b.inst (ls.take k)) (rank ν (at' ls k)) j m := by
    have := (List.getElem?_eq_some_iff.mp hm).1
    rw [(lens _).2.1] at this
    rw [(lens _).2.1, (lens _).2.2, Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc b.members.length,
      here (by omega), indVal]
    simp only [Nat.add_sub_cancel_left, hm,
      List.getElem?_eq_none (show (b.inst (ls.take k)).members.length ≤
        b.members.length + b.allCtors.length + j by have := (lens (ls.take k)).2.1; omega),
      List.getElem?_eq_none (show (b.inst (ls.take k)).allCtors.length ≤
        b.members.length + b.allCtors.length + j - b.members.length by
          have := (lens (ls.take k)).2.2; omega)]
  have use' {i ls} (hi : i < (b.added base k).count) (h : usable (base + i) ls) : D.usable (base + i) ls :=
    used _ _ (by omega) h
  refine (old δ usable before fun i ls lt h => used i ls (by omega) h).extend (a := b.added base k) (fun i ls hi len valid use ρ => ?_)
    (fun i ls args x y hi len valid use ht hr ρ fits => ?_) (fun _ _ _ _ _ _ _ _ s => nomatch s)
  · have lt : (ls.take k).length = k := by
      have : ls.length = if i < b.members.length + b.allCtors.length then k else k + 1 := len
      rw [List.length_take]; split at this <;> omega
    have ck := checked lt (fun l hl => valid l (List.mem_of_mem_take hl)) ⟨i, ls, hi, rfl, use' hi use⟩
    rw [here hi]
    simp only [indVal, IndBlock.added]
    split
    · next m _ _ hm =>
      rw [hm]
      exact ck.family_type hm ρ fun ps is hp _ => trees_small (ck.ok ps hp) hm
    · next j d _ hn hc => rw [hn, hc]; exact ck.ctor_type hc ρ
    · next m hn hc hm => rw [hn, hc, hm]; exact ck.rec_type hm ρ
    · next hn hc hm =>
      rw [List.getElem?_eq_none_iff, (lens _).2.1] at hn hm
      rw [count] at hi
      rw [List.getElem?_eq_none_iff, (lens _).2.2] at hc
      omega
  · have ge : b.members.length + b.allCtors.length ≤ i := by
      simp only [IndBlock.added] at ht
      split at ht
      · cases ht
      · omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ge
    have no : ¬ b.members.length + b.allCtors.length + j < b.members.length + b.allCtors.length := by
      omega
    have len : ls.length = k + 1 := by simpa only [IndBlock.added, if_neg no] using len
    have lt : (ls.take k).length = k := by rw [List.length_take]; omega
    have valid' : ∀ l ∈ ls.take k, Valid D l := fun l hl => valid l (List.mem_of_mem_take hl)
    simp only [IndBlock.added, if_neg no, Nat.add_sub_cancel_left] at ht hr
    obtain ⟨c, ls', vals, d', minor, rfl, len', hc', hminor, lv, rfl⟩ := iota_some hr
    have valid'' : ∀ l ∈ ls', Valid D l := (Fits.args fits.2.1).1.1
    have ck := checked lt valid' ⟨_, ls, hi, rfl, use' hi use⟩
    have ck' := checked len' valid'' ⟨b.members.length + c, ls', by
        have := (List.getElem?_eq_some_iff.mp hc').1
        rw [(lens ls').2.2] at this; omega,
      List.take_of_length_le (by omega), by
        have := (List.getElem?_eq_some_iff.mp hc').1
        rw [(lens ls').2.2] at this
        exact use' (by omega) (by rw [← Nat.add_assoc]; exact (Fits.args fits.2.1).1.2)⟩
    obtain ⟨d, hc, twin⟩ := inst_same (ls := ls.take k) hc'
    obtain ⟨m, hm, _⟩ := ctor_member hc
    obtain ⟨m', hm', lm⟩ := inst_member hm
    rw [hm', Option.map_some', Option.some.injEq] at ht
    have := iota_eval ck ck' (rus := ls) (v := at' ls k) (ρ := ρ) (fun hm => recs hm)
      ((inst_arities ..).trans (inst_arities ..).symm) ((lens _).2.1.trans (lens _).2.1.symm)
      hm hc hc' twin (args := args) (vals := vals) (minor := minor)
    simp only [(lens _).1, (lens _).2.1, (lens _).2.2, IndBlock.prefixLen] at this
    simp only [IndBlock.prefixLen] at ht ⊢
    have pos : base + (b.members.length + b.allCtors.length + j) =
        base + b.members.length + b.allCtors.length + j := by omega
    rw [pos] at fits ⊢
    exact this (by omega) lv hminor fits

end
end K1.Model
