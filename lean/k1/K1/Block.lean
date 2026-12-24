import K1.Family

/-! The trees of an inductive block at given parameters: constructors, sizes, the
recursor and ι. The levels are already in place in the block `e`. -/

namespace K1.Model
open ZFSet Nominal Classical
noncomputable section

variable {ν : Nat → Nat} {g γ : Globals} {ρ : Env} {p : Prefix} {ar : List Nat}
  {e e' : IndBlock} {ps ps' xs ls hs is : List V} {c i j l : Nat} {d d' : CtorDecl} {m : IndDecl}
  {x z f : V}

section
variable (ν : Nat → Nat) (g : Globals) (e : IndBlock) (ps : List V)

/-- The label of a node: the number of its constructor and what its fields leave. -/
def label (c : Nat) (ls : List V) : V := pairSet (natOfNat c) (tup ls)

def onCtor {α : Type _} (z : α) (k : Nat × CtorDecl → List V → α) (a : V) : α :=
  match e.allCtors[toNatSet (fstSet a)]? with
  | some d => k d (untup d.2.fields.length (sndSet a))
  | none => z

def labelsOf (c : Nat) : V :=
  match e.allCtors[c]? with
  | some d => tupSet (labelTel ν g d.2.fields) (pushes ps baseEnv)
  | none => emptySet

def labelSet : V := sigmaSet natSet fun c => labelsOf ν g e ps (toNatSet c)

def posAt : V → V :=
  onCtor e emptySet fun d => pos ν g d.2.fields (pushes ps baseEnv)

def nextAt : V → V → V :=
  onCtor e (fun _ => emptySet) fun d => next ν g d.2.fields (pushes ps baseEnv)

def outAt : V → V :=
  onCtor e emptySet fun d ls =>
    ix d.1 (d.2.results.map (eval ν g (pushes ls (pushes ps baseEnv))))

/-- The trees of the member and indices in `z`. -/
def trees (z : V) : V := treeSet (labelSet ν g e ps) (posAt ν g e ps) (outAt ν g e ps) (nextAt ν g e ps) z

/-- The value of constructor `c`. -/
def node (d : CtorDecl) (c : Nat) (xs : List V) : V :=
  let ls := erase ν g d.fields (pushes ps baseEnv) xs
  pairSet (label c ls) (lamSet (pos ν g d.fields (pushes ps baseEnv) ls) (kids d.fields xs))

/-- The scope checks on constructors. -/
def Scopes (p : Prefix) (ar : List Nat) : Prop := ∀ (c i : Nat) (d : CtorDecl),
  e.allCtors[c]? = some (i, d) → Free p ar e.params.length [] d.fields ∧
    ∀ t ∈ d.results, Raw p (e.params.length + d.fields.length) (used [] d.fields) t

end

theorem onCtor_eq {α : Type _} {z : α} {k : Nat × CtorDecl → List V → α}
    (h : e.allCtors[c]? = some (i, d)) (len : ls.length = d.fields.length) :
    onCtor e z k (label c ls) = k (i, d) ls := by
  simp only [onCtor, label, fstSet_pairSet, sndSet_pairSet, toNatSet_natOfNat, h, ← len, untup_tup]

theorem labelTel_length (F : List Field) : (labelTel ν g F).length = F.length := by
  induction F with
  | nil => rfl
  | cons f F ih => obtain ⟨f, u⟩ := f; cases f <;> exact congrArg Nat.succ ih

theorem fieldTel_length (G : V → V) (F : List Field) : (fieldTel ν g G F).length = F.length := by
  induction F with
  | nil => rfl
  | cons f F ih => obtain ⟨f, u⟩ := f; cases f <;> exact congrArg Nat.succ ih

theorem mem_labelSet {a : V} : a ∈' labelSet ν g e ps ↔ ∃ c i d ls, e.allCtors[c]? = some (i, d) ∧
    Fit (labelTel ν g d.fields) (pushes ps baseEnv) ls ∧ a = label c ls := by
  refine mem_sigmaSet.trans ⟨fun ⟨n, hn, y, hy, e⟩ => ?_, fun ⟨c, i, d, ls, h, fit, e⟩ => ?_⟩
  · obtain ⟨c, rfl⟩ := mem_natSet.mp hn
    rw [toNatSet_natOfNat, labelsOf] at hy
    split at hy
    · next d h =>
      obtain ⟨ls, fit, rfl⟩ := mem_tupSet.mp hy
      exact ⟨c, d.1, d.2, ls, h, fit, e⟩
    · exact (mem_emptySet hy).elim
  · refine ⟨_, mem_natSet.mpr ⟨c, rfl⟩, tup ls, ?_, e⟩
    rw [toNatSet_natOfNat, labelsOf, h]
    exact mem_tupSet.mpr ⟨ls, fit, rfl⟩

/-- Every tree is a node. -/
theorem trees_inv (h : x ∈' trees ν g e ps z) : ∃ c i d ls f, e.allCtors[c]? = some (i, d) ∧
    Fit (labelTel ν g d.fields) (pushes ps baseEnv) ls ∧ x = pairSet (label c ls) f ∧
    z = ix i (d.results.map (eval ν g (pushes ls (pushes ps baseEnv)))) ∧
    f ∈' piSet (pos ν g d.fields (pushes ps baseEnv) ls)
      (fun b => trees ν g e ps (next ν g d.fields (pushes ps baseEnv) ls b)) := by
  obtain ⟨a, f, rfl⟩ := tree_node h
  obtain ⟨ha, hz, hf⟩ := tree_inv h
  clear h
  obtain ⟨c, i, d, ls, h, fit, rfl⟩ := mem_labelSet.mp ha
  have len := fit.length.trans (labelTel_length _)
  rw [outAt, onCtor_eq h len] at hz
  rw [posAt, onCtor_eq h len, nextAt, onCtor_eq h len] at hf
  exact ⟨c, i, d, ls, f, h, fit, rfl, hz, hf⟩

theorem trees_sup (h : e.allCtors[c]? = some (i, d))
    (fit : Fit (labelTel ν g d.fields) (pushes ps baseEnv) ls)
    (hf : f ∈' piSet (pos ν g d.fields (pushes ps baseEnv) ls)
      (fun b => trees ν g e ps (next ν g d.fields (pushes ps baseEnv) ls b))) :
    pairSet (label c ls) f ∈'
      trees ν g e ps (ix i (d.results.map (eval ν g (pushes ls (pushes ps baseEnv))))) := by
  have len := fit.length.trans (labelTel_length _)
  have := tree_sup (o := outAt ν g e ps) (B := posAt ν g e ps) (t := nextAt ν g e ps) (f := f)
    (mem_labelSet.mpr ⟨c, i, d, ls, h, fit, rfl⟩)
  rw [outAt, onCtor_eq h len, posAt, onCtor_eq h len, nextAt, onCtor_eq h len] at this
  exact this (by simpa only [trees, outAt, posAt, nextAt] using hf)

theorem label_inj {c c' : Nat} {ls ls' : List V} (len : ls.length = ls'.length)
    (h : label c ls = label c' ls') : ls = ls' :=
  tup_inj len (pairSet_inj h).2

theorem label_ctor {c c' : Nat} {ls ls' : List V} (h : label c ls = label c' ls') : c = c' :=
  nat_inj (pairSet_inj h).1

section
variable (hg : ∀ i, i < p.base → g i = γ i) (ok : Scopes e p ar)
include hg ok

theorem results_eq (h : e.allCtors[c]? = some (i, d)) (len : xs.length = d.fields.length) :
    d.results.map (eval ν g (pushes (erase ν g d.fields (pushes ps baseEnv) xs) (pushes ps baseEnv))) =
      d.results.map (eval ν γ (pushes xs (pushes ps baseEnv))) :=
  raw_indices hg (ok c i d h).2 (erase_agree _ (fun _ _ _ => rfl) len)

/-- The constructor's type. -/
theorem node_mem (h : e.allCtors[c]? = some (i, d))
    (fit : Fit (fieldTel ν γ (trees ν g e ps) d.fields) (pushes ps baseEnv) xs) :
    node ν g ps d c xs ∈'
      trees ν g e ps (ix i (d.results.map (eval ν γ (pushes xs (pushes ps baseEnv))))) := by
  obtain ⟨l, k⟩ := fields_label hg (ok c i d h).1 (fun _ _ _ => rfl) fit
  rw [← results_eq hg ok h (fit.length.trans (fieldTel_length ..))]
  exact trees_sup h l (lamSet_mem_piSet k)

/-- The recursor for a step `σ`, and its type for a motive `C`. -/
theorem trees_rec (σ : Nat → List V → List V → V) : ∃ go : V → V,
    (∀ c i d ls f, e.allCtors[c]? = some (i, d) →
      Fit (labelTel ν g d.fields) (pushes ps baseEnv) ls →
      f ∈' piSet (pos ν g d.fields (pushes ps baseEnv) ls)
        (fun b => trees ν g e ps (next ν g d.fields (pushes ps baseEnv) ls b)) →
      go (pairSet (label c ls) f) =
        σ c (values ν g d.fields (pushes ps baseEnv) ls (appSet f))
          (hyps ν g d.fields (pushes ps baseEnv) ls fun b => go (appSet f b))) ∧
    ∀ C : V → V → V,
      (∀ c i d xs hs, e.allCtors[c]? = some (i, d) →
        Fit (fieldTel ν γ (trees ν g e ps) d.fields) (pushes ps baseEnv) xs →
        Fit (constTel (hypSets ν γ C d.fields (pushes ps baseEnv) xs)) baseEnv hs →
        σ c xs hs ∈' C (ix i (d.results.map (eval ν γ (pushes xs (pushes ps baseEnv)))))
          (node ν g ps d c xs)) →
      ∀ z x, x ∈' trees ν g e ps z → go x ∈' C z x := by
  obtain ⟨go, eq, typed⟩ := tree_rec (A := labelSet ν g e ps) (B := posAt ν g e ps)
    (o := outAt ν g e ps) (t := nextAt ν g e ps) fun a f r =>
      onCtor e emptySet (fun d ls => σ (toNatSet (fstSet a))
        (values ν g d.2.fields (pushes ps baseEnv) ls (appSet f))
        (hyps ν g d.2.fields (pushes ps baseEnv) ls (appSet r))) a
  have num c ls : toNatSet (fstSet (label c ls)) = c := by
    rw [label, fstSet_pairSet, toNatSet_natOfNat]
  refine ⟨go, fun c i d ls f h fit hf => ?_, fun C hσ => ?_⟩
  · have len := fit.length.trans (labelTel_length _)
    rw [eq _ f (mem_labelSet.mpr ⟨c, i, d, ls, h, fit, rfl⟩)
      (by rwa [posAt, onCtor_eq h len, nextAt, onCtor_eq h len]), onCtor_eq h len, num,
      posAt, onCtor_eq h len]
    refine congrArg (σ c _) ((twin_label (.refl _) fit fit).2.2 _ _ fun b hb => ?_).2
    exact appSet_lamSet hb
  · refine typed C fun a f r ha hf hr => ?_
    obtain ⟨c, i, d, ls, h, fit, rfl⟩ := mem_labelSet.mp ha
    have len := fit.length.trans (labelTel_length _)
    rw [posAt, onCtor_eq h len, nextAt, onCtor_eq h len] at hf hr
    rw [onCtor_eq h len, num, outAt, onCtor_eq h len]
    have hf : f ∈' piSet (pos ν g d.fields (pushes ps baseEnv) ls)
      fun b => trees ν g e ps (next ν g d.fields (pushes ps baseEnv) ls b) := hf
    obtain ⟨v, e₁, k⟩ := label_fields (G := trees ν g e ps) (f := appSet f) hg (ok c i d h).1
      (fun _ _ _ => rfl) fit
      fun b hb => appSet_mem (B := fun b => trees ν g e ps (next ν g d.fields _ ls b)) hf hb
    have := hσ c i d _ _ h v (hyps_fit (r := appSet r) hg (ok c i d h).1 (fun _ _ _ => rfl) fit
      (fun b hb => appSet_mem (B := fun b => C (next ν g d.fields (pushes ps baseEnv) ls b)
        (appSet f b)) hr hb) baseEnv)
    rw [← results_eq hg ok h (v.length.trans (fieldTel_length ..)), e₁] at this
    suffices e₂ : node ν g ps d c (values ν g d.fields (pushes ps baseEnv) ls (appSet f)) =
        pairSet (label c ls) f by rwa [e₂] at this
    simp only [node, e₁]
    refine congrArg (pairSet _) (piSet_eta (lamSet_mem_piSet fun b hb => ?_) hf fun b hb => ?_)
    · rw [k b hb]; exact appSet_mem hf hb
    · rw [appSet_lamSet hb, k b hb]

end

/-- ι. Nothing here compares the recursor's levels and parameters (`e`, `ps`) with the
constructor's (`e'`, `ps'`). It's enough that the node belongs to the recursor's type. -/
theorem trees_iota (hg : ∀ i, i < p.base → g i = γ i) (ok' : Scopes e' p ar)
    (h : e.allCtors[c]? = some (i, d)) (h' : e'.allCtors[c]? = some (j, d'))
    (t : Twin d.fields d'.fields)
    (fit : Fit (fieldTel ν γ (trees ν g e' ps') d'.fields) (pushes ps' baseEnv) xs)
    (mem : node ν g ps' d' c xs ∈' trees ν g e ps z)
    {go : V → V} {σ : Nat → List V → List V → V}
    (eq : ∀ c i d ls f, e.allCtors[c]? = some (i, d) →
      Fit (labelTel ν g d.fields) (pushes ps baseEnv) ls →
      f ∈' piSet (pos ν g d.fields (pushes ps baseEnv) ls)
        (fun b => trees ν g e ps (next ν g d.fields (pushes ps baseEnv) ls b)) →
      go (pairSet (label c ls) f) =
        σ c (values ν g d.fields (pushes ps baseEnv) ls (appSet f))
          (hyps ν g d.fields (pushes ps baseEnv) ls fun b => go (appSet f b))) :
    Fit (fieldTel ν γ (trees ν g e ps) d'.fields) (pushes ps' baseEnv) xs ∧
    go (node ν g ps' d' c xs) = σ c xs (hypsOf ν γ go d'.fields (pushes ps' baseEnv) xs) := by
  have free := (ok' c j d' h').1
  obtain ⟨l', k'⟩ := fields_label hg free (fun _ _ _ => rfl) fit
  obtain ⟨c₁, i₁, d₁, ls, f, h₁, l, eq₁, -, hf⟩ := trees_inv mem
  obtain ⟨eq₂, eq₃⟩ := pairSet_inj eq₁
  cases label_ctor eq₂
  cases h.symm.trans h₁
  have len := (l'.length.trans (labelTel_length _)).trans
    (t.length.symm.trans (l.length.trans (labelTel_length _)).symm)
  cases label_inj len eq₂
  subst eq₃
  obtain ⟨sameP, sameN, sameV⟩ := twin_label t l l'
  have beta b (hb : b ∈' pos ν g d.fields (pushes ps baseEnv)
      (erase ν g d'.fields (pushes ps' baseEnv) xs)) : appSet (lamSet (pos ν g d'.fields
        (pushes ps' baseEnv) (erase ν g d'.fields (pushes ps' baseEnv) xs)) (kids d'.fields xs)) b =
      kids d'.fields xs b := appSet_lamSet (sameP ▸ hb)
  constructor
  · have := (label_fields (f := kids d'.fields xs) (G := trees ν g e ps) hg free
      (fun _ _ _ => rfl) l' fun b hb => ?_).1
    · rwa [values_label hg free (fun _ _ _ => rfl) fit] at this
    · rw [← sameP] at hb
      rw [← sameN b hb, ← beta b hb]
      exact appSet_mem hf hb
  · rw [node, eq c i d _ _ h l hf, (sameV _ (kids d'.fields xs) beta).1,
      values_label hg free (fun _ _ _ => rfl) fit,
      (sameV _ (fun b => go (kids d'.fields xs b)) fun b hb => congrArg go (beta b hb)).2,
      hyps_label hg free (fun _ _ _ => rfl) go fit]

/-! ## Sizes -/

theorem piT_small {l : Nat} (hl : l ≤ 3) {T : Tel} {k : List V → V} (s : Small l T ρ)
    (hk : ∀ as, Fit T ρ as → k as ∈' ULevel l) : piT T ρ k ∈' ULevel l := by
  induction T generalizing ρ k with
  | nil => exact hk [] .nil
  | cons t T ih =>
    exact piSet_mem_ULevel hl s.1 fun x hx => ih (s.2 x hx) fun as fit => hk (x :: as) (.cons hx fit)

theorem Small.mono {l l' : Nat} (h : l ≤ l') (hl : l' ≤ 3) {T : Tel} (s : Small l T ρ) :
    Small l' T ρ := by
  induction T generalizing ρ with
  | nil => trivial
  | cons t T ih => exact ⟨ULevel_sub h hl s.1, fun x hx => ih (s.2 x hx)⟩

/-- What checking the fields gives: they are small, and the indices of recursive fields
fit. `R` is the same for the results. -/
def FieldsOk (ν : Nat → Nat) (g : Globals) (ms : List IndDecl) (P : Env) (l : Nat) (R : Env → Prop) :
    List Field → Env → Prop
  | [], ρ => R ρ
  | (.Plain t, _) :: F, ρ => eval ν g ρ t ∈' ULevel l ∧
      ∀ x, x ∈' eval ν g ρ t → FieldsOk ν g ms P l R F (push x ρ)
  | (.Rec j ts is, _) :: F, ρ => (∃ m : IndDecl, ms[j]? = some m ∧
      Small l (sem ν g ts) ρ ∧ ∀ ds, Fit (sem ν g ts) ρ ds → rank ν m.sort ≤ l ∧
        Fit (sem ν g (m.indices.map Prod.fst)) P (is.map (eval ν g (pushes ds ρ)))) ∧
      FieldsOk ν g ms P l R F (push (shape ν g ts is ρ) ρ)

/-- The same for the block, at given parameters. -/
structure BlockOk (ν : Nat → Nat) (g : Globals) (e : IndBlock) (ps : List V) : Prop where
  indices : ∀ {i : Nat} {m : IndDecl}, e.members[i]? = some m →
    Small (rank ν m.sort) (sem ν g (m.indices.map Prod.fst)) (pushes ps baseEnv)
  ctors : ∀ {c i : Nat} {d : CtorDecl}, e.allCtors[c]? = some (i, d) → ∃ m, e.members[i]? = some m ∧
    FieldsOk ν g e.members (pushes ps baseEnv) (rank ν m.sort)
      (fun η => Fit (sem ν g (m.indices.map Prod.fst)) (pushes ps baseEnv)
        (d.results.map (eval ν g η))) d.fields (pushes ps baseEnv)

theorem fields_result {ms : List IndDecl} {P : Env} {R : Env → Prop} {F : List Field}
    (ok : FieldsOk ν g ms P l R F ρ) (fit : Fit (labelTel ν g F) ρ ls) : R (pushes ls ρ) := by
  induction F generalizing ρ ls with
  | nil => cases fit; exact ok
  | cons f F ih =>
    obtain ⟨f, u⟩ := f
    cases f with
    | Plain t => cases fit with | cons hx fit => exact ih (ρ := push _ ρ) (ok.2 _ hx) fit
    | Rec j ts is => cases fit with
      | cons hx fit => cases mem_singleton.mp hx; exact ih (ρ := push _ ρ) ok.2 fit

/-- A tree's indices fit. -/
theorem trees_index (ok : BlockOk ν g e ps) (h : x ∈' trees ν g e ps (ix i is))
    (hm : e.members[i]? = some m) (len : is.length = m.indices.length) :
    Fit (sem ν g (m.indices.map Prod.fst)) (pushes ps baseEnv) is := by
  obtain ⟨c, j, d, ls, f, hc, fit, -, hz, -⟩ := trees_inv h
  obtain ⟨m', hm', fok⟩ := ok.ctors hc
  obtain ⟨hj, hi⟩ := pairSet_inj hz
  cases nat_inj hj
  cases hm.symm.trans hm'
  have fit' := fields_result fok fit
  rwa [← tup_inj (len.trans ?_) hi] at fit'
  simpa [sem] using fit'.length.symm

/-- The labels are small. This needs that the domains of the indices are small. -/
theorem labels_small {ms : List IndDecl} {P : Env} {R : Env → Prop} {F : List Field} (hl : l ≤ 3)
    (hi : ∀ {i : Nat} {m : IndDecl}, ms[i]? = some m → Small (rank ν m.sort) (sem ν g (m.indices.map Prod.fst)) P)
    (ok : FieldsOk ν g ms P l R F ρ) : Small l (labelTel ν g F) ρ := by
  induction F generalizing ρ with
  | nil => trivial
  | cons f F ih =>
    obtain ⟨f, u⟩ := f
    cases f with
    | Plain t => exact ⟨ok.1, fun x hx => ih (ok.2 x hx)⟩
    | Rec j ts is =>
      obtain ⟨⟨m, hm, small, fits⟩, ok⟩ := ok
      refine ⟨?_, fun x hx => by cases mem_singleton.mp hx; exact ih ok⟩
      refine sub_mem_ULevel hl (piT_small (k := fun _ => tupSet _ P) hl small fun ds fit =>
        tupSet_small hl ((hi hm).mono (fits ds fit).1 hl)) fun x hx => ?_
      cases mem_singleton.mp hx
      exact lamT_mem fun ds fit => mem_tupSet.mpr ⟨_, (fits ds fit).2, rfl⟩

theorem pos_small {ms : List IndDecl} {P : Env} {R : Env → Prop} {F : List Field} (hl : l ≤ 3)
    (ok : FieldsOk ν g ms P l R F ρ) (fit : Fit (labelTel ν g F) ρ ls) :
    pos ν g F ρ ls ∈' ULevel l ∧ ∀ b, b ∈' pos ν g F ρ ls → ∃ j m is, ms[j]? = some m ∧
      rank ν m.sort ≤ l ∧ next ν g F ρ ls b = ix j is := by
  induction F generalizing ρ ls with
  | nil => cases fit; exact ⟨emptySet_mem_ULevel hl, fun _ hb => (mem_emptySet hb).elim⟩
  | cons f F ih =>
    obtain ⟨f, u⟩ := f
    cases f with
    | Plain t => cases fit with | cons hx fit => exact ih (ok.2 _ hx) fit
    | Rec j ts is => cases fit with
      | cons hx fit =>
        cases mem_singleton.mp hx
        obtain ⟨⟨m, hm, small, fits⟩, ok⟩ := ok
        obtain ⟨s, n⟩ := ih ok fit
        refine ⟨sumSet_small hl (tupSet_small hl small) s, fun b hb => ?_⟩
        obtain ⟨b, hb', rfl⟩ | ⟨b, hb', rfl⟩ := mem_sumSet hb
        · obtain ⟨ds, fit, -⟩ := mem_tupSet.mp hb'
          exact ⟨j, m, _, hm, (fits ds fit).1, caseSum_inl ..⟩
        · obtain ⟨j', m', is', hm', le', eq⟩ := n b hb'
          exact ⟨j', m', is', hm', le', (caseSum_inr ..).trans eq⟩

/-- A member's trees are in the universe of its sort. -/
theorem trees_small (ok : BlockOk ν g e ps) (hm : e.members[i]? = some m) :
    trees ν g e ps (ix i is) ∈' ULevel (rank ν m.sort) := by
  have hl := bound ν m.sort
  let P := fun z => ∃ j m' is, e.members[j]? = some m' ∧ rank ν m'.sort ≤ rank ν m.sort ∧ z = ix j is
  let labels := sigmaSet natSet fun c =>
    if ∃ i d m', e.allCtors[toNatSet c]? = some (i, d) ∧ e.members[i]? = some m' ∧
      rank ν m'.sort ≤ rank ν m.sort then labelsOf ν g e ps (toNatSet c) else emptySet
  have down {a} (h : a ∈' labels) : ∃ c i d m' ls, e.allCtors[c]? = some (i, d) ∧
      e.members[i]? = some m' ∧ rank ν m'.sort ≤ rank ν m.sort ∧
      Fit (labelTel ν g d.fields) (pushes ps baseEnv) ls ∧ a = label c ls := by
    obtain ⟨n, hn, y, hy, e⟩ := mem_sigmaSet.mp h
    obtain ⟨c, rfl⟩ := mem_natSet.mp hn
    rw [toNatSet_natOfNat] at hy
    split at hy
    · next cond =>
      obtain ⟨i, d, m', hc, hm', le⟩ := cond
      rw [labelsOf, hc] at hy
      obtain ⟨ls, fit, rfl⟩ := mem_tupSet.mp hy
      exact ⟨c, i, d, m', ls, hc, hm', le, fit, e⟩
    · exact (mem_emptySet hy).elim
  have up {c i d m' ls} (hc : e.allCtors[c]? = some (i, d)) (hm' : e.members[i]? = some m')
      (le : rank ν m'.sort ≤ rank ν m.sort)
      (fit : Fit (labelTel ν g d.fields) (pushes ps baseEnv) ls) : label c ls ∈' labels := by
    refine mem_sigmaSet.mpr ⟨_, mem_natSet.mpr ⟨c, rfl⟩, tup ls, ?_, rfl⟩
    rw [toNatSet_natOfNat, if_pos ⟨i, d, m', hc, hm', le⟩, labelsOf, hc]
    exact mem_tupSet.mpr ⟨ls, fit, rfl⟩
  refine treeSet_mem_ULevel (P := P) (A' := labels) hl (fun a ha => ?_) (fun a ha hP => ?_)
    ⟨i, m, is, hm, Nat.le_refl _, rfl⟩ ?_ fun a ha => ?_
  · obtain ⟨c, i, d, m', ls, hc, -, -, fit, rfl⟩ := down ha
    exact mem_labelSet.mpr ⟨c, i, d, ls, hc, fit, rfl⟩
  · obtain ⟨c, i, d, ls, hc, fit, rfl⟩ := mem_labelSet.mp ha
    have len := fit.length.trans (labelTel_length _)
    obtain ⟨j, m', is, hj, le, eq⟩ := hP
    rw [outAt, onCtor_eq hc len] at eq
    cases nat_inj (pairSet_inj eq).1
    obtain ⟨m₁, hm₁, fok⟩ := ok.ctors hc
    cases hj.symm.trans hm₁
    refine ⟨up hc hj le fit, fun b hb => ?_⟩
    rw [posAt, onCtor_eq hc len] at hb
    rw [nextAt, onCtor_eq hc len]
    obtain ⟨j, m₂, is, h₂, le₂, eq⟩ := (pos_small (bound ν _) fok fit).2 b hb
    exact ⟨j, m₂, is, h₂, Nat.le_trans le₂ le, eq⟩
  · refine sigmaSet_mem_ULevel hl (ULevel_sub (Nat.zero_le _) hl natSet_mem_U0) fun c _ => ?_
    split
    · next cond =>
      obtain ⟨i, d, m', hc, hm', le⟩ := cond
      obtain ⟨m₁, hm₁, fok⟩ := ok.ctors hc
      cases hm'.symm.trans hm₁
      rw [labelsOf, hc]
      exact ULevel_sub le hl (tupSet_small (bound ν _) (labels_small (bound ν _) ok.indices fok))
    · exact emptySet_mem_ULevel hl
  · obtain ⟨c, i, d, m', ls, hc, hm', le, fit, rfl⟩ := down ha
    obtain ⟨m₁, hm₁, fok⟩ := ok.ctors hc
    cases hm'.symm.trans hm₁
    rw [posAt, onCtor_eq hc (fit.length.trans (labelTel_length _))]
    exact ULevel_sub le hl (pos_small (bound ν _) fok fit).1

end
end K1.Model
