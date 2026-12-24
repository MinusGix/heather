import K1.Telescope

/-! What a constructor's fields contribute to the set of trees. The label of a node has
its plain fields, and for a recursive field a record of the field's domains and indices.
Every definition here goes through the fields one by one. -/

namespace K1.Model
open ZFSet Nominal Classical
noncomputable section

variable {ν : Nat → Nat} {g γ : Globals} {ρ ρ' : Env} {p : Prefix} {n : Nat} {bad ar : List Nat}

/-! ## Disjoint sums -/

def inl (x : V) : V := pairSet (natOfNat 0) x
def inr (x : V) : V := pairSet (natOfNat 1) x

def caseSum (f h : V → V) (z : V) : V :=
  if fstSet z = natOfNat 0 then f (sndSet z) else h (sndSet z)

def sumSet (A B : V) : V :=
  sigmaSet natSet fun z => if z = natOfNat 0 then A else if z = natOfNat 1 then B else emptySet

theorem nat_inj {m n : Nat} (h : natOfNat.{4} m = natOfNat n) : m = n := by
  rw [← toNatSet_natOfNat.{4} m, h, toNatSet_natOfNat]

theorem one_ne : natOfNat.{4} 1 ≠ natOfNat 0 := fun h => nomatch nat_inj h

@[simp] theorem caseSum_inl (f h : V → V) (x : V) : caseSum f h (inl x) = f x := by
  rw [caseSum, inl, fstSet_pairSet, sndSet_pairSet, if_pos rfl]

@[simp] theorem caseSum_inr (f h : V → V) (x : V) : caseSum f h (inr x) = h x := by
  rw [caseSum, inr, fstSet_pairSet, sndSet_pairSet, if_neg one_ne]

theorem inl_mem {A B a : V} (h : a ∈' A) : inl a ∈' sumSet A B :=
  mem_sigmaSet.mpr ⟨_, mem_natSet.mpr ⟨0, rfl⟩, a, by rwa [if_pos rfl], rfl⟩

theorem inr_mem {A B b : V} (h : b ∈' B) : inr b ∈' sumSet A B :=
  mem_sigmaSet.mpr ⟨_, mem_natSet.mpr ⟨1, rfl⟩, b, by rwa [if_neg one_ne, if_pos rfl], rfl⟩

theorem mem_sumSet {A B z : V} (h : z ∈' sumSet A B) :
    (∃ a, a ∈' A ∧ z = inl a) ∨ ∃ b, b ∈' B ∧ z = inr b := by
  obtain ⟨i, _, x, hx, rfl⟩ := mem_sigmaSet.mp h
  split at hx
  · next e => exact .inl ⟨x, hx, e ▸ rfl⟩
  split at hx
  · next e => exact .inr ⟨x, hx, e ▸ rfl⟩
  · exact (mem_emptySet hx).elim

theorem sumSet_small {l : Nat} (hl : l ≤ 3) {A B : V} (hA : A ∈' ULevel l) (hB : B ∈' ULevel l) :
    sumSet A B ∈' ULevel l := by
  refine sigmaSet_mem_ULevel hl (ULevel_sub (Nat.zero_le l) hl natSet_mem_U0) fun z _ => ?_
  split
  · exact hA
  split
  · exact hB
  · exact emptySet_mem_ULevel hl

/-! ## Terms that don't mention some slots -/

def Agree (n : Nat) (bad : List Nat) (ρ ρ' : Env) := ∀ i, i < n → i ∉ bad → ρ i = ρ' i

theorem Agree.push (h : Agree n bad ρ ρ') (x : V) :
    Agree (n+1) (bad.map Nat.succ) (push x ρ) (push x ρ')
  | 0, _, _ => rfl
  | i+1, hi, free => h i (Nat.lt_of_succ_lt_succ hi) fun m => free (List.mem_map_of_mem m)

theorem Agree.bind (h : Agree n bad ρ ρ') (x y : V) :
    Agree (n+1) (0 :: bad.map Nat.succ) (Model.push x ρ) (Model.push y ρ')
  | 0, _, free => (free List.mem_cons_self).elim
  | i+1, hi, free => h i (Nat.lt_of_succ_lt_succ hi) fun m =>
      free (List.mem_cons_of_mem _ (List.mem_map_of_mem m))

theorem Agree.pushes (h : Agree n bad ρ ρ') (as : List V) :
    Agree (n + as.length) (bad.map (· + as.length)) (pushes as ρ) (pushes as ρ') := by
  induction as generalizing n bad ρ ρ' with
  | nil => simpa using h
  | cons a as ih =>
    have := ih (h.push a)
    rw [List.map_map, Nat.add_right_comm] at this
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1, Function.comp_def, Nat.succ_eq_add_one]
      using this

theorem raw_tele (hg : ∀ i, i < p.base → g i = γ i) {ts : List Expr} (h : Nominal.Tele p n bad ts)
    (a : Agree n bad ρ ρ') : Same (sem ν g ts) ρ (sem ν γ ts) ρ' := by
  induction ts generalizing n bad ρ ρ' with
  | nil => exact .nil
  | cons t ts ih => exact .cons (eval_raw h.1 hg a) fun x _ => ih h.2 (a.push x)

/-! ## Fields -/

/-- The index of a tree: its member and its index arguments. -/
def ix (j : Nat) (is : List V) : V := pairSet (natOfNat j) (tup is)

/-- What a node remembers of a recursive field. -/
def shape (ν : Nat → Nat) (g : Globals) (ts is : List Expr) (ρ : Env) : V :=
  lamT (sem ν g ts) ρ fun ds => tup (is.map (eval ν g (pushes ds ρ)))

section
variable (ν : Nat → Nat) (g : Globals)

/-- The labels of a constructor. -/
def labelTel : List Field → Tel
  | [] => []
  | (.Plain t, _) :: F => (fun ρ => eval ν g ρ t) :: labelTel F
  | (.Rec _ ts is, _) :: F => (fun ρ => ZFSet.singleton (shape ν g ts is ρ)) :: labelTel F

/-- The label of a list of field values. -/
def erase : List Field → Env → List V → List V
  | (.Plain _, _) :: F, ρ, x :: xs => x :: erase F (push x ρ) xs
  | (.Rec _ ts is, _) :: F, ρ, _ :: xs =>
    shape ν g ts is ρ :: erase F (push (shape ν g ts is ρ) ρ) xs
  | _, _, _ => []

/-- The recursive positions: a recursive field with arguments for it. -/
def pos : List Field → Env → List V → V
  | (.Plain _, _) :: F, ρ, l :: ls => pos F (push l ρ) ls
  | (.Rec _ ts _, _) :: F, ρ, l :: ls => sumSet (tupSet (sem ν g ts) ρ) (pos F (push l ρ) ls)
  | _, _, _ => emptySet

/-- The index of the child at a position. -/
def next : List Field → Env → List V → V → V
  | (.Plain _, _) :: F, ρ, l :: ls => next F (push l ρ) ls
  | (.Rec j ts is, _) :: F, ρ, l :: ls => caseSum
      (fun b => ix j (is.map (eval ν g (pushes (untup ts.length b) ρ)))) (next F (push l ρ) ls)
  | _, _, _ => fun _ => emptySet

/-- The child at a position. -/
def kids : List Field → List V → V → V
  | (.Plain _, _) :: F, _ :: xs => kids F xs
  | (.Rec _ ts _, _) :: F, x :: xs => caseSum (fun b => appSets x (untup ts.length b)) (kids F xs)
  | _, _ => fun _ => emptySet

/-- The field values of a node. -/
def values : List Field → Env → List V → (V → V) → List V
  | (.Plain _, _) :: F, ρ, l :: ls, f => l :: values F (push l ρ) ls f
  | (.Rec _ ts _, _) :: F, ρ, l :: ls, f =>
    lamT (sem ν g ts) ρ (fun ds => f (inl (tup ds))) :: values F (push l ρ) ls fun b => f (inr b)
  | _, _, _, _ => []

/-- The recursive ones among them. With a recursor in `f` they are the hypotheses. -/
def hyps : List Field → Env → List V → (V → V) → List V
  | (.Plain _, _) :: F, ρ, l :: ls, f => hyps F (push l ρ) ls f
  | (.Rec _ ts _, _) :: F, ρ, l :: ls, f =>
    lamT (sem ν g ts) ρ (fun ds => f (inl (tup ds))) :: hyps F (push l ρ) ls fun b => f (inr b)
  | _, _, _, _ => []

/-- The types of the fields, when `G` has the trees of every index. -/
def fieldTel (G : V → V) : List Field → Tel
  | [] => []
  | (.Plain t, _) :: F => (fun ρ => eval ν g ρ t) :: fieldTel G F
  | (.Rec j ts is, _) :: F => (fun ρ => piT (sem ν g ts) ρ fun ds =>
      G (ix j (is.map (eval ν g (pushes ds ρ))))) :: fieldTel G F

/-- The hypotheses for given field values. -/
def hypsOf (go : V → V) : List Field → Env → List V → List V
  | (.Plain _, _) :: F, ρ, x :: xs => hypsOf go F (push x ρ) xs
  | (.Rec _ ts _, _) :: F, ρ, x :: xs =>
    lamT (sem ν g ts) ρ (fun ds => go (appSets x ds)) :: hypsOf go F (push x ρ) xs
  | _, _, _ => []

end

/-- The scope check on fields, without the results. -/
def Free (p : Prefix) (ar : List Nat) (n : Nat) (bad : List Nat) : List Field → Prop
  | [] => True
  | (f, _) :: F => CheckField p ar n bad f ∧ Free p ar (n+1) (advance bad f) F

variable {G : V → V} {F : List Field} {xs ls : List V}

section
variable (hg : ∀ i, i < p.base → g i = γ i)
include hg

theorem raw_indices {is : List Expr} (h : ∀ i ∈ is, Raw p n bad i) (a : Agree n bad ρ ρ') :
    is.map (eval ν g ρ) = is.map (eval ν γ ρ') :=
  List.map_congr_left fun i hi => eval_raw (h i hi) hg a

/-- Field values give a label and children. -/
theorem fields_label (free : Free p ar n bad F) (a : Agree n bad ρ ρ')
    (fit : Fit (fieldTel ν γ G F) ρ' xs) :
    Fit (labelTel ν g F) ρ (erase ν g F ρ xs) ∧
    ∀ b, b ∈' pos ν g F ρ (erase ν g F ρ xs) →
      kids F xs b ∈' G (next ν g F ρ (erase ν g F ρ xs) b) := by
  induction F generalizing n bad ρ ρ' xs with
  | nil => cases fit; exact ⟨.nil, fun _ hb => (mem_emptySet hb).elim⟩
  | cons f F ih =>
    obtain ⟨f, u⟩ := f
    cases f with
    | Plain t => cases fit with
      | cons hx fit =>
        obtain ⟨l, k⟩ := ih free.2 (a.push _) fit
        exact ⟨.cons ((congrArg (_ ∈' ·) (eval_raw free.1 hg a)).mpr hx) l, k⟩
    | Rec j ts is => cases fit with
      | @cons _ _ _ x xs hx fit =>
        obtain ⟨l, k⟩ := ih free.2 (a.bind (shape ν g ts is ρ) x) fit
        refine ⟨.cons (mem_singleton.mpr rfl) l, fun b hb => ?_⟩
        obtain ⟨b, hb', rfl⟩ | ⟨b, hb', rfl⟩ := mem_sumSet hb
        · obtain ⟨ds, fit, rfl⟩ := mem_tupSet.mp hb'
          have len := fit.length
          simp only [sem, List.length_map] at len
          simp only [kids, erase, next, caseSum_inl, ← len, untup_tup]
          have := piT_app hx ((raw_tele hg free.1.2.1 a).fit fit)
          rwa [← raw_indices hg (len ▸ free.1.2.2) (a.pushes ds)] at this
        · simpa only [kids, erase, next, caseSum_inr] using k b hb'

/-- A label and children give field values. -/
theorem label_fields (free : Free p ar n bad F) (a : Agree n bad ρ ρ') {f : V → V}
    (fit : Fit (labelTel ν g F) ρ ls)
    (hf : ∀ b, b ∈' pos ν g F ρ ls → f b ∈' G (next ν g F ρ ls b)) :
    Fit (fieldTel ν γ G F) ρ' (values ν g F ρ ls f) ∧
    erase ν g F ρ (values ν g F ρ ls f) = ls ∧
    ∀ b, b ∈' pos ν g F ρ ls → kids F (values ν g F ρ ls f) b = f b := by
  induction F generalizing n bad ρ ρ' ls f with
  | nil => cases fit; exact ⟨.nil, rfl, fun _ hb => (mem_emptySet hb).elim⟩
  | cons fd F ih =>
    obtain ⟨fd, u⟩ := fd
    cases fd with
    | Plain t => cases fit with
      | cons hx fit =>
        obtain ⟨v, e, k⟩ := ih free.2 (a.push _) fit hf
        exact ⟨.cons ((congrArg (_ ∈' ·) (eval_raw free.1 hg a)).mp hx) v,
          congrArg (_ :: ·) e, k⟩
    | Rec j ts is => cases fit with
      | @cons _ _ _ l ls hl fit =>
        cases mem_singleton.mp hl
        obtain ⟨v, e, k⟩ := ih (f := fun b => f (inr b)) free.2
          (a.bind _ (lamT (sem ν g ts) ρ fun ds => f (inl (tup ds)))) fit
          fun b hb => by simpa only [next, caseSum_inr] using hf _ (inr_mem hb)
        refine ⟨.cons ?_ v, congrArg (_ :: ·) e, fun b hb => ?_⟩
        · rw [(raw_tele (ν := ν) hg free.1.2.1 a).lamT fun _ _ => rfl]
          refine lamT_mem fun ds fit => ?_
          have fit := (raw_tele hg free.1.2.1 a).symm.fit fit
          have len := fit.length
          simp only [sem, List.length_map] at len
          have := hf _ (inl_mem (mem_tupSet.mpr ⟨ds, fit, rfl⟩))
          simp only [next, caseSum_inl, ← len, untup_tup] at this
          rwa [raw_indices hg (len ▸ free.1.2.2) (a.pushes ds)] at this
        · obtain ⟨b, hb', rfl⟩ | ⟨b, hb', rfl⟩ := mem_sumSet hb
          · obtain ⟨ds, fit, rfl⟩ := mem_tupSet.mp hb'
            have len := fit.length
            simp only [sem, List.length_map] at len
            simp only [kids, values, caseSum_inl, ← len, untup_tup, lamT_beta fit]
          · simpa only [kids, values, caseSum_inr] using k b hb'

/-- Nothing is lost on the way. -/
theorem values_label (free : Free p ar n bad F) (a : Agree n bad ρ ρ')
    (fit : Fit (fieldTel ν γ G F) ρ' xs) :
    values ν g F ρ (erase ν g F ρ xs) (kids F xs) = xs := by
  induction F generalizing n bad ρ ρ' xs with
  | nil => cases fit; rfl
  | cons f F ih =>
    obtain ⟨f, u⟩ := f
    cases f with
    | Plain t => cases fit with
      | cons hx fit => exact congrArg (_ :: ·) (ih free.2 (a.push _) fit)
    | Rec j ts is => cases fit with
      | @cons _ _ _ x xs hx fit =>
        simp only [erase, values, kids, caseSum_inr]
        refine congr (congrArg List.cons ?_) (ih free.2 (a.bind _ x) fit)
        refine Eq.trans ?_ (piT_eta hx)
        refine (raw_tele hg free.1.2.1 a).lamT fun ds fit => ?_
        have len := fit.length
        simp only [sem, List.length_map] at len
        simp only [caseSum_inl, ← len, untup_tup]

theorem hyps_label (free : Free p ar n bad F) (a : Agree n bad ρ ρ') (go : V → V)
    (fit : Fit (fieldTel ν γ G F) ρ' xs) :
    hyps ν g F ρ (erase ν g F ρ xs) (fun b => go (kids F xs b)) = hypsOf ν γ go F ρ' xs := by
  induction F generalizing n bad ρ ρ' xs with
  | nil => cases fit; rfl
  | cons f F ih =>
    obtain ⟨f, u⟩ := f
    cases f with
    | Plain t => cases fit with
      | cons hx fit => exact ih free.2 (a.push _) fit
    | Rec j ts is => cases fit with
      | @cons _ _ _ x xs hx fit =>
        simp only [erase, hyps, hypsOf, kids, caseSum_inr]
        refine congr (congrArg List.cons ?_) (ih free.2 (a.bind _ x) fit)
        refine (raw_tele hg free.1.2.1 a).lamT fun ds fit => ?_
        have len := fit.length
        simp only [sem, List.length_map] at len
        simp only [caseSum_inl, ← len, untup_tup]

end

/-- The same constructor at other levels. -/
inductive Twin : List Field → List Field → Prop
  | nil : Twin [] []
  | plain {t t' : Expr} {u u' : Level} {F F' : List Field} :
      Twin F F' → Twin ((.Plain t, u) :: F) ((.Plain t', u') :: F')
  | child {j : Nat} {ts ts' is is' : List Expr} {u u' : Level} {F F' : List Field} :
      ts.length = ts'.length → is.length = is'.length → Twin F F' →
      Twin ((.Rec j ts is, u) :: F) ((.Rec j ts' is', u') :: F')

theorem Twin.length {F F' : List Field} (t : Twin F F') : F.length = F'.length := by
  induction t with
  | nil => rfl
  | plain _ ih | child _ _ _ ih => exact congrArg Nat.succ ih

/-- A label has all that a node's contents depend on. So a node looks the same to a
recursor with other parameters, if it belongs to that recursor's type at all. -/
theorem twin_label {F F' : List Field} (t : Twin F F') (fit : Fit (labelTel ν g F) ρ ls)
    (fit' : Fit (labelTel ν g F') ρ' ls) :
    pos ν g F ρ ls = pos ν g F' ρ' ls ∧
    (∀ b, b ∈' pos ν g F ρ ls → next ν g F ρ ls b = next ν g F' ρ' ls b) ∧
    ∀ f f' : V → V, (∀ b, b ∈' pos ν g F ρ ls → f b = f' b) →
      values ν g F ρ ls f = values ν g F' ρ' ls f' ∧ hyps ν g F ρ ls f = hyps ν g F' ρ' ls f' := by
  induction t generalizing ρ ρ' ls with
  | nil => exact ⟨rfl, fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | plain _ ih => cases fit with
    | cons _ fit => cases fit' with
      | cons _ fit' =>
        obtain ⟨p, n, v⟩ := ih fit fit'
        exact ⟨p, n, fun f f' h => ⟨congrArg (_ :: ·) (v f f' h).1, (v f f' h).2⟩⟩
  | @child j ts ts' is is' _ _ F F' len len' _ ih => cases fit with
    | cons hl fit => cases fit' with
      | cons hl' fit' =>
        obtain ⟨p, n, v⟩ := ih fit fit'
        obtain ⟨same, eq⟩ := lamT_domain (by simpa only [sem, List.length_map] using len)
          ((mem_singleton.mp hl).symm.trans (mem_singleton.mp hl'))
        refine ⟨by simp only [pos, same.tupSet, p], fun b hb => ?_, fun f f' h => ?_⟩
        · obtain ⟨b, hb', rfl⟩ | ⟨b, hb', rfl⟩ := mem_sumSet hb
          · obtain ⟨ds, fit, rfl⟩ := mem_tupSet.mp hb'
            have len₁ := fit.length
            simp only [sem, List.length_map] at len₁
            simp only [next, caseSum_inl, ← len, ← len₁, untup_tup]
            exact congrArg (pairSet _) (eq ds fit)
          · simpa only [next, caseSum_inr] using n b hb'
        · obtain ⟨v, w⟩ := v (fun b => f (inr b)) (fun b => f' (inr b)) fun b hb => h _ (inr_mem hb)
          have head := same.lamT (f := fun ds => f (inl (tup ds))) (g := fun ds => f' (inl (tup ds)))
            fun ds fit => h _ (inl_mem (mem_tupSet.mpr ⟨ds, fit, rfl⟩))
          exact ⟨by simp only [values, head, v], by simp only [hyps, head, w]⟩

/-- What the hypotheses must belong to, for a motive `C` over the index and the tree. -/
def hypSets (ν : Nat → Nat) (g : Globals) (C : V → V → V) : List Field → Env → List V → List V
  | (.Plain _, _) :: F, ρ, x :: xs => hypSets ν g C F (push x ρ) xs
  | (.Rec j ts is, _) :: F, ρ, x :: xs =>
    piT (sem ν g ts) ρ (fun ds => C (ix j (is.map (eval ν g (pushes ds ρ)))) (appSets x ds)) ::
      hypSets ν g C F (push x ρ) xs
  | _, _, _ => []

def constTel (Ts : List V) : Tel := Ts.map fun T _ => T

theorem hyps_fit (hg : ∀ i, i < p.base → g i = γ i) {C : V → V → V} {f r : V → V}
    (free : Free p ar n bad F) (a : Agree n bad ρ ρ') (fit : Fit (labelTel ν g F) ρ ls)
    (hr : ∀ b, b ∈' pos ν g F ρ ls → r b ∈' C (next ν g F ρ ls b) (f b)) (η : Env) :
    Fit (constTel (hypSets ν γ C F ρ' (values ν g F ρ ls f))) η (hyps ν g F ρ ls r) := by
  induction F generalizing n bad ρ ρ' ls f r η with
  | nil => cases fit; exact .nil
  | cons fd F ih =>
    obtain ⟨fd, u⟩ := fd
    cases fd with
    | Plain t => cases fit with
      | cons hx fit => exact ih free.2 (a.push _) fit hr η
    | Rec j ts is => cases fit with
      | @cons _ _ _ l ls hl fit =>
        refine .cons ?_ (ih (f := fun b => f (inr b)) (r := fun b => r (inr b)) free.2 (a.bind _ _) fit
          (fun b hb => by simpa only [next, caseSum_inr] using hr _ (inr_mem hb)) _)
        rw [(raw_tele (ν := ν) hg free.1.2.1 a).lamT fun _ _ => rfl]
        refine lamT_mem fun ds fit => ?_
        have fit := (raw_tele hg free.1.2.1 a).symm.fit fit
        have len := fit.length
        simp only [sem, List.length_map] at len
        have := hr _ (inl_mem (mem_tupSet.mpr ⟨ds, fit, rfl⟩))
        simp only [next, caseSum_inl, ← len, untup_tup] at this
        rw [raw_indices hg (len ▸ free.1.2.2) (a.pushes ds)] at this
        exact (congrArg (_ ∈' C _ ·) (lamT_beta fit)).mpr this

/-- The slots that a constructor's results can't use. -/
def used (bad : List Nat) (F : List Field) : List Nat := F.foldl (fun bad f => advance bad f.1) bad

theorem erase_agree (F : List Field) (a : Agree n bad ρ ρ') (len : xs.length = F.length) :
    Agree (n + F.length) (used bad F) (pushes (erase ν g F ρ xs) ρ) (pushes xs ρ') := by
  induction F generalizing n bad ρ ρ' xs with
  | nil => cases xs with | nil => exact a | cons => cases len
  | cons f F ih =>
    obtain ⟨f, u⟩ := f
    cases xs with
    | nil => cases len
    | cons x xs =>
      rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
      cases f with
      | Plain t => exact ih (a.push x) (Nat.succ.inj len)
      | Rec j ts is => exact ih (a.bind _ x) (Nat.succ.inj len)

theorem Twin.refl : (F : List Field) → Twin F F
  | [] => .nil
  | (.Plain _, _) :: F => .plain (.refl F)
  | (.Rec _ _ _, _) :: F => .child rfl rfl (.refl F)

theorem erase_length (F : List Field) (ρ : Env) (xs : List V) (h : xs.length = F.length) :
    (erase ν g F ρ xs).length = F.length := by
  induction F generalizing ρ xs with
  | nil => cases xs <;> rfl
  | cons f F ih =>
    obtain ⟨f, u⟩ := f
    cases xs with
    | nil => cases h
    | cons x xs => cases f <;> exact congrArg Nat.succ (ih _ _ (Nat.succ.inj h))

end
end K1.Model
