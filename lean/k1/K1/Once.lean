import K1.Signatures
import K1.Natural

/-! The kernel checks a declaration once, with level parameters. Here that gives the checks at each
instance, which `SigValid` asks for. -/

namespace K1.Model
open Nominal

variable {ν : Nat → Nat} {D E : Signature} {σ : Nat → Level} {G : Ctx} {A B x y : Expr} {n k base : Nat}
  {ls : List Level} {b : IndBlock}

/-! ## Putting in levels -/

set_option maxHeartbeats 2000000 in
/-- Like for the rules without a bound. What `D` says of its parameters at the values of `σ`
holds in `E`. -/
theorem Conv.substLevel (t : Conv (fun i => (σ i).eval ν) D G A x y) (h : LevelSubst D E σ)
    (use : ∀ {i ls}, D.usable i ls → E.usable i (ls.map (·.subst σ))) (top : D.top ≤ E.top) :
    Conv ν E (G.map (Expr.substLevel σ)) (A.substLevel σ) (x.substLevel σ) (y.substLevel σ) := by
  let L := Expr.substLevel σ
  apply Conv.rec
    (motive_1 := fun g e a _ => HasType ν E (g.map L) (L e) (L a))
    (motive_2 := fun g e a _ => Direct ν E (g.map L) (L e) (L a))
    (motive_3 := fun g a e b _ => Conv ν E (g.map L) (L a) (L e) (L b))
    (motive_4 := fun g a e b _ => Edge ν E (g.map L) (L a) (L e) (L b)) (t := t)
  all_goals
    intros
    simp only [L, levels_subst, levels_shift, levels_fresh, levels_branch, levels_natStep,
      Expr.substLevel, h.succ, h.max, List.map_cons] at *
  · rename_i a; exact .direct a
  · rename_i a b; exact .change a b
  · rename_i lookup
    apply Direct.var
    rw [List.getElem?_map, lookup]
    rfl
  · rename_i hi hu
    rw [h.typeAt hi]
    exact .const (h.inst hi) (use hu)
  · rename_i hu
    exact .sort (h.ok _) (Nat.le_trans (Nat.le_of_eq (Level.eval_subst ..)) (Nat.le_trans hu top))
  · rename_i a b; exact .pi a b
  · rename_i a b; exact .sigma a b
  · rename_i a b; exact .lam a b
  · rename_i a; exact .freshApp a
  · rename_i a b; exact .app a b
  · rename_i a b c d; exact .pair a b c d
  · rename_i a; exact .fst a
  · rename_i a; exact .snd a
  · exact .unit (h.ok _)
  · exact .triv (h.ok _)
  · exact .empty (h.ok _)
  · rename_i a b; exact .elimEmpty a b
  · rename_i a b c; exact .id a b c
  · rename_i a b; exact .refl a b
  · rename_i _ j _ _ path base motive
    exact .j path (levels_scope σ j) motive base
  · rename_i a b c; exact .seq a b c
  · rename_i a b; exact .srefl a b
  · exact .sempty (h.ok _)
  · rename_i a b; exact .elimSEmpty a b
  · rename_i a; exact .squash a
  · rename_i a b; exact .mkSquash a b
  · rename_i a b c; exact .elimSquash a b c
  · rename_i a; exact .unsquashEmpty a
  · exact .nat
  · exact .zero
  · rename_i a; exact .succ a
  · exact .natLit
  · apply Direct.elimNat <;> assumption
  · rename_i a; exact .nil a
  · rename_i a b c; exact .back a b c
  · rename_i a b c; exact .link a b c
  · rename_i step
    exact .compute (step.substLevel h)
  · rename_i a b; exact .change a b
  · exact .unit
  · exact .empty
  · exact .sempty
  · exact .seqProof
  · exact .packed
  · rename_i a; exact .piEta a
  · rename_i a b; exact .sigmaEta a b
  · exact .litZero
  · exact .litSucc
  · rename_i a b; exact .pi a b
  · rename_i a b; exact .sigma a b
  · rename_i a b c; exact .id a b c
  · rename_i a b c; exact .seq a b c
  · rename_i a; exact .squash a
  · rename_i a; exact .succ a
  · rename_i a; exact .fst a
  · rename_i a; exact .snd a
  · rename_i a b; exact .app a b
  · rename_i a b; exact .refl a b
  · rename_i a b; exact .elimEmpty a b
  · rename_i a b; exact .elimSEmpty a b
  · rename_i a b c; exact .j a b c
  · apply Edge.elimNat <;> assumption
  · rename_i fs _ _ _ F hi hu t s _ ih
    subst t
    refine .struct (fun i => (F i).substLevel σ) (h.inst hi) (use hu) (levels_apps ..) (h.struct hi s) fun i f e => ?_
    obtain ⟨g, eq, rfl⟩ := (by simpa using e : ∃ g, fs[i]? = some g ∧ g.substLevel σ = f)
    exact ih i g eq

theorem Conv.left (c : Conv ν D G A x y) : HasType ν D G x A := by
  cases c with
  | nil h => exact h
  | back h => exact h
  | link h => exact h

theorem HasType.substLevel (t : HasType (fun i => (σ i).eval ν) D G x A) (h : LevelSubst D E σ)
    (use : ∀ {i ls}, D.usable i ls → E.usable i (ls.map (·.subst σ))) (top : D.top ≤ E.top) :
    HasType ν E (G.map (Expr.substLevel σ)) (x.substLevel σ) (A.substLevel σ) :=
  ((Conv.nil t).substLevel h use top).left

/-! ## One check, read at an instance -/

/-- The signature where the kernel checks a declaration with `k` level parameters. An instance of
a constant is in use there if it is after `ls` is put in. -/
def checkAt (D : Signature) (k : Nat) (ls : List Level) : Signature :=
  { D with universes := k, usable := fun i us => D.usable i (us.map (·.subst (at' ls))) }

/-- The values of the parameters at the instance `ls`. -/
def valuesAt (ν : Nat → Nat) (ls : List Level) : Nat → Nat := fun i => (at' ls i).eval ν

/-- The levels at which a declaration mentions itself. -/
def own (k : Nat) : List Level := (List.range k).map Level.param

theorem eval_param (w : Nat → Nat) (i : Nat) : (Level.param i).eval w = w i := by
  change Max.max (w i + 0) 0 = w i; omega

theorem own_at (len : ls.length = k) (hl : ∀ l ∈ ls, l.Canonical) : (own k).map (·.subst (at' ls)) = ls := by
  apply List.ext_getElem (by simp [own, len])
  intro i h₁ h₂
  have hc : ∀ i, (at' ls i).Canonical := fun i => by
    rw [at']
    cases h : ls[i]? with
    | none => exact ⟨.nil, nofun⟩
    | some l => exact hl l (List.mem_of_getElem? h)
  simp only [own, List.getElem_map, List.getElem_range]
  refine (Level.eq_iff_eval (Level.canonical_subst _ hc) (hl _ (List.getElem_mem h₂))).mpr fun v => ?_
  rw [Level.eval_subst, eval_param, at', List.getElem?_eq_getElem h₂]
  rfl

theorem valid_at (valid : ∀ l ∈ ls, Valid D l) (i : Nat) : Valid D (at' ls i) :=
  at_good (p := ⟨0, D.universes⟩) valid i

/-- Putting in valid levels leads from the check back to the signature. -/
theorem lift (nat : D.Natural) (valid : ∀ l ∈ ls, Valid D l) : LevelSubst (checkAt D k ls) D (at' ls) :=
  have hσ i := (valid_at valid i).1
  { valid := valid_at valid
    inst := fun hi => ⟨by simpa using hi.1, fun l hl => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hl
      exact ⟨u.canonical_subst hσ, u.subst_bound fun i => (valid_at valid i).2⟩⟩
    typeAt := fun _ => nat.ty hσ _ _
    bodyAt := fun _ e => (nat.body hσ _ _).trans (congrArg _ e)
    bodyNone := fun _ e => (nat.body hσ _ _).trans (congrArg _ e)
    target := id
    rule := fun _ e => (nat.rule hσ _ _ _ _).trans (congrArg _ e)
    struct := fun _ e => (nat.struct hσ _ _ _).trans (congrArg _ e) }

theorem HasType.at (nat : D.Natural) (valid : ∀ l ∈ ls, Valid D l)
    (t : HasType (valuesAt ν ls) (checkAt D k ls) G x A) :
    HasType ν D (G.map (.substLevel (at' ls))) (x.substLevel (at' ls)) (A.substLevel (at' ls)) :=
  t.substLevel (lift nat valid) id (Nat.le_refl _)

theorem families_natural (b : IndBlock) (k : Nat) : (familiesOnly b k).Natural where
  ty hσ i ls := by
    simp only [familiesOnly, ← block_inst hσ]
    rw [show ((b.inst ls).substLevel _).members = (b.inst ls).members.map _ from rfl, List.getElem?_map]
    cases (b.inst ls).members[i]? with
    | some => exact IndBlock.levels_familyTy _
    | none => rfl
  rule _ _ _ _ _ := rfl
  struct _ _ _ _ := rfl

/-- The same where the families are there as names. -/
theorem HasType.at_families (nat : D.Natural) (valid : ∀ l ∈ ls, Valid D l)
    (t : HasType (valuesAt ν ls) (withFamilies (checkAt D k ls) base b k) G x A) :
    HasType ν (withFamilies D base b k) (G.map (.substLevel (at' ls))) (x.substLevel (at' ls))
      (A.substLevel (at' ls)) := by
  have l := lift (k := k) (nat.extend (n := base) (families_natural b k)) valid
  exact t.substLevel ⟨l.valid, l.inst, l.typeAt, l.bodyAt, l.bodyNone, l.target, l.rule, l.struct⟩
    (fun h => h) (Nat.le_refl _)

/-! ## The checks of a data type at an instance -/

section shapes
variable {p q : Prefix} {bad ar : List Nat} {s u : Level} {e : Expr}

theorem raw_inst (hb : p.base = q.base) (hσ : ∀ i, Good q (σ i)) (h : Raw p n bad e) :
    Raw q n bad (e.substLevel σ) := by
  have good (u : Level) : Good q (u.subst σ) :=
    ⟨u.canonical_subst fun i => (hσ i).1, u.subst_bound fun i => (hσ i).2⟩
  induction e generalizing n bad <;> simp_all [Expr.substLevel, Raw]

theorem tele_inst (hb : p.base = q.base) (hσ : ∀ i, Good q (σ i)) {ts : List Expr} (h : Tele p n bad ts) :
    Tele q n bad (ts.map (.substLevel σ)) := by
  induction ts generalizing n bad with
  | nil => trivial
  | cons t ts ih => exact ⟨raw_inst hb hσ h.1, ih h.2⟩

theorem small_inst (hσ : ∀ i, Good q (σ i)) (hs : s.Canonical) (h : Nominal.Small p s u) :
    Nominal.Small q (s.subst σ) (u.subst σ) := by
  refine ⟨⟨u.canonical_subst fun i => (hσ i).1, u.subst_bound fun i => (hσ i).2⟩, ?_⟩
  refine (Level.isLeq_iff_eval (s.canonical_subst fun i => (hσ i).1)).mpr fun v => ?_
  simp only [Level.eval_subst]
  exact (Level.isLeq_iff_eval hs).mp h.2 _

theorem header_inst (hb : p.base = q.base) (hσ : ∀ i, Good q (σ i)) {ps is : List Domain}
    (h : Nominal.Header p ps is s) :
    Nominal.Header q (substDomains σ ps) (substDomains σ is) (s.subst σ) := by
  have good (u : Level) : Good q (u.subst σ) :=
    ⟨u.canonical_subst fun i => (hσ i).1, u.subst_bound fun i => (hσ i).2⟩
  obtain ⟨hs, hp, _, hi, small⟩ := h
  have fsts (ts : List Domain) : (substDomains σ ts).map Prod.fst = (ts.map Prod.fst).map (.substLevel σ) := by
    simp [substDomains, Function.comp_def]
  refine ⟨good s, fsts ps ▸ tele_inst hb hσ hp, fun a ha => ?_, ?_, fun a ha => ?_⟩
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha; exact good _
  · rw [fsts, substDomains, List.length_map]; exact tele_inst hb hσ hi
  · obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ha; exact small_inst hσ hs.1 (small a ha')

theorem checkField_inst (hb : p.base = q.base) (hσ : ∀ i, Good q (σ i)) {f : FieldDecl}
    (h : CheckField p ar n bad f) : CheckField q ar n bad (f.substLevel σ) := by
  cases f with
  | Plain t => exact raw_inst hb hσ h
  | Rec j ts is =>
    obtain ⟨len, tele, raw⟩ := h
    refine ⟨by simpa using len, tele_inst hb hσ tele, fun i hi => ?_⟩
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hi
    rw [List.length_map]
    exact raw_inst hb hσ (raw i hi')

theorem fields_inst (hb : p.base = q.base) (hσ : ∀ i, Good q (σ i)) (hs : s.Canonical) {res : List Expr}
    {F : List Field} (h : Fields p ar s n bad res F) :
    Fields q ar (s.subst σ) n bad (res.map (.substLevel σ)) (F.map fun f => (f.1.substLevel σ, f.2.subst σ)) := by
  induction F generalizing n bad with
  | nil =>
    intro i hi
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hi
    exact raw_inst hb hσ (h i hi')
  | cons f F ih =>
    obtain ⟨small, free, rest⟩ := h
    refine ⟨small_inst hσ hs small, checkField_inst hb hσ free, ?_⟩
    have : advance bad (f.1.substLevel σ) = advance bad f.1 := by cases f.1 <;> rfl
    rw [this]
    exact ih rest

theorem positive_inst (hb : p.base = q.base) (hσ : ∀ i, Good q (σ i)) (h : Positive p b) :
    Positive q (b.substLevel σ) := by
  refine ⟨by simpa [IndBlock.substLevel] using h.1, fun d hd => ?_⟩
  obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hd
  obtain ⟨head, ctors⟩ := h.2 d hd'
  refine ⟨header_inst hb hσ head, fun c hc => ?_⟩
  obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
  refine ⟨by simpa [CtorDecl.substLevel, IndDecl.substLevel, substDomains] using (ctors c hc').1, ?_⟩
  have := fields_inst hb hσ head.1.1 (ctors c hc').2
  rw [IndBlock.params_len]
  have ar : (b.substLevel σ).members.map (fun m => m.indices.length) = b.members.map fun m => m.indices.length := by
    simp [IndBlock.substLevel, IndDecl.substLevel, substDomains, Function.comp_def]
  rw [ar]
  exact this

theorem coPositive_inst (hb : p.base = q.base) (hσ : ∀ i, Good q (σ i)) {d : CoIndDecl} (h : CoPositive p d) :
    CoPositive q (d.substLevel σ) := by
  refine ⟨header_inst hb hσ h.1, fun f hf => ?_⟩
  obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hf
  have := h.2 f hf'
  refine ⟨small_inst hσ h.1.1.1 this.1, ?_⟩
  rw [CoIndDecl.params_len, CoIndDecl.indices_len]
  exact checkField_inst hb hσ this.2

variable {J J' J₁ J₁' : Ctx → Expr → Expr → Prop}

theorem Domains.inst (hJ : ∀ {G t A}, J G t A → J' (G.map (.substLevel σ)) (t.substLevel σ) (A.substLevel σ))
    {ts : List Domain} (h : Domains J G ts) : Domains J' (G.map (.substLevel σ)) (substDomains σ ts) := by
  induction ts generalizing G with
  | nil => trivial
  | cons t ts ih => exact ⟨hJ h.1, ih h.2⟩

theorem FieldsTyped.inst
    (hJ : ∀ {G t A}, J G t A → J' (G.map (.substLevel σ)) (t.substLevel σ) (A.substLevel σ))
    {R R' : Ctx → Nat → Prop} (hR : ∀ {G n}, R G n → R' (G.map (.substLevel σ)) n) {us : List Level} {p : Nat}
    {F : List Field} (h : FieldsTyped J base us p R G n F) :
    FieldsTyped J' base (us.map (·.subst σ)) p R' (G.map (.substLevel σ)) n
      (F.map fun f => (f.1.substLevel σ, f.2.subst σ)) := by
  induction F generalizing G n with
  | nil => exact hR h
  | cons f F ih =>
    have := ih h.2
    rw [List.map_cons, levels_fieldTy] at this
    exact ⟨levels_fieldTy (σ := σ) .. ▸ hJ h.1, this⟩

theorem IndTyped.inst
    (hJ : ∀ {G t A}, J G t A → J' (G.map (.substLevel σ)) (t.substLevel σ) (A.substLevel σ))
    (hJ₁ : ∀ {G t A}, J₁ G t A → J₁' (G.map (.substLevel σ)) (t.substLevel σ) (A.substLevel σ)) {U : Nat}
    (hσ : ∀ i, Good ⟨base, U⟩ (σ i)) {us : List Level} (h : IndTyped J J₁ k base us b) :
    IndTyped J' J₁' U base (us.map (·.subst σ)) (b.substLevel σ) := by
  refine ⟨positive_inst (p := ⟨base, k⟩) rfl hσ h.positive, Domains.inst hJ h.params, fun m hm => ?_, fun {c i d} hc => ?_⟩
  · obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
    have := Domains.inst hJ (h.indices m hm')
    rwa [List.map_reverse, ← IndBlock.levels_tele] at this
  · rw [IndBlock.levels_ctors, List.getElem?_map] at hc
    cases hd : b.allCtors[c]? with
    | none => simp [hd] at hc
    | some x =>
      simp only [hd, Option.map_some', Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      have := FieldsTyped.inst (R' := fun G n => ∃ u, J₁' G (apps (.Const (base + x.1) (us.map (·.subst σ)))
        (slots n 0 b.params.length ++ (x.2.substLevel σ).results)) (.Sort u)) hJ₁ (fun ⟨u, h⟩ => ⟨u.subst σ, by
          have := hJ₁ h
          simpa only [levels_apps, List.map_append, levels_slots, Expr.substLevel] using this⟩) (h.ctors hd)
      rw [List.map_reverse, ← IndBlock.levels_tele] at this
      rw [IndBlock.params_len]
      exact this

theorem CoTyped.inst
    (hJ : ∀ {G t A}, J G t A → J' (G.map (.substLevel σ)) (t.substLevel σ) (A.substLevel σ))
    (hJ₁ : ∀ {G t A}, J₁ G t A → J₁' (G.map (.substLevel σ)) (t.substLevel σ) (A.substLevel σ)) {U : Nat}
    (hσ : ∀ i, Good ⟨base, U⟩ (σ i)) {us : List Level} {d : CoIndDecl} (h : CoTyped J J₁ k base us d) :
    CoTyped J' J₁' U base (us.map (·.subst σ)) (d.substLevel σ) := by
  refine ⟨coPositive_inst (p := ⟨base, k⟩) (q := ⟨base, U⟩) rfl hσ h.positive, Domains.inst hJ h.params, ?_, fun f hf => ?_⟩
  · have := Domains.inst hJ h.indices
    rwa [List.map_reverse, ← CoIndDecl.params_map] at this
  · obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hf
    have := hJ₁ (h.fields f hf')
    rw [List.map_reverse, ← CoIndDecl.levels_tele, levels_fieldTy] at this
    rw [CoIndDecl.params_len, CoIndDecl.indices_len]
    exact this
end shapes

/-- One check of a block, read at each instance in use. -/
def IndOnce (ν : Nat → Nat) (D : Signature) (base k count : Nat) (b : IndBlock) : Prop :=
  ∀ ls : List Level, ls.length = k → (∀ l ∈ ls, Valid D l) → Uses D base count k ls →
    IndTyped (HasType (valuesAt ν ls) (checkAt D k ls))
      (HasType (valuesAt ν ls) (withFamilies (checkAt D k ls) base b k)) k base (own k) b

def CoIndOnce (ν : Nat → Nat) (D : Signature) (base k : Nat) (d : CoIndDecl) : Prop :=
  ∀ ls : List Level, ls.length = k → (∀ l ∈ ls, Valid D l) → Uses D base (d.added base k).count k ls →
    CoTyped (HasType (valuesAt ν ls) (checkAt D k ls))
      (HasType (valuesAt ν ls) (withFamilies (checkAt D k ls) base (coBlock d) k)) k base (own k) d

theorem IndOnce.checked {count : Nat} (nat : D.Natural) (h : IndOnce ν D base k count b) :
    IndChecked ν D base k count b := by
  intro ls len valid use
  have := (h ls len valid use).inst (HasType.at nat valid) (HasType.at_families nat valid)
    (U := D.universes) (fun i => valid_at valid i)
  rwa [own_at len fun l hl => (valid l hl).1] at this

theorem CoIndOnce.checked {d : CoIndDecl} (nat : D.Natural) (h : CoIndOnce ν D base k d) :
    CoIndChecked ν D base k d := by
  intro ls len valid use
  have := (h ls len valid use).inst (HasType.at nat valid) (HasType.at_families nat valid)
    (U := D.universes) (fun i => valid_at valid i)
  rwa [own_at len fun l hl => (valid l hl).1] at this

/-! ## Signatures that are checked once -/

/-- Each declaration has one check, with its level parameters. At the instances in use, this
check has to stay below the bound on universes and only use instances in use. -/
inductive Once (ν : Nat → Nat) : Nat → Signature → Prop where
  | empty (levels : Nat) (usable : Nat → List Level → Prop) (top : Nat) :
      Once ν 0 { universes := levels, arity := fun _ => none, typeAt := fun _ _ => .Nat,
                 bodyAt := fun _ _ => none, usable, top }
  /-- A definition, or a theorem that doesn't unfold. -/
  | defn {n k : Nat} {d : Signature} {ty e : Expr} (reducible : Bool) : Once ν n d →
      ClosedAt { d with universes := k } n ty → ClosedAt { d with universes := k } n e →
      (∀ ls : List Level, ls.length = k → (∀ l ∈ ls, Valid d l) → d.usable n ls →
        (∃ u, HasType (valuesAt ν ls) (checkAt d k ls) [] ty (.Sort u)) ∧
        HasType (valuesAt ν ls) (checkAt d k ls) [] e ty) →
      Once ν (n+1) (declare d n k (instantiate ty) fun ls => if reducible then some (instantiate e ls) else none)
  | ind {n k : Nat} {d : Signature} {b : IndBlock} :
      Once ν n d → IndOnce ν d n k (b.added n k).count b →
      Once ν (n + (b.added n k).count) (d.extend n (b.added n k))
  | struct {n k : Nat} {d : Signature} {b : IndBlock} {m : IndDecl} {c : CtorDecl} :
      Once ν n d → IndOnce ν d n k (b.structAdded n k).count b → Shape b m c →
      Once ν (n + (b.structAdded n k).count) (d.extend n (b.structAdded n k))
  | coind {n k : Nat} {d : Signature} {b : CoIndDecl} :
      Once ν n d → CoIndOnce ν d n k b →
      Once ν (n + (b.added n k).count) (d.extend n (b.added n k))

theorem declare_natural (nat : D.Natural) (ty e : Expr) (r : Bool) :
    (declare D n k (instantiate ty) fun ls => if r then some (instantiate e ls) else none).Natural where
  ty hσ i ls := by
    simp only [declare]
    split
    · exact levels_inst hσ ty ls
    · exact nat.ty hσ ..
  body hσ i ls := by
    simp only [declare]
    split
    · cases r
      · rfl
      · exact congrArg some (levels_inst hσ e ls).symm
    · exact nat.body hσ ..
  rule hσ i ls args x := nat.rule hσ ..
  struct hσ i ls ps := by
    simp only [declare]
    split
    · rfl
    · exact nat.struct hσ ..

theorem Once.natural (h : Once ν n D) : D.Natural := by
  induction h with
  | empty => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | defn r _ _ _ _ ih => exact declare_natural ih _ _ r
  | ind _ _ ih => exact ih.extend (added_natural ..)
  | struct _ _ _ ih => exact ih.extend (struct_natural ..)
  | coind _ _ ih => exact ih.extend (record_natural ..)

/-- One check gives the check at every instance. -/
theorem Once.valid (h : Once ν n D) (top : D.top ≤ 2) : ∃ γ, SigValid ν n D γ := by
  induction h with
  | empty => exact ⟨_, .empty _ _ top⟩
  | ind h chk ih => obtain ⟨g, ok⟩ := ih top; exact ⟨_, .ind ok (chk.checked h.natural)⟩
  | struct h chk s ih => obtain ⟨g, ok⟩ := ih top; exact ⟨_, .struct ok (chk.checked h.natural) s⟩
  | coind h chk ih => obtain ⟨g, ok⟩ := ih top; exact ⟨_, .coind ok (chk.checked h.natural)⟩
  | @defn n k d ty e r h ct ce chk ih =>
    obtain ⟨g, ok⟩ := ih top
    refine ⟨_, .add (value := fun ls => eval ν g baseEnv (instantiate e ls)) ok fun ls len valid use => ?_⟩
    obtain ⟨⟨u, ht⟩, he⟩ := chk ls len valid use
    have raw {t : Expr} (h : ClosedAt { d with universes := k } n t) : ClosedAt d n (instantiate t ls) :=
      raw_inst (p := ⟨n, k⟩) (q := ⟨n, d.universes⟩) rfl (fun i => valid_at valid i) h
    refine ⟨raw ct, ⟨_, ht.at h.natural valid⟩, ?_⟩
    cases r
    · exact .opaqueProof (raw ce) (he.at h.natural valid)
    · exact .definition (raw ce) (he.at h.natural valid)

/-- No closed term has an empty type, if each declaration is checked once. -/
theorem Once.consistent (h : Once ν n D) (top : D.top ≤ 2) (l : Level) (e : Expr) :
    ¬ HasType ν D [] e (.Empty l) :=
  let ⟨_, ok⟩ := h.valid top
  Model.consistent ok l e

end K1.Model
