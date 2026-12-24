import K1.Once

/-! A kernel derivation is finite, so it uses finitely many universes and instances. With bounds
that are large enough, it is a derivation in `K1.Model`. -/

namespace K1

/-- `D` where a development may use `Sort u` for `u ≤ top` and the instances `usable`. -/
def Signature.limit (D : Signature) (top : Nat) (usable : Nat → List Level → Prop) : Signature :=
  { D with top, usable }

/-- The signature where a declaration with `k` level parameters is checked. -/
def Signature.params (D : Signature) (k : Nat) : Signature := { D with universes := k }

theorem Step.limit {D : Signature} {top : Nat} {usable : Nat → List Level → Prop} {a b : Expr}
    (h : Step D a b) : Step (D.limit top usable) a b := by
  induction h with
  | delta i b => exact .delta i b
  | rule i b t f r => exact .rule i b t f r
  | _ => constructor <;> assumption

end K1

namespace K1.Model
open Nominal

variable {ν : Nat → Nat} {D d : Signature} {G : Ctx} {A x y : Expr} {n k base : Nat} {b : IndBlock}
  {P Q : Signature → Prop}

/-- `P` holds of `D` with all bounds that are large enough. -/
def Ev (D : Signature) (P : Signature → Prop) : Prop :=
  ∃ (N : Nat) (U : List (Nat × List Level)), ∀ top usable, N ≤ top →
    (∀ i ls, (i, ls) ∈ U → D.arity i ≠ none → usable i ls) → P (D.limit top usable)

theorem Ev.pure (h : ∀ top usable, P (D.limit top usable)) : Ev D P := ⟨0, [], fun _ _ _ _ => h _ _⟩

theorem Ev.ap (h : Ev D fun E => P E → Q E) (p : Ev D P) : Ev D Q :=
  let ⟨N, U, h⟩ := h
  let ⟨M, W, p⟩ := p
  ⟨max N M, U ++ W, fun t u le used =>
    h t u (by omega) (fun i ls m => used i ls (List.mem_append_left _ m))
      (p t u (by omega) fun i ls m => used i ls (List.mem_append_right _ m))⟩

section
variable {P₁ P₂ P₃ P₄ : Signature → Prop}

theorem Ev.map (p : Ev D P) (f : ∀ top usable, P (D.limit top usable) → Q (D.limit top usable)) : Ev D Q :=
  (Ev.pure f).ap p

theorem Ev.map2 (a : Ev D P₁) (b : Ev D P₂)
    (f : ∀ top usable, P₁ (D.limit top usable) → P₂ (D.limit top usable) → Q (D.limit top usable)) : Ev D Q :=
  (Ev.pure (P := fun E => P₁ E → P₂ E → Q E) f).ap a |>.ap b

theorem Ev.map3 (a : Ev D P₁) (b : Ev D P₂) (c : Ev D P₃)
    (f : ∀ top usable, P₁ (D.limit top usable) → P₂ (D.limit top usable) → P₃ (D.limit top usable) →
      Q (D.limit top usable)) : Ev D Q :=
  (Ev.map2 (Q := fun E => P₃ E → Q E) a b f).ap c

theorem Ev.map4 (a : Ev D P₁) (b : Ev D P₂) (c : Ev D P₃) (d : Ev D P₄)
    (f : ∀ top usable, P₁ (D.limit top usable) → P₂ (D.limit top usable) → P₃ (D.limit top usable) →
      P₄ (D.limit top usable) → Q (D.limit top usable)) : Ev D Q :=
  (Ev.map3 (Q := fun E => P₄ E → Q E) a b c f).ap d
end

theorem Ev.list {α : Type} {P : α → Signature → Prop} : (l : List α) → (∀ a ∈ l, Ev D (P a)) →
    Ev D fun E => ∀ a ∈ l, P a E
  | [], _ => .pure fun _ _ => nofun
  | a :: l, h => (h a List.mem_cons_self).map2 (Ev.list l fun a m => h a (List.mem_cons_of_mem _ m))
      fun _ _ p q => List.forall_mem_cons.mpr ⟨p, q⟩

theorem Ev.entries {α : Type} {P : Nat → α → Signature → Prop} (l : List α)
    (h : ∀ i a, l[i]? = some a → Ev D (P i a)) : Ev D fun E => ∀ i a, l[i]? = some a → P i a E := by
  refine (Ev.list (P := fun i E => ∀ a, l[i]? = some a → P i a E) (List.range l.length) fun i _ => ?_).map
    fun _ _ h i a e => h i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp e).1) a e
  cases e : l[i]? with
  | none => exact .pure fun _ _ _ h => by rw [e] at h; cases h
  | some a => exact (h i a e).map fun _ _ p _ h => by rw [e] at h; cases h; exact p

theorem Ev.const {i : Nat} {ls : List Level} (h : InstanceOf D i ls) :
    Ev D fun E => Direct ν E G (.Const i ls) (D.typeAt i ls) :=
  ⟨0, [(i, ls)], fun _ _ _ used =>
    .const h (used i ls List.mem_cons_self (by rw [h.1]; nofun))⟩

theorem Ev.sort {u : Level} (h : Valid D u) : Ev D fun E => Direct ν E G (.Sort u) (.Sort u.succ) :=
  ⟨u.eval ν, [], fun _ _ le _ => .sort h le⟩

theorem Ev.struct {i : Nat} {ls : List Level} {ps fs : List Expr} {T : Expr} (F : Nat → Expr) (h : InstanceOf D i ls)
    (t : T = apps (.Const i ls) ps) (s : D.struct i ls ps = some fs)
    (ih : ∀ i f, fs[i]? = some f → Ev D fun E => Conv ν E G (F i) (.App f x) (.App f y)) :
    Ev D fun E => Edge ν E G T x y :=
  have ⟨N, U, all⟩ := Ev.entries fs ih
  ⟨N, (i, ls) :: U, fun top usable le used =>
    .struct F h (used i ls List.mem_cons_self (by rw [h.1]; nofun)) t s
      (all top usable le fun i ls m => used i ls (List.mem_cons_of_mem _ m))⟩

set_option maxHeartbeats 2000000 in
theorem ev_conv (ν : Nat → Nat) (h : K1.Conv D G A x y) : Ev D fun E => Conv ν E G A x y := by
  apply K1.Conv.rec
    (motive_1 := fun g e t _ => Ev D fun E => HasType ν E g e t)
    (motive_2 := fun g e t _ => Ev D fun E => Direct ν E g e t)
    (motive_3 := fun g t a b _ => Ev D fun E => Conv ν E g t a b)
    (motive_4 := fun g t a b _ => Ev D fun E => Edge ν E g t a b) (t := h)
  all_goals intros
  · rename_i a; exact .map a fun _ _ => .direct
  · rename_i a b; exact .map2 a b fun _ _ => .change
  · rename_i lookup; exact .pure fun _ _ => .var lookup
  · rename_i inst; exact .const inst
  · rename_i valid; exact .sort valid
  · rename_i a b; exact .map2 a b fun _ _ => .pi
  · rename_i a b; exact .map2 a b fun _ _ => .sigma
  · rename_i a b; exact .map2 a b fun _ _ => .lam
  · rename_i a; exact .map a fun _ _ => .freshApp
  · rename_i a b; exact .map2 a b fun _ _ => .app
  · rename_i a b c d; exact .map4 a b c d fun _ _ => .pair
  · rename_i a; exact .map a fun _ _ => .fst
  · rename_i a; exact .map a fun _ _ => .snd
  · rename_i valid; exact .pure fun _ _ => .unit valid
  · rename_i valid; exact .pure fun _ _ => .triv valid
  · rename_i valid; exact .pure fun _ _ => .empty valid
  · rename_i a b; exact .map2 a b fun _ _ => .elimEmpty
  · rename_i a b c; exact .map3 a b c fun _ _ => .id
  · rename_i a b; exact .map2 a b fun _ _ => .refl
  · rename_i scope _ _ a b c; exact .map3 a b c fun _ _ a b c => .j a scope b c
  · rename_i a b c; exact .map3 a b c fun _ _ => .seq
  · rename_i a b; exact .map2 a b fun _ _ => .srefl
  · rename_i valid; exact .pure fun _ _ => .sempty valid
  · rename_i a b; exact .map2 a b fun _ _ => .elimSEmpty
  · rename_i a; exact .map a fun _ _ => .squash
  · rename_i a b; exact .map2 a b fun _ _ => .mkSquash
  · rename_i a b c; exact .map3 a b c fun _ _ => .elimSquash
  · rename_i a; exact .map a fun _ _ => .unsquashEmpty
  · exact .pure fun _ _ => .nat
  · exact .pure fun _ _ => .zero
  · rename_i a; exact .map a fun _ _ => .succ
  · exact .pure fun _ _ => .natLit
  · rename_i a b c d; exact .map4 a b c d fun _ _ => .elimNat
  · rename_i a; exact .map a fun _ _ => .nil
  · rename_i a b c; exact .map3 a b c fun _ _ => .back
  · rename_i a b c; exact .map3 a b c fun _ _ => .link
  · rename_i step; exact .pure fun _ _ => .compute step.limit
  · rename_i a b; exact .map2 a b fun _ _ => .change
  · exact .pure fun _ _ => .unit
  · exact .pure fun _ _ => .empty
  · exact .pure fun _ _ => .sempty
  · exact .pure fun _ _ => .seqProof
  · exact .pure fun _ _ => .packed
  · rename_i a; exact .map a fun _ _ => .piEta
  · rename_i a b; exact .map2 a b fun _ _ => .sigmaEta
  · exact .pure fun _ _ => .litZero
  · exact .pure fun _ _ => .litSucc
  · rename_i a b; exact .map2 a b fun _ _ => .pi
  · rename_i a b; exact .map2 a b fun _ _ => .sigma
  · rename_i a b c; exact .map3 a b c fun _ _ => .id
  · rename_i a b c; exact .map3 a b c fun _ _ => .seq
  · rename_i a; exact .map a fun _ _ => .squash
  · rename_i a; exact .map a fun _ _ => .succ
  · rename_i a; exact .map a fun _ _ => .fst
  · rename_i a; exact .map a fun _ _ => .snd
  · rename_i a b; exact .map2 a b fun _ _ => .app
  · rename_i a b; exact .map2 a b fun _ _ => .refl
  · rename_i a b; exact .map2 a b fun _ _ => .elimEmpty
  · rename_i a b; exact .map2 a b fun _ _ => .elimSEmpty
  · rename_i a b c; exact .map3 a b c fun _ _ => .j
  · rename_i a b c d; exact .map4 a b c d fun _ _ => .elimNat
  · rename_i F inst t s _ ih; exact .struct F inst t s ih

/-- Each kernel derivation stays below some bound. -/
theorem ev_typed (ν : Nat → Nat) (h : K1.HasType D G x A) : Ev D fun E => HasType ν E G x A :=
  (ev_conv ν (.nil h)).map fun _ _ => Conv.left

/-! ## Checks of data types -/

theorem ev_families (h : K1.HasType (withFamilies D base b k) G x A) (ν : Nat → Nat) :
    Ev D fun E => HasType ν (withFamilies E base b k) G x A := by
  obtain ⟨N, U, h⟩ := ev_typed ν h
  refine ⟨N, U, fun top usable le used => h top _ le fun i ls m a => ?_⟩
  by_cases r : base ≤ i ∧ i < base + b.members.length
  · exact .inl r
  · refine .inr (used i ls m ?_)
    simpa [withFamilies, Signature.extend, familiesOnly, r] using a

variable {J : Ctx → Expr → Expr → Prop} {J' : Signature → Ctx → Expr → Expr → Prop}

theorem Domains.ev (hJ : ∀ {G t A}, J G t A → Ev D fun E => J' E G t A) {ts : List Domain}
    (h : Domains J G ts) : Ev D fun E => Domains (J' E) G ts := by
  induction ts generalizing G with
  | nil => exact .pure fun _ _ => trivial
  | cons t ts ih => exact (hJ h.1).map2 (ih h.2) fun _ _ => And.intro

theorem FieldsTyped.ev (hJ : ∀ {G t A}, J G t A → Ev D fun E => J' E G t A) {us : List Level} {p : Nat}
    {R : Ctx → Nat → Prop} {R' : Signature → Ctx → Nat → Prop} (hR : ∀ {G n}, R G n → Ev D fun E => R' E G n)
    {F : List Field} (h : FieldsTyped J base us p R G n F) :
    Ev D fun E => FieldsTyped (J' E) base us p (R' E) G n F := by
  induction F generalizing G n with
  | nil => exact hR h
  | cons f F ih => exact (hJ h.1).map2 (ih h.2) fun _ _ => And.intro

variable {J₁ : Ctx → Expr → Expr → Prop} {J₁' : Signature → Ctx → Expr → Expr → Prop}

theorem IndTyped.ev (hJ : ∀ {G t A}, J G t A → Ev D fun E => J' E G t A)
    (hJ₁ : ∀ {G t A}, J₁ G t A → Ev D fun E => J₁' E G t A) {us : List Level}
    (h : IndTyped J J₁ k base us b) : Ev D fun E => IndTyped (J' E) (J₁' E) k base us b := by
  refine .map3 (Domains.ev hJ h.params) (Ev.list b.members fun m hm => Domains.ev hJ (h.indices m hm))
    (Ev.entries (P := fun _ x E => FieldsTyped (J₁' E) base us b.params.length (fun G n => ∃ u, J₁' E G
        (apps (.Const (base + x.1) us) (slots n 0 b.params.length ++ x.2.results)) (.Sort u))
        b.tele.reverse b.params.length x.2.fields) b.allCtors fun c x hc =>
      FieldsTyped.ev hJ₁ (fun ⟨u, h⟩ => (hJ₁ h).map fun _ _ h => ⟨u, h⟩) (h.ctors hc))
    fun _ _ p i c => ⟨h.positive, p, i, fun {_ _ _} hc => c _ _ hc⟩

theorem CoTyped.ev (hJ : ∀ {G t A}, J G t A → Ev D fun E => J' E G t A)
    (hJ₁ : ∀ {G t A}, J₁ G t A → Ev D fun E => J₁' E G t A) {us : List Level} {d : CoIndDecl}
    (h : CoTyped J J₁ k base us d) : Ev D fun E => CoTyped (J' E) (J₁' E) k base us d :=
  .map3 (Domains.ev hJ h.params) (Domains.ev hJ h.indices) (Ev.list d.fields fun f hf => hJ₁ (h.fields f hf))
    fun _ _ p i f => ⟨h.positive, p, i, f⟩

/-! ## Developments -/

/-- One check bounds the checks at finitely many instances. -/
theorem Ev.instances {Q : (Nat → Nat) → Signature → Prop} (h : ∀ ν, Ev (d.params k) (Q ν)) (ν : Nat → Nat)
    (L : List (List Level)) : Ev d fun E => ∀ ls ∈ L, Q (valuesAt ν ls) (checkAt E k ls) :=
  Ev.list L fun ls _ =>
    have ⟨N, U, h⟩ := h (valuesAt ν ls)
    ⟨N, U.map fun p => (p.1, p.2.map (·.subst (at' ls))), fun top _ le used =>
      h top _ le fun i _ m a => used i _ (List.mem_map_of_mem (f := fun p => (p.1, p.2.map (·.subst (at' ls)))) m) a⟩

end K1.Model

namespace K1
open Model Nominal

/-- What the kernel accepts, in its own rules: `n` globals, each checked once with its level
parameters after the earlier ones. -/
inductive Checked : Nat → Signature → Prop where
  | empty (levels top : Nat) (usable : Nat → List Level → Prop) :
      Checked 0 { universes := levels, arity := fun _ => none, typeAt := fun _ _ => .Nat,
                  bodyAt := fun _ _ => none, usable, top }
  /-- A definition, or a theorem that doesn't unfold. -/
  | defn {n k : Nat} {d : Signature} {ty e : Expr} {u : Level} (reducible : Bool) : Checked n d →
      ClosedAt (d.params k) n ty → ClosedAt (d.params k) n e →
      HasType (d.params k) [] ty (.Sort u) → HasType (d.params k) [] e ty →
      Checked (n+1) (declare d n k (instantiate ty) fun ls => if reducible then some (instantiate e ls) else none)
  | ind {n k : Nat} {d : Signature} {b : IndBlock} : Checked n d →
      IndTyped (HasType (d.params k)) (HasType (withFamilies (d.params k) n b k)) k n (own k) b →
      Checked (n + (b.added n k).count) (d.extend n (b.added n k))
  | struct {n k : Nat} {d : Signature} {b : IndBlock} {m : IndDecl} {c : CtorDecl} : Checked n d →
      IndTyped (HasType (d.params k)) (HasType (withFamilies (d.params k) n b k)) k n (own k) b →
      Shape b m c → Checked (n + (b.structAdded n k).count) (d.extend n (b.structAdded n k))
  | coind {n k : Nat} {d : Signature} {b : CoIndDecl} : Checked n d →
      CoTyped (HasType (d.params k)) (HasType (withFamilies (d.params k) n (coBlock b) k)) k n (own k) b →
      Checked (n + (b.added n k).count) (d.extend n (b.added n k))

variable {n m k : Nat} {D d : Signature} {ν : Nat → Nat}

theorem Checked.arity_lt (h : Checked n D) {i : Nat} (a : D.arity i ≠ none) : i < n := by
  induction h with
  | empty => exact (a rfl).elim
  | defn _ _ _ _ _ _ ih =>
    simp only [declare] at a
    split at a
    · omega
    · have := ih a; omega
  | _ =>
    rename_i ih
    simp only [Signature.extend] at a
    split at a
    · omega
    · have := ih a; omega

/-- With these bounds, `P` holds. The instances in use are exactly those of `U`. -/
def Bounded (n : Nat) (D : Signature) (P : Signature → Prop) (U₀ : List (Nat × List Level)) : Prop :=
  ∃ (N : Nat) (U : List (Nat × List Level)), (∀ p ∈ U₀, p ∈ U) ∧ (∀ p ∈ U, n ≤ p.1 → p ∈ U₀) ∧
    ∀ top usable, N ≤ top → (∀ i ls, i < n → (usable i ls ↔ (i, ls) ∈ U)) → P (D.limit top usable)

theorem Bounded.and {P Q : Signature → Prop} (h : ∀ U, Bounded n d P U) (low : ∀ {i}, d.arity i ≠ none → i < n)
    (q : Ev d Q) (U : List (Nat × List Level)) : Bounded n d (fun E => P E ∧ Q E) U := by
  obtain ⟨N, W, q⟩ := q
  obtain ⟨M, X, sub, _, p⟩ := h (U ++ W)
  refine ⟨max N M, X.filter (·.1 < n) ++ U, fun p hp => List.mem_append_right _ hp, fun p hp le => ?_,
    fun top usable le iff => ?_⟩
  · rcases List.mem_append.mp hp with hp | hp
    · have := of_decide_eq_true (List.mem_filter.mp hp).2; omega
    · exact hp
  · have iff' i ls (lt : i < n) : usable i ls ↔ (i, ls) ∈ X := (iff i ls lt).trans
      ⟨fun m => (List.mem_append.mp m).elim (fun m => (List.mem_filter.mp m).1) fun m => sub _ (List.mem_append_left _ m),
        fun m => List.mem_append_left _ (List.mem_filter.mpr ⟨m, decide_eq_true lt⟩)⟩
    exact ⟨p top usable (by omega) iff', q top usable (by omega) fun i ls m a =>
      (iff' i ls (low a)).mpr (sub _ (List.mem_append_right _ m))⟩

/-- The next declarations only have the instances of `U₀`. -/
theorem Bounded.next {P Q : Signature → Prop} (h : Bounded n d P U₀) (le : n ≤ m)
    (f : ∀ top usable, (∀ i ls, n ≤ i → i < m → usable i ls → (i, ls) ∈ U₀) →
      P (d.limit top usable) → Q (D.limit top usable)) : Bounded m D Q U₀ := by
  obtain ⟨N, U, sub, new, p⟩ := h
  exact ⟨N, U, sub, fun p hp le => new p hp (by omega), fun top usable le' iff =>
    f top usable (fun i ls ge lt u => new _ ((iff i ls lt).mp u) ge)
      (p top usable le' fun i ls lt => iff i ls (by omega))⟩

/-- The instances of a declaration at `n` that are in `U₀`. -/
private def wanted (n k : Nat) (U₀ : List (Nat × List Level)) : List (List Level) :=
  (U₀.filter (n ≤ ·.1)).map (·.2.take k)

private theorem wanted_mem {i : Nat} {ls : List Level} (ge : n ≤ i) (h : (i, ls) ∈ U₀) : ls.take k ∈ wanted n k U₀ :=
  List.mem_map.mpr ⟨(i, ls), List.mem_filter.mpr ⟨h, decide_eq_true ge⟩, rfl⟩

private theorem used_wanted {count : Nat} {usable : Nat → List Level → Prop} {top : Nat} {ls : List Level}
    (all : ∀ i ls, n ≤ i → i < n + count → usable i ls → (i, ls) ∈ U₀) (h : Uses (d.limit top usable) n count k ls) :
    ls ∈ wanted n k U₀ := by
  obtain ⟨i, us, lt, rfl, use⟩ := h
  exact wanted_mem (by omega) (all _ _ (by omega) (by omega) use)

/-- What the kernel accepts, and finitely many instances of it, stay below some bound. -/
theorem Checked.bounded (h : Checked n D) (ν : Nat → Nat) : ∀ U₀, Bounded n D (Once ν n) U₀ := by
  induction h with
  | empty levels =>
    exact fun U₀ => ⟨0, U₀, fun _ h => h, fun _ h _ => h, fun top usable _ _ => .empty levels usable top⟩
  | @defn n k d ty e u r h ct ce ht he ih =>
    intro U₀
    have ev := Ev.instances (k := k) (d := d)
      (Q := fun ν E => Model.HasType ν E [] ty (.Sort u) ∧ Model.HasType ν E [] e ty)
      (fun ν => (ev_typed ν ht).map2 (ev_typed ν he) fun _ _ => And.intro) ν (wanted n k U₀)
    refine (Bounded.and ih h.arity_lt ev U₀).next (Nat.le_succ n) fun top usable all ⟨o, q⟩ =>
      Once.defn r o ct ce fun ls len _ use => ?_
    have := q ls (List.take_of_length_le (Nat.le_of_eq len) ▸ wanted_mem (Nat.le_refl n) (all n ls (Nat.le_refl n) (by omega) use))
    exact ⟨⟨u, this.1⟩, this.2⟩
  | @ind n k d b h t ih =>
    intro U₀
    have ev := Ev.instances (k := k) (d := d) (fun ν => IndTyped.ev (ev_typed ν) (ev_families · ν) t) ν (wanted n k U₀)
    exact (Bounded.and ih h.arity_lt ev U₀).next (Nat.le_add_right ..) fun top usable all ⟨o, q⟩ =>
      Once.ind o fun ls _ _ use => q ls (used_wanted all use)
  | @struct n k d b _ _ h t s ih =>
    intro U₀
    have ev := Ev.instances (k := k) (d := d) (fun ν => IndTyped.ev (ev_typed ν) (ev_families · ν) t) ν (wanted n k U₀)
    exact (Bounded.and ih h.arity_lt ev U₀).next (Nat.le_add_right ..) fun top usable all ⟨o, q⟩ =>
      Once.struct o (fun ls _ _ use => q ls (used_wanted all use)) s
  | @coind n k d b h t ih =>
    intro U₀
    have ev := Ev.instances (k := k) (d := d) (fun ν => CoTyped.ev (ev_typed ν) (ev_families · ν) t) ν (wanted n k U₀)
    exact (Bounded.and ih h.arity_lt ev U₀).next (Nat.le_add_right ..) fun top usable all ⟨o, q⟩ =>
      Once.coind o fun ls _ _ use => q ls (used_wanted all use)

/-- A development that the kernel accepts, with a term `e` in it, is one of `K1.Model` for some
bound on the universes, and for all higher ones. -/
theorem Checked.model (h : Checked n D) {e T : Expr} (t : HasType D [] e T) (ν : Nat → Nat) :
    ∃ N, ∀ top, N ≤ top → ∃ usable, Once ν n (D.limit top usable) ∧ Model.HasType ν (D.limit top usable) [] e T := by
  obtain ⟨N, U, _, _, p⟩ := Bounded.and (h.bounded ν) h.arity_lt (ev_typed ν t) []
  exact ⟨N, fun top le => ⟨fun i ls => (i, ls) ∈ U, p top _ le fun _ _ _ => .rfl⟩⟩

/-- A proof of `Empty` that the kernel accepts needs more universes than the sets have. It is a
proof under every bound that is large enough, and under no bound up to 2. -/
theorem Checked.empty_needs (h : Checked n D) {e : Expr} {l : Level} (t : HasType D [] e (.Empty l)) (ν : Nat → Nat) :
    (∃ N, ∀ top, N ≤ top →
      ∃ usable, Once ν n (D.limit top usable) ∧ Model.HasType ν (D.limit top usable) [] e (.Empty l)) ∧
    ∀ top usable, Once ν n (D.limit top usable) → Model.HasType ν (D.limit top usable) [] e (.Empty l) → 2 < top :=
  ⟨h.model t ν, fun _ _ o t => Nat.lt_of_not_le fun le => o.consistent le l e t⟩

/-! ## Examples -/

section
variable {G : Ctx} {b : IndBlock}

private theorem param_good {p : Prefix} (h : 0 < p.levels) : Good p (.param 0) := by
  refine ⟨⟨.cons nofun .nil, fun p => ?_⟩, ?_⟩
  · intro hp; cases List.mem_singleton.mp hp; exact Nat.le_refl _
  · simp [Level.param, h]

/-- `id.{u} : Π A : Sort u. A → A`, after anything else. -/
example (h : Checked n d) : ∃ D, Checked (n+1) D ∧ D.arity n = some 1 := by
  have good : Valid (d.params 1) (.param 0) := param_good (p := ⟨n, 1⟩) Nat.zero_lt_one
  refine ⟨_, .defn (k := 1) (ty := .Pi (.Sort (.param 0)) (.Pi (.Var 0) (.Var 1)))
    (e := .Lam (.Sort (.param 0)) (.Lam (.Var 0) (.Var 0))) true h ?_ ?_
    (.direct (.pi (.direct (.sort good)) (.direct (.pi (.direct (.var (A := .Sort (.param 0)) rfl))
      (.direct (.var (A := .Sort (.param 0)) rfl))))))
    (.direct (.lam (.direct (.sort good)) (.direct (.lam (.direct (.var (A := .Sort (.param 0)) rfl))
      (.direct (.var (A := .Var 0) rfl)))))), by simp [declare]⟩
  · simpa [ClosedAt, Nominal.Raw] using good
  · simpa [ClosedAt, Nominal.Raw] using good

private theorem family {T : Expr} (ok : 0 < b.members.length) (len : ls.length = k)
    (valid : ∀ l ∈ ls, Valid d l) (ty : (familiesOnly b k).ty 0 ls = T) :
    HasType (withFamilies d n b k) G (.Const n ls) T := by
  have inst : InstanceOf (withFamilies d n b k) n ls :=
    ⟨by simp [withFamilies, Signature.extend, familiesOnly, ok, len], valid⟩
  have eq : (withFamilies d n b k).typeAt n ls = T := by
    simp only [withFamilies, Signature.extend, Nat.sub_self]
    rw [if_pos ⟨Nat.le_refl _, Nat.lt_add_of_pos_right ok⟩]
    exact ty
  exact eq ▸ .direct (.const inst)

/-- `inductive N : Type { zero, succ (n : N) }` -/
private def peano : IndBlock :=
  ⟨[], [⟨[], .zero, [⟨[], []⟩, ⟨[(.Rec 0 [] [], .zero)], []⟩]⟩]⟩

private theorem zero_good {p : Prefix} : Good p .zero := ⟨⟨.nil, nofun⟩, nofun⟩

private theorem peano_checked :
    IndTyped (HasType d) (HasType (withFamilies d n peano 0)) k n (own 0) peano := by
  have fam (G) : HasType (withFamilies d n peano 0) G (.Const n []) (.Sort .zero) :=
    family (Nat.lt_succ_self 0) rfl nofun rfl
  refine ⟨⟨nofun, fun d hd => ?_⟩, trivial, fun m hm => ?_, fun {c i d} hc => ?_⟩
  · cases List.mem_singleton.mp hd
    refine ⟨⟨zero_good, trivial, nofun, trivial, nofun⟩, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨rfl, nofun⟩
    · cases List.mem_singleton.mp hc
      exact ⟨rfl, ⟨zero_good, rfl⟩, ⟨rfl, trivial, nofun⟩, nofun⟩
  · cases List.mem_singleton.mp hm; exact trivial
  · match c, hc with
    | 0, hc => cases hc; exact ⟨_, fam _⟩
    | 1, hc => cases hc; exact ⟨fam _, _, fam _⟩
    | _+2, hc => cases hc

/-- `structure Fixed { n : Nat, same : Id Nat n n }`, where a field uses an earlier one. -/
private def fixed : IndBlock :=
  ⟨[], [⟨[], .zero, [⟨[(.Plain .Nat, .zero), (.Plain (.Id .Nat (.Var 0) (.Var 0)), .zero)], []⟩]⟩]⟩

private theorem fixed_checked :
    IndTyped (HasType d) (HasType (withFamilies d n fixed 0)) k n (own 0) fixed := by
  have fam (G) : HasType (withFamilies d n fixed 0) G (.Const n []) (.Sort .zero) :=
    family (Nat.lt_succ_self 0) rfl nofun rfl
  have var : HasType (withFamilies d n fixed 0) [.Nat] (.Var 0) .Nat := .direct (.var (A := .Nat) rfl)
  refine ⟨⟨nofun, fun d hd => ?_⟩, trivial, fun m hm => ?_, fun {c i d} hc => ?_⟩
  · cases List.mem_singleton.mp hd
    refine ⟨⟨zero_good, trivial, nofun, trivial, nofun⟩, fun c hc => ?_⟩
    cases List.mem_singleton.mp hc
    exact ⟨rfl, ⟨zero_good, rfl⟩, trivial, ⟨zero_good, rfl⟩, by simp [CheckField, Nominal.Raw, advance], nofun⟩
  · cases List.mem_singleton.mp hm; exact trivial
  · match c, hc with
    | 0, hc => cases hc; exact ⟨.direct .nat, .direct (.id (.direct .nat) var var), _, fam _⟩
    | _+1, hc => cases hc

/-- `coinductive Stream { head : Nat, tail : Stream }` -/
private def stream : CoIndDecl := ⟨[], [], .zero, [(.Plain .Nat, .zero), (.Rec 0 [] [], .zero)]⟩

private theorem stream_checked :
    CoTyped (HasType d) (HasType (withFamilies d n (coBlock stream) 0)) k n (own 0) stream := by
  have fam (G) : HasType (withFamilies d n (coBlock stream) 0) G (.Const n []) (.Sort .zero) :=
    family (Nat.lt_succ_self 0) rfl nofun rfl
  refine ⟨⟨⟨zero_good, trivial, nofun, trivial, nofun⟩, fun f hf => ?_⟩, trivial, trivial, fun f hf => ?_⟩
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨⟨zero_good, rfl⟩, trivial⟩
    · cases List.mem_singleton.mp hf; exact ⟨⟨zero_good, rfl⟩, rfl, trivial, nofun⟩
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact .direct .nat
    · cases List.mem_singleton.mp hf; exact fam _

/-- `inductive List.{u} (A : Sort u) : Sort u { nil, cons (head : A) (tail : List A) }` -/
private def list : IndBlock :=
  ⟨[(.Sort (.param 0), (Level.param 0).succ)], [⟨[], .param 0, [⟨[], []⟩,
    ⟨[(.Plain (.Var 0), .param 0), (.Rec 0 [] [], .param 0)], []⟩]⟩]⟩

private theorem list_checked :
    IndTyped (HasType (d.params 1)) (HasType (withFamilies (d.params 1) n list 1)) 1 n (own 1) list := by
  have good : Good ⟨n, 1⟩ (.param 0) := param_good Nat.zero_lt_one
  have up : Good ⟨n, 1⟩ (Level.param 0).succ :=
    ⟨Level.canonical_succ good.1, by simp [Level.succ, Level.add, Level.param]⟩
  have le : (Level.param 0).isLeq (.param 0) = true := (Level.isLeq_iff_eval good.1).mpr fun _ => Nat.le_refl _
  have fam (G : Ctx) (i : Nat) (hi : HasType (withFamilies (d.params 1) n list 1) G (.Var i) (.Sort (.param 0))) :
      HasType (withFamilies (d.params 1) n list 1) G (.App (.Const n (own 1)) (.Var i)) (.Sort (.param 0)) := by
    refine .direct (.app (B := .Sort (.param 0)) (family (Nat.lt_succ_self 0) rfl (fun l hl => ?_) ?_) hi)
    · cases List.mem_singleton.mp hl; exact good
    · have same : (Level.param 0).subst (at' (own 1)) = .param 0 := by
        have h := own_at (k := 1) (ls := own 1) rfl fun l hl => by cases List.mem_singleton.mp hl; exact good.1
        exact List.singleton_inj.mp h
      change Expr.Pi (.Sort ((Level.param 0).subst _)) (.Sort ((Level.param 0).subst _)) = _
      rw [same]
  refine ⟨⟨nofun, fun d hd => ?_⟩, ⟨.direct (.sort good), trivial⟩, fun m hm => ?_, fun {c i d} hc => ?_⟩
  · cases List.mem_singleton.mp hd
    refine ⟨⟨good, ⟨good, trivial⟩, by simpa [list] using up, trivial, nofun⟩, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨rfl, nofun⟩
    · cases List.mem_singleton.mp hc
      exact ⟨rfl, ⟨good, le⟩, ⟨Nat.zero_lt_one, nofun⟩, ⟨good, le⟩, ⟨rfl, trivial, nofun⟩, nofun⟩
  · cases List.mem_singleton.mp hm; exact trivial
  · match c, hc with
    | 0, hc => cases hc; exact ⟨_, fam [.Sort (.param 0)] 0 (.direct (.var (A := .Sort (.param 0)) rfl))⟩
    | 1, hc =>
      cases hc
      exact ⟨.direct (.var (A := .Sort (.param 0)) rfl),
        fam [.Var 0, .Sort (.param 0)] 1 (.direct (.var (A := .Sort (.param 0)) rfl)),
        _, fam [_, .Var 0, .Sort (.param 0)] 2 (.direct (.var (A := .Sort (.param 0)) rfl))⟩
    | _+2, hc => cases hc

/-- A polymorphic type and the three kinds of data, after anything that the kernel accepts. -/
example (h : Checked n d) : ∃ (D : Signature) (m : Nat), Checked m D ∧ D.arity n = some 1 ∧
    D.arity (n+4) = some 0 ∧ D.arity (n+8) = some 0 ∧ D.arity (n+12) = some 0 := by
  have s₁ := h.ind (k := 1) list_checked
  have s₂ := s₁.ind (k := 0) peano_checked
  have s₃ := s₂.struct (k := 0) fixed_checked (m := ⟨[], .zero, _⟩) ⟨rfl, rfl, rfl, by simp⟩
  have s₄ := s₃.coind (k := 0) stream_checked
  refine ⟨_, _, s₄, ?_, ?_, ?_, ?_⟩ <;>
    simp [Signature.extend, IndBlock.added, IndBlock.structAdded, CoIndDecl.added, IndBlock.allCtors,
      list, peano, fixed, stream] <;> (repeat' split) <;> first | rfl | omega

end
end K1
