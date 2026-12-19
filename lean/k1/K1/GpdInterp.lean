import K1.GpdBase
import K1.Conv

namespace K1.Gpd.Univ

/-- Raise both objects and paths, retaining all the path data. -/
def raiseG.{u,v} (A : Groupoid.{u}) : Groupoid where
  Obj := ULift.{v} A.Obj
  Id x y := ULift.{v} (A.Id x.down y.down)
  refl x := ⟨A.refl x.down⟩
  symm p := ⟨A.symm p.down⟩
  trans p q := ⟨A.trans p.down q.down⟩
  left p := congrArg ULift.up (A.left p.down)
  right p := congrArg ULift.up (A.right p.down)
  assoc p q r := congrArg ULift.up (A.assoc p.down q.down r.down)
  cancel p := congrArg ULift.up (A.cancel p.down)
  cancel' p := congrArg ULift.up (A.cancel' p.down)

def raiseF {A B : Groupoid.{0}} (f : A ⥤ B) : raiseG.{0,1} A ⥤ raiseG.{0,1} B where
  obj x := ⟨f.obj x.down⟩
  map p := ⟨f.map p.down⟩
  map_id x := congrArg ULift.up (f.map_id x.down)
  map_comp p q := congrArg ULift.up (f.map_comp p.down q.down)

def raiseIso {A B : Groupoid.{0}} (f : Iso A B) : Iso (raiseG.{0,1} A) (raiseG.{0,1} B) :=
  ⟨raiseF f.hom, raiseF f.inv, congrArg raiseF f.left, congrArg raiseF f.right⟩

def GpdU : Fin 2 → Groupoid.{2}
  | 0 => raiseG.{1,2} U
  | 1 => core.{1}

def promote : GpdU 0 ⥤ GpdU 1 where
  obj X := raiseG X.down
  map f := raiseIso f.down
  map_id _ := rfl
  map_comp _ _ := rfl

def embed {i j : Fin 2} (h : i ≤ j) : GpdU i ⥤ GpdU j :=
  if e : i = j then e ▸ Functor.id (GpdU i)
  else by
    have a : i = 0 := by omega
    have b : j = 1 := by omega
    subst i j
    exact promote

theorem embed_id (i : Fin 2) : embed (Fin.le_refl i) = Functor.id (GpdU i) := by
  simp [embed]

theorem embed_comp {i j k : Fin 2} (h : i ≤ j) (g : j ≤ k) :
    (embed h).comp (embed g) = embed (Fin.le_trans h g) := by
  by_cases a : i = j
  · subst j
    rw [embed_id]; rfl
  have b : j = k := by omega
  subst k
  rw [embed_id]; rfl

def readCode (i : Fin 2) : GpdFam.{2,1} (GpdU i) :=
  match i with
  | 0 => ⟨fun X => raiseG X.down, fun f => raiseF f.down.hom, fun _ => rfl, fun _ _ => rfl⟩
  | 1 => ⟨fun X => X, fun f => f.hom, fun _ => rfl, fun _ _ => rfl⟩

theorem cumulative {i j : Fin 2} (h : i ≤ j) :
    (readCode j).reindex (embed h) = readCode i := by
  by_cases e : i = j
  · subst j
    rw [embed_id]; rfl
  have a : i = 0 := by omega
  have b : j = 1 := by omega
  subst i j
  rfl

variable (v : Nat → Nat) (a b : Level)

def rank (h : a.eval v < 2) : Fin 2 := ⟨a.eval v,h⟩

theorem rank_max (ha : a.eval v < 2) (hb : b.eval v < 2) :
    (rank v (a.max b) (by rw [Level.eval_max]; omega)).val =
      max (rank v a ha).val (rank v b hb).val := by
  exact Level.eval_max v a b

theorem rank_succ (h : a.succ.eval v < 2) :
    (rank v a.succ h).val = a.eval v + 1 := Level.eval_succ v a

theorem sort_succ (h : a.succ.eval v < 2) :
    ∃ c : (GpdU (rank v a.succ h)).Obj,
      (readCode (rank v a.succ h)).fibre c = U ∧ a.eval v = 0 := by
  have e := rank_succ v a h
  have r : rank v a.succ h = 1 := by omega
  rw [r]
  exact ⟨U, rfl, by omega⟩

theorem rank_subst (σ : Nat → Level) (h : (a.subst σ).eval v < 2) :
    rank v (a.subst σ) h =
      rank (fun i => (σ i).eval v) a (by rwa [← Level.eval_subst]) :=
  Fin.ext (Level.eval_subst v a σ)

def inclusion (hb : b.Canonical) (hle : a.isLeq b = true) (h : b.eval v < 2) :
    GpdU (rank v a (Nat.lt_of_le_of_lt ((Level.isLeq_iff_eval hb).mp hle v) h)) ⥤
      GpdU (rank v b h) :=
  embed (i := rank v a _) (j := rank v b h) ((Level.isLeq_iff_eval hb).mp hle v)

/-- At a zero maximum we compute before raising. The upper level also
accepts mixed native sizes via the universe parameters of PiTy/SigmaTy. -/
def smallCode {G : Groupoid} (A : GpdFam.{_,0} G) : G ⥤ GpdU 0 where
  obj x := ⟨A.fibre x⟩
  map p := ⟨(classify A).map p⟩
  map_id x := congrArg ULift.up ((classify A).map_id x)
  map_comp p q := congrArg ULift.up ((classify A).map_comp p q)

def lower : GpdU 0 ⥤ U where
  obj X := X.down
  map f := f.down
  map_id _ := rfl
  map_comp _ _ := rfl

theorem lower_closure {G : Groupoid} (c : G ⥤ GpdU 0)
    (d : (decode (c.comp lower)).ext ⥤ GpdU 0) :
    let A := decode (c.comp lower)
    let B := decode (d.comp lower)
    ∃ p s : G ⥤ GpdU 0,
      decode (p.comp lower) = A.PiTy B ∧ decode (s.comp lower) = A.SigmaTy B := by
  intro A B
  exact ⟨smallCode (A.PiTy B), smallCode (A.SigmaTy B), rfl, rfl⟩

theorem small_decode {G : Groupoid} (A : GpdFam.{_,0} G) :
    (readCode 0).reindex (smallCode A) = (readCode 1).reindex ((smallCode A).comp promote) :=
  rfl

theorem large_decode {G : Groupoid} (A : GpdFam.{_,1} G) :
    (readCode 1).reindex (classify A) = A := rfl

theorem upper_closure {G : Groupoid} {i j : Fin 2} (c : G ⥤ GpdU i)
    (d : ((readCode i).reindex c).ext ⥤ GpdU j) (h : max i.val j.val = 1) :
    let A := (readCode i).reindex c
    let B := (readCode j).reindex d
    ∃ p s : G ⥤ GpdU ⟨max i.val j.val, by omega⟩,
      (readCode ⟨max i.val j.val, by omega⟩).reindex p = A.PiTy B ∧
      (readCode ⟨max i.val j.val, by omega⟩).reindex s = A.SigmaTy B := by
  intro A B
  have e : (⟨max i.val j.val, by omega⟩ : Fin 2) = 1 := Fin.ext h
  rw [e]
  exact ⟨classify (A.PiTy B), classify (A.SigmaTy B), rfl, rfl⟩

end K1.Gpd.Univ

namespace K1.Gpd.Interp
open GpdFam

/-- Record the decomposition of comprehension. Equality of the total
groupoids alone need not identify the chosen projection or its fibres. -/
inductive History where
  | start
  | code (prev : History)
  | term (prev : History) (G : Groupoid.{1}) (A : GpdFam.{1,0} G)

/-- The ambient universe also accommodates contexts with a small type variable. -/
structure Scope where
  raw : Ctx
  ctx : Groupoid.{1}
  history : History

def nil : Scope := ⟨[], Univ.raiseG.{0,1} (discrete Unit), .start⟩
abbrev Small (Γ : Scope) := GpdFam.{1,0} Γ.ctx
abbrev sortFam (Γ : Scope) := constFam Γ.ctx Univ.U

def extend (Γ : Scope) (T : Expr) (A : Small Γ) : Scope := ⟨T :: Γ.raw, A.ext, .term Γ.history Γ.ctx A⟩
def bindSort (Γ : Scope) : Scope := ⟨.Sort .zero :: Γ.raw, (sortFam Γ).ext, .code Γ.history⟩

/-- A type variable ranges over small groupoids, with isomorphisms on arrows. -/
def generic (Γ : Scope) : (bindSort Γ).ctx ⥤ Univ.U where
  obj x := x.2
  map p := p.2
  map_id _ := rfl
  map_comp _ _ := rfl

inductive Meaning (Γ : Scope) where
  | sort (U : GpdFam.{1,1} Γ.ctx) : Meaning Γ
  | ty (A : Small Γ) : Meaning Γ
  | tm (A : Small Γ) (a : A.Section) : Meaning Γ

section
variable {Γ Δ : Scope}

def Meaning.pull (F : Δ.ctx ⥤ Γ.ctx) : Meaning Γ → Meaning Δ
  | .sort U => .sort (U.reindex F)
  | .ty A => .ty (A.reindex F)
  | .tm A a => .tm (A.reindex F) (a.reindex F)

end

/-- Newest-first lookup keeps the original domain, before Direct.var shifts it. -/
inductive Slot : (Γ : Scope) → Nat → Expr → Meaning Γ → Prop where
  | here : Slot (extend Γ T A) 0 T (.tm _ A.var)
  | code : Slot (bindSort Γ) 0 (.Sort .zero) (.ty (Univ.decode (generic Γ)))
  | there : Slot Γ i S m → Slot (extend Γ T A) (i+1) S (m.pull A.proj)
  | underSort : Slot Γ i S m → Slot (bindSort Γ) (i+1) S (m.pull (sortFam Γ).proj)

theorem lookup {Γ i S m} (h : Slot Γ i S m) : Γ.raw[i]? = some S := by
  induction h with
  | here | code => rfl
  | there _ ih | underSort _ ih => exact ih

abbrev pathTy {G : Groupoid.{1}} (A : GpdFam.{1,0} G) (a b : A.Section) :=
  (A.Id a).reindex (A.diag b)

/-- A graph of the interpretation for the annotated fragment.
The small fragment uses literal level zero for base types. -/
inductive Denotes (D : Signature) : (Γ : Scope) → Expr → Expr → Meaning Γ → Prop where
  | var : Slot Γ i S m → Denotes D Γ (.Var i) (S.shift (i+1) 0) m
  | sort : Valid D .zero → Denotes D Γ (.Sort .zero) (.Sort Level.zero.succ) (.sort (sortFam Γ))
  | unit : Valid D .zero → Denotes D Γ (.Unit .zero) (.Sort .zero) (.ty (unitTy Γ.ctx))
  | empty : Valid D .zero → Denotes D Γ (.Empty .zero) (.Sort .zero) (.ty (emptyTy Γ.ctx))
  | triv : Valid D .zero → Denotes D Γ (.Triv .zero) (.Unit .zero) (.tm _ (triv Γ.ctx))
  | nat : Denotes D Γ .Nat (.Sort .zero) (.ty (natTy Γ.ctx))
  | zero : Denotes D Γ .Zero .Nat (.tm _ (lit Γ.ctx 0))
  | lit : Denotes D Γ (.NatLit k) .Nat (.tm _ (lit Γ.ctx k))
  | succ : Denotes D Γ n .Nat (.tm (natTy Γ.ctx) t) →
      Denotes D Γ (.Succ n) .Nat (.tm _ (succ t))
  | pi : Denotes D Γ T (.Sort u) (.ty A) →
      Denotes D (extend Γ T A) S (.Sort v) (.ty B) →
      Denotes D Γ (.Pi T S) (.Sort (u.max v)) (.ty (A.PiTy B))
  | sigma : Denotes D Γ T (.Sort u) (.ty A) →
      Denotes D (extend Γ T A) S (.Sort v) (.ty B) →
      Denotes D Γ (.Sigma T S) (.Sort (u.max v)) (.ty (A.SigmaTy B))
  | lam : Denotes D Γ T (.Sort u) (.ty A) →
      Denotes D (extend Γ T A) e S (.tm B b) →
      Denotes D Γ (.Lam T e) (.Pi T S) (.tm _ (A.lam B b))
  | app {Γ : Scope} {A : Small Γ} {B : GpdFam.{1,0} A.ext}
      {g : (A.PiTy B).Section} {a : A.Section} : Denotes D Γ f (.Pi T S) (.tm (A.PiTy B) g) → Denotes D Γ x T (.tm A a) →
      Denotes D Γ (.App f x) (S.subst [x]) (.tm _ (A.app B g a))
  | pair {Γ : Scope} {A : Small Γ} {B : GpdFam.{1,0} A.ext}
      {a : A.Section} {b : (B.reindex (A.diag a)).Section} : Denotes D Γ (.Sigma T S) (.Sort u) (.ty (A.SigmaTy B)) →
      Denotes D Γ x T (.tm A a) → Denotes D Γ y (S.subst [x]) (.tm (B.reindex (A.diag a)) b) →
      Denotes D Γ (.Pair (.Sigma T S) x y) (.Sigma T S) (.tm _ (A.pack B a b))
  | fst {Γ : Scope} {A : Small Γ} {B : GpdFam.{1,0} A.ext}
      {r : (A.SigmaTy B).Section} : Denotes D Γ p (.Sigma T S) (.tm (A.SigmaTy B) r) →
      Denotes D Γ (.Fst p) T (.tm A (A.fst B r))
  | snd {Γ : Scope} {A : Small Γ} {B : GpdFam.{1,0} A.ext}
      {r : (A.SigmaTy B).Section} : Denotes D Γ p (.Sigma T S) (.tm (A.SigmaTy B) r) →
      Denotes D Γ (.Snd p) (S.subst [.Fst p]) (.tm _ (A.snd B r))
  | id : Denotes D Γ T (.Sort u) (.ty A) → Denotes D Γ x T (.tm A a) →
      Denotes D Γ y T (.tm A b) → Denotes D Γ (.Id T x y) (.Sort u) (.ty (pathTy A a b))
  | refl : Denotes D Γ T (.Sort u) (.ty A) → Denotes D Γ x T (.tm A a) →
      Denotes D Γ (.Refl T x) (.Id T x x) (.tm _ (A.refl a))

private theorem direct {Γ D T} {e m} (h : Denotes D Γ e T m) : Direct D Γ.raw e T := by
  induction h with
  | var h => exact .var (lookup h)
  | sort h => exact .sort h
  | unit h => exact .unit h
  | empty h => exact .empty h
  | triv h => exact .triv h
  | nat => exact .nat
  | zero => exact .zero
  | lit => exact .natLit
  | succ _ ih => exact .succ (.direct ih)
  | pi _ _ a b => exact .pi (.direct a) (.direct b)
  | sigma _ _ a b => exact .sigma (.direct a) (.direct b)
  | lam _ _ a b => exact .lam (.direct a) (.direct b)
  | app _ _ f x => exact .app (.direct f) (.direct x)
  | pair _ _ _ t x y => exact .pair (.direct t) (.nil (.direct t)) (.direct x) (.direct y)
  | fst _ p => exact .fst (.direct p)
  | snd _ p => exact .snd (.direct p)
  | id _ _ _ t x y => exact .id (.direct t) (.direct x) (.direct y)
  | refl _ _ t x => exact .refl (.direct t) (.direct x)

theorem typed {Γ D T} {e m} (h : Denotes D Γ e T m) : HasType D Γ.raw e T :=
  .direct (direct h)

inductive Context (D : Signature) : Scope → Prop where
  | nil : Context D nil
  | sort : Context D Γ → Valid D .zero → Context D (bindSort Γ)
  | snoc : Context D Γ → Denotes D Γ T (.Sort u) (.ty A) → Context D (extend Γ T A)

variable {Γ Δ : Scope} {D : Signature} {A : Small Γ} {T : Expr}

/-- The Sort 0 rule denotes the constant family classified at level one. -/
def sortCode (Γ : Scope) : Γ.ctx ⥤ Univ.GpdU 1 where
  obj _ := Univ.U
  map _ := Univ.Iso.id _
  map_id _ := rfl
  map_comp _ _ := rfl

theorem decode_sort : (Univ.readCode 1).reindex (sortCode Γ) = sortFam Γ := rfl

def quoteTy (A : Small Γ) : (sortFam Γ).Section where
  val := (Univ.classify A).obj
  natural := (Univ.classify A).map
  unit := (Univ.classify A).map_id
  comp := (Univ.classify A).map_comp

theorem quote_subst (F : Δ.ctx ⥤ Γ.ctx) :
    (quoteTy A).reindex F = quoteTy (Γ := Δ) (A.reindex F) := by
  let mk (c : Δ.ctx ⥤ Univ.U) : (sortFam Δ).Section :=
    ⟨c.obj, c.map, c.map_id, c.map_comp⟩
  exact congrArg mk (Univ.classify_subst A F).symm

theorem code_beta : Univ.decode ((sortFam Γ).diag (quoteTy A) |>.comp (generic Γ)) = A := rfl

theorem var_beta {e} {a : A.Section} (h : Denotes D Γ e T (.tm A a)) :
    Denotes D Γ ((Expr.Var 0).subst [e]) T
      (Meaning.pull (Γ := extend Γ T A) (A.diag a) (.tm _ A.var)) := by
  change Denotes D Γ (e.shift 0 0) T (.tm A a)
  rw [Expr.shift_zero]
  exact h

/-- Binder-free fragment whose rules commute directly with simultaneous
replacement. The hypothesis relates each stored slot to its replacement. -/
def Flat : Expr → Prop
  | .Var _ | .Sort _ | .Unit _ | .Triv _ | .Empty _ | .Nat | .Zero | .NatLit _ => True
  | .Succ n => Flat n
  | .Id t x y => Flat t ∧ Flat x ∧ Flat y
  | .Refl t x => Flat t ∧ Flat x
  | _ => False

def Realizes (D : Signature) (Γ Δ : Scope) (F : Δ.ctx ⥤ Γ.ctx) (args : List Expr) :=
  ∀ {i S m}, Slot Γ i S m →
    Denotes D Δ ((Expr.Var i).subst args) ((S.shift (i+1) 0).subst args) (m.pull F)

theorem flat_subst {e m} (h : Denotes D Γ e T m) (he : Flat e)
    {args} {F : Δ.ctx ⥤ Γ.ctx} (ρ : Realizes D Γ Δ F args) :
    Denotes D Δ (e.subst args) (T.subst args) (m.pull F) := by
  induction h with
  | var h => exact ρ h
  | sort h => exact .sort h
  | unit h => exact .unit h
  | triv h => exact .triv h
  | empty h => exact .empty h
  | nat => exact .nat
  | zero => exact .zero
  | lit => exact .lit
  | succ _ ih => exact .succ (ih he ρ)
  | id _ _ _ a x y =>
    obtain ⟨ha,hx,hy⟩ := he
    exact .id (a ha ρ) (x hx ρ) (y hy ρ)
  | refl _ _ a x =>
    obtain ⟨ha,hx⟩ := he
    exact .refl (a ha ρ) (x hx ρ)
  | _ => contradiction

theorem flat_beta {u e x S} {B : GpdFam.{1,0} A.ext} {b : B.Section} {a : A.Section}
    (t : Denotes D Γ T (.Sort u) (.ty A))
    (body : Denotes D (extend Γ T A) e S (.tm B b))
    (arg : Denotes D Γ x T (.tm A a)) (he : Flat e)
    (ρ : Realizes D (extend Γ T A) Γ (A.diag a) [x]) :
    let m := Meaning.tm (Γ := Γ) _ (A.app B (A.lam B b) a)
    Denotes D Γ (.App (.Lam T e) x) (S.subst [x]) m ∧
    Denotes D Γ (e.subst [x]) (S.subst [x]) m := by
  refine ⟨.app (.lam t body) arg, ?_⟩
  dsimp only
  rw [A.app_lam]
  exact flat_subst body he ρ

/-! The two open judgments specialize UIP to parallel loops. -/
namespace Test
abbrev types := bindSort nil
abbrev X := Univ.decode (generic nil)
abbrev points := extend types (.Var 0) X
abbrev L := pathTy (X.reindex X.proj) X.var X.var
abbrev loops := extend points (.Id (.Var 1) (.Var 0) (.Var 0)) L
abbrev twice := extend loops (.Id (.Var 2) (.Var 1) (.Var 1)) (L.reindex L.proj)

theorem loop_type :
    Denotes D points (.Id (.Var 1) (.Var 0) (.Var 0)) (.Sort .zero) (.ty L) :=
  .id (.var (.there .code)) (.var .here) (.var .here)

theorem loop_context (h : Valid D .zero) : Context D loops :=
  .snoc (.snoc (.sort .nil h) (.var .code)) loop_type

abbrev kGoal := Expr.Id (.Id (.Var 2) (.Var 1) (.Var 1)) (.Var 0) (.Refl (.Var 2) (.Var 1))
abbrev KFam := pathTy (L.reindex L.proj) L.var
  (((X.reindex X.proj).reindex L.proj).refl (X.var.reindex L.proj))

theorem k_type : Denotes D loops kGoal (.Sort .zero) (.ty KFam) := by
  have t : Denotes D loops (.Var 2) (.Sort .zero)
      (.ty ((X.reindex X.proj).reindex L.proj)) := .var (.there (.there .code))
  have x : Denotes D loops (.Var 1) (.Var 2)
      (.tm _ (X.var.reindex L.proj)) := .var (.there .here)
  exact .id (.id t x x) (.var .here) (.refl t x)

theorem no_k_section : ¬ Nonempty KFam.Section := by
  rintro ⟨s⟩
  exact BZ2.loop_ne_refl (s.val ⟨⟨⟨⟨()⟩,BZ2.B⟩,BZ2.b⟩,BZ2.loop⟩).down

abbrev uipGoal := Expr.Id (.Id (.Var 3) (.Var 2) (.Var 2)) (.Var 1) (.Var 0)
abbrev UIPFam := pathTy ((L.reindex L.proj).reindex (L.reindex L.proj).proj)
  (L.var.reindex (L.reindex L.proj).proj) (L.reindex L.proj).var

theorem twice_context (h : Valid D .zero) : Context D twice := by
  have t : Denotes D loops (.Var 2) (.Sort .zero)
      (.ty ((X.reindex X.proj).reindex L.proj)) := .var (.there (.there .code))
  have x : Denotes D loops (.Var 1) (.Var 2)
      (.tm _ (X.var.reindex L.proj)) := .var (.there .here)
  exact .snoc (loop_context h) (.id t x x)

theorem uip_type : Denotes D twice uipGoal (.Sort .zero) (.ty UIPFam) := by
  have t : Denotes D twice (.Var 3) (.Sort .zero)
      (.ty (((X.reindex X.proj).reindex L.proj).reindex (L.reindex L.proj).proj)) :=
    .var (.there (.there (.there .code)))
  have x : Denotes D twice (.Var 2) (.Var 3)
      (.tm _ ((X.var.reindex L.proj).reindex (L.reindex L.proj).proj)) :=
    .var (.there (.there .here))
  exact .id (.id t x x) (.var (.there .here)) (.var .here)

theorem no_uip_section : ¬ Nonempty UIPFam.Section := by
  rintro ⟨s⟩
  exact BZ2.loop_ne_refl (s.val ⟨⟨⟨⟨⟨()⟩,BZ2.B⟩,BZ2.b⟩,BZ2.loop⟩,BZ2.refl⟩).down

end Test

/-! Simultaneous replacement. We first prove the mapVars equations
at arbitrary depth. The transfer lemma then handles weakening (empty
argument list) and uses that instance when lifting term substitutions. -/

private theorem slotCases {i S m} (h : Slot (extend Γ T A) i S m)
    (P : Nat → Expr → Meaning (extend Γ T A) → Prop)
    (z : P 0 T (.tm _ A.var))
    (s : ∀ {j R n}, Slot Γ j R n → P (j+1) R (n.pull A.proj)) : P i S m := by
  suffices aux : ∀ {W i S m}, Slot W i S m → ∀ e : W = extend Γ T A, P i S (e ▸ m) from
    aux h rfl
  intro W j R n hn e
  have a := congrArg Scope.raw e
  have b := congrArg Scope.history e
  cases hn with
  | code | underSort => contradiction
  | @here G U B | @there G _ _ _ U B h =>
    cases Γ
    cases G
    simp only [extend, List.cons.injEq] at a b
    obtain ⟨rfl,rfl⟩ := a
    cases b
    first | exact z | apply s; assumption

private theorem shifts (e : Expr) (n k d : Nat) (h : k ≤ n) :
    (e.shift n d).shift 1 (d+k) = e.shift (n+1) d := by
  unfold Expr.shift
  induction e generalizing d <;>
    simp only [Expr.shift, Expr.mapVars, show d+k+1 = d+1+k by omega, *] <;>
    try rfl
  split <;> simp only [Expr.mapVars] <;> split <;> first | rfl | exact False.elim (by omega)

private theorem push (e : Expr) (l : List Expr) (u c d : Nat) :
    (e.shift 1 d).replace l u (d+c+1) = (e.replace l u (d+c)).shift 1 d := by
  unfold Expr.replace Expr.shift
  induction e generalizing d <;>
    simp only [Expr.replace, Expr.shift, Expr.mapVars, *] <;>
    try rfl
  case Var i =>
    by_cases h : i < d
    · simp [h, show i < d+c+1 by omega, show i < d+c by omega, Expr.mapVars]
    by_cases g : i < d+c
    · simp [h,g, show i+1 < d+c+1 by omega, Expr.mapVars]
    simp only [if_neg h, Expr.mapVars, if_neg g, if_neg (show ¬ i+1 < d+c+1 by omega),
      Nat.add_sub_add_right]
    split
    · simpa only [Nat.zero_add, Expr.shift] using (shifts l[l.length-1-(i-(d+c))] (d+c) d 0 (by omega)).symm
    · simp [Expr.mapVars, show ¬ i - l.length + u < d by omega,
        show i+1-l.length+u = i-l.length+u+1 by omega]

  all_goals simp only [show d+c+1 = d+1+c by omega, *]

private theorem pushMany (e : Expr) (l : List Expr) (u c d : Nat) :
    (e.shift d 0).replace l u (d+c) = (e.replace l u c).shift d 0 := by
  induction d with
  | zero => simp [Expr.shift_zero]
  | succ d ih =>
    rw [← shifts e d 0 0 (by omega), ← shifts _ d 0 0 (by omega),
      show d+1+c = 0+(d+c)+1 by omega, push, Nat.zero_add, ih]

private theorem cancelShift (e x : Expr) (n k d : Nat) (h : k ≤ n) :
    (e.shift (n+1) d).subst [x] (d+k) = e.shift n d := by
  unfold Expr.subst Expr.replace Expr.shift
  induction e generalizing d <;>
    simp only [Expr.mapVars, show d+k+1 = d+1+k by omega, *] <;> try rfl
  case Var i =>
    split
    · simp [Expr.mapVars, show i < d+k by omega]
    · simp [Expr.mapVars, show ¬i+n+1 < d+k by omega,
        show i+n+1-(d+k) ≠ 0 by omega, ← Nat.add_assoc]

private theorem commute (e x : Expr) (l : List Expr) (u c d : Nat) :
    (e.subst [x] d).replace l u (d+c) =
      (e.replace l u (d+c+1)).subst [x.replace l u c] d := by
  unfold Expr.subst Expr.replace
  induction e generalizing d <;>
    simp only [Expr.mapVars, *] <;> try rfl
  case Var i =>
    rcases Nat.lt_trichotomy i d with h|h|h
    · simp [h, Expr.mapVars, show i < d+c by omega, show i < d+c+1 by omega]
    · subst i
      simpa [Expr.mapVars, show d < d+c+1 by omega, Expr.replace] using pushMany x l u c d
    have a : ¬ i-d < 1 := by omega
    simp only [if_neg (show ¬i < d by omega), List.length_cons, List.length_nil, dif_neg a,
      Nat.add_zero, Expr.mapVars]
    by_cases g : i < d+c+1
    · simp [g, show i-1 < d+c by omega, Expr.mapVars, show ¬i < d by omega, show i-d ≠ 0 by omega]
    simp only [if_neg g, if_neg (show ¬ i-1 < d+c by omega),
      show i-(d+c+1) = i-1-(d+c) by omega]
    split
    · simpa only [Nat.zero_add, Expr.subst, Expr.replace] using
        (cancelShift l[l.length-1-(i-1-(d+c))] (x.replace l u c) (d+c) d 0 (by omega)).symm
    · simp [Expr.mapVars, show ¬ i-l.length+u < d by omega,
        show ¬ i-l.length+u-d < 1 by omega,
        show i-1-l.length+u = i-l.length+u-1 by omega]
  all_goals simp only [show d+c+1 = d+1+c by omega, *]

private theorem pushOne (e : Expr) (l : List Expr) (u c : Nat) :
    (e.shift 1 0).replace l u (c+1) = (e.replace l u c).shift 1 0 := by
  simpa only [Nat.zero_add] using push e l u c 0

private theorem single (e x : Expr) (l : List Expr) (u c : Nat) :
    (e.subst [x]).replace l u c =
      (e.replace l u (c+1)).subst [x.replace l u c] := by
  simpa only [Nat.zero_add] using commute e x l u c 0

private def Images (D : Signature) (Γ Δ : Scope) (F : Δ.ctx ⥤ Γ.ctx)
    (l : List Expr) (u c : Nat) :=
  ∀ {i S m}, Slot Γ i S m → Denotes D Δ ((Expr.Var i).replace l u c)
    ((S.shift (i+1) 0).replace l u c) (m.pull F)

private def Weak (D : Signature) :=
  ∀ {Γ : Scope} {T : Expr} {A : Small Γ} {e S m}, Denotes D Γ e S m →
    Denotes D (extend Γ T A) (e.shift 1 0) (S.shift 1 0) (m.pull A.proj)

private theorem shiftSlot {i S m} (h : Slot Γ i S m) :
    Denotes D (extend Γ T A) ((Expr.Var i).shift 1 0) ((S.shift (i+1) 0).shift 1 0)
      (m.pull A.proj) := by
  rw [shifts S (i+1) 0 0 (by omega)]
  exact .var (.there h)

private theorem weakVar {i S m} (h : Denotes D Γ (.Var i) S m) :
    Denotes D (extend Γ T A) ((Expr.Var i).shift 1 0) (S.shift 1 0) (m.pull A.proj) := by
  cases h with | var h => exact shiftSlot h

private theorem under {F : Δ.ctx ⥤ Γ.ctx} {l u c} (w : l ≠ [] → Weak D)
    (ρ : Images D Γ Δ F l u c) :
    Images D (extend Γ T A) (extend Δ (T.replace l u c) (A.reindex F)) (A.lift F) l u (c+1) := by
  intro i S m h
  apply slotCases h (fun i S m => Denotes D (extend Δ (T.replace l u c) (A.reindex F)) ((Expr.Var i).replace l u (c+1))
    ((S.shift (i+1) 0).replace l u (c+1)) (Meaning.pull (Γ := extend Γ T A) (A.lift F) m))
  · rw [pushOne, show (Expr.Var 0).replace l u (c+1) = .Var 0 by simp [Expr.replace, Expr.mapVars]]
    exact .var .here
  · intro j R n hn
    rw [← shifts R (j+1) 0 0 (by omega), pushOne,
      show Expr.Var (j+1) = (Expr.Var j).shift 1 0 from rfl, pushOne]
    have b := ρ hn
    have eq : Meaning.pull (Γ := extend Γ T A) (A.lift F) (n.pull A.proj) =
        Meaning.pull (Γ := Δ) (Δ := extend Δ (T.replace l u c) (A.reindex F))
          (A.reindex F).proj (n.pull (Δ := Δ) F) := by cases n <;> rfl
    rw [eq]
    cases l with
    | nil =>
      by_cases g : j < c
      · simp [Expr.replace, Expr.mapVars, g] at b ⊢
        exact weakVar b
      · simp [Expr.replace, Expr.mapVars, g] at b ⊢
        exact weakVar b
    | cons => exact w (by intro e; cases e) b

private theorem moveTm {B : Small Γ} {a : A.Section} {b : B.Section}
    (p : A = B) (q : HEq a b) : Meaning.tm (Γ := Γ) A a = .tm B b := by
  cases p
  cases q
  rfl

private theorem recast {G : Groupoid.{1}} {U V : GpdFam.{1,0} G} (e : U = V)
    (a : U.Section) : ∃ b : V.Section, HEq a b := by cases e; exact ⟨a,HEq.rfl⟩

private theorem transfer {e m} (h : Denotes D Γ e T m)
    {l u c} {F : Δ.ctx ⥤ Γ.ctx} (w : l ≠ [] → Weak D) (ρ : Images D Γ Δ F l u c) :
    Denotes D Δ (e.replace l u c) (T.replace l u c) (m.pull F) := by
  induction h generalizing Δ c with
  | var h => exact ρ h
  | sort h => exact .sort h
  | unit h => exact .unit h
  | triv h => exact .triv h
  | empty h => exact .empty h
  | nat => exact .nat
  | zero => exact .zero
  | lit => exact .lit
  | succ _ ih => exact .succ (ih ρ)
  | id _ _ _ a x y => exact .id (a ρ) (x ρ) (y ρ)
  | refl _ _ a x => exact .refl (a ρ) (x ρ)
  | pi _ _ a b =>
    simp only [Meaning.pull, Pi_subst]
    exact .pi (a ρ) (b (under w ρ))
  | sigma _ _ a b =>
    simp only [Meaning.pull, Sigma_subst]
    exact .sigma (a ρ) (b (under w ρ))
  | lam _ _ a b =>
    simp only [Meaning.pull]
    rw [moveTm (Pi_subst ..) (lam_subst ..)]
    exact .lam (a ρ) (b (under w ρ))
  | @app f T S x G A B g a _ _ fn arg =>
    obtain ⟨t,ht⟩ := recast (Pi_subst A B F) (g.reindex F)
    have hf := fn ρ
    simp only [Meaning.pull] at hf ⊢
    rw [moveTm (Pi_subst A B F) ht] at hf
    rw [single, app_subst A B g a F t ht]
    exact .app hf (arg ρ)
  | pair _ _ _ p a b =>
    have hp := p ρ
    have hb := b ρ
    simp only [Meaning.pull, Sigma_subst, single] at hp hb ⊢
    rw [moveTm (Sigma_subst ..) (pack_subst ..)]
    exact .pair hp (a ρ) hb
  | @fst p T S G A B r _ ih | @snd p T S G A B r _ ih =>
    obtain ⟨t,ht⟩ := recast (Sigma_subst A B F) (r.reindex F)
    have hp := ih ρ
    simp only [Meaning.pull] at hp ⊢
    rw [moveTm (Sigma_subst A B F) ht] at hp
    obtain ⟨e,q⟩ := projections_subst A B r F t ht
    first
    | rw [e]; exact .fst hp
    | rw [single]; erw [moveTm (congrArg (fun z => (B.reindex (A.lift F)).reindex
        ((A.reindex F).diag z)) e) q]; exact .snd hp

private theorem emptyReplace (e : Expr) (u c : Nat) :
    e.replace [] u c = e.shift u c := by simp [Expr.replace, Expr.shift]

theorem weaken {e S m} (h : Denotes D Γ e S m) :
    Denotes D (extend Γ T A) (e.shift 1 0) (S.shift 1 0) (m.pull A.proj) := by
  rw [← emptyReplace, ← emptyReplace]
  apply transfer h (fun g => False.elim (g rfl))
  intro i S m h
  rw [emptyReplace, emptyReplace]
  exact shiftSlot h

theorem denotes_subst {e m} (h : Denotes D Γ e T m)
    {args} {F : Δ.ctx ⥤ Γ.ctx} (ρ : Realizes D Γ Δ F args) :
    Denotes D Δ (e.subst args) (T.subst args) (m.pull F) :=
  transfer h (fun _ _ _ _ _ _ _ b => weaken b) ρ

theorem diag_realizes {x} {a : A.Section} (arg : Denotes D Γ x T (.tm A a)) :
    Realizes D (extend Γ T A) Γ (A.diag a) [x] := by
  intro i S m h
  apply slotCases h (fun i S m => Denotes D Γ ((Expr.Var i).subst [x])
    ((S.shift (i+1) 0).subst [x]) (Meaning.pull (Γ := extend Γ T A) (A.diag a) m))
  · rw [cancelShift T x 0 0 0 (by omega), Expr.shift_zero]
    exact var_beta arg
  · intro j R n hn
    rw [cancelShift R x (j+1) 0 0 (by omega),
      show (Expr.Var (j+1)).subst [x] = .Var j by simp [Expr.subst, Expr.replace, Expr.mapVars]]
    have eq : Meaning.pull (Γ := extend Γ T A) (Δ := Γ) (A.diag a) (n.pull A.proj) = n :=
      by cases n <;> rfl
    rw [eq]
    exact .var hn

theorem beta {u e x S} {B : GpdFam.{1,0} A.ext} {b : B.Section} {a : A.Section}
    (t : Denotes D Γ T (.Sort u) (.ty A))
    (body : Denotes D (extend Γ T A) e S (.tm B b))
    (arg : Denotes D Γ x T (.tm A a)) :
    let m := Meaning.tm (Γ := Γ) _ (A.app B (A.lam B b) a)
    Denotes D Γ (.App (.Lam T e) x) (S.subst [x]) m ∧
    Denotes D Γ (e.subst [x]) (S.subst [x]) m := by
  refine ⟨.app (.lam t body) arg, ?_⟩
  dsimp only
  rw [A.app_lam]
  exact denotes_subst body (diag_realizes arg)

theorem pair_beta {u S x y} {B : GpdFam.{1,0} A.ext}
    {a : A.Section} {b : (B.reindex (A.diag a)).Section}
    (t : Denotes D Γ (.Sigma T S) (.Sort u) (.ty (A.SigmaTy B)))
    (hx : Denotes D Γ x T (.tm A a)) (hy : Denotes D Γ y (S.subst [x]) (.tm _ b)) :
    let p := Expr.Pair (.Sigma T S) x y
    Denotes D Γ (.Fst p) T (.tm A a) ∧
    Denotes D Γ (.Snd p) (S.subst [.Fst p]) (.tm _ b) := by
  have h := Denotes.pair t hx hy
  exact ⟨.fst h, by simpa only [snd_pack] using Denotes.snd h⟩

private theorem freshDrop (M : Expr) : (M.shift 1 1).subst [.Var 0] = M := by
  suffices aux : ∀ d, (M.shift 1 (d+1)).subst [.Var 0] d = M from aux 0
  intro d
  unfold Expr.subst Expr.replace Expr.shift
  induction M generalizing d <;> simp only [Expr.mapVars, *] <;> try rfl
  case Var i =>
    rcases Nat.lt_trichotomy i d with h|h|h
    · simp [show i < d+1 by omega, Expr.mapVars,h]
    · subst i; simp [Expr.mapVars]
    · simp [show ¬i < d+1 by omega, Expr.mapVars, show ¬i+1 < d by omega,
        show i+1-d ≠ 0 by omega]

theorem fresh_app {S f} {B : GpdFam.{1,0} A.ext} {g : (A.PiTy B).Section}
    (hf : Denotes D Γ f (.Pi T S) (.tm _ g)) :
    Denotes D (extend Γ T A) (fresh f) S (.tm B (A.unlam B g)) := by
  have h := weaken (T := T) (A := A) hf
  have eq := A.lam_subst B (A.unlam B g) A.proj
  rw [lam_eta] at eq
  simp only [Meaning.pull] at h
  rw [moveTm (Pi_subst A B A.proj) eq] at h
  have k := Denotes.app (T := T.shift 1 0) (S := S.shift 1 1) h (.var .here)
  rw [freshDrop, app_lam] at k
  exact k

theorem eta {u S f} {B : GpdFam.{1,0} A.ext} {g : (A.PiTy B).Section}
    (ht : Denotes D Γ T (.Sort u) (.ty A))
    (hf : Denotes D Γ f (.Pi T S) (.tm _ g)) :
    Denotes D Γ (.Lam T (fresh f)) (.Pi T S) (.tm _ g) := by
  simpa only [lam_eta] using Denotes.lam ht (fresh_app hf)

theorem pi_eta {S f g} {B : GpdFam.{1,0} A.ext} {s t : (A.PiTy B).Section}
    (hf : Denotes D Γ f (.Pi T S) (.tm _ s)) (hg : Denotes D Γ g (.Pi T S) (.tm _ t))
    (e : A.unlam B s = A.unlam B t) :
    Denotes D Γ f (.Pi T S) (.tm _ t) ∧ Denotes D Γ g (.Pi T S) (.tm _ s) := by
  have eq : s = t := (A.lam_eta B s).symm.trans ((congrArg (A.lam B) e).trans (A.lam_eta B t))
  subst t
  exact ⟨hf,hg⟩

theorem sigma_eta {S p q} {B : GpdFam.{1,0} A.ext} {s t : (A.SigmaTy B).Section}
    (hp : Denotes D Γ p (.Sigma T S) (.tm _ s)) (hq : Denotes D Γ q (.Sigma T S) (.tm _ t))
    (e : A.fst B s = A.fst B t) (d : HEq (A.snd B s) (A.snd B t)) :
    Denotes D Γ p (.Sigma T S) (.tm _ t) ∧ Denotes D Γ q (.Sigma T S) (.tm _ s) := by
  have aux {a b : A.Section} {r : (B.reindex (A.diag a)).Section}
      {v : (B.reindex (A.diag b)).Section} (h : a = b) (k : HEq r v) :
      A.pack B a r = A.pack B b v := by cases h; cases k; rfl
  have eq : s = t := (A.pack_eta B s).symm.trans ((aux e d).trans (A.pack_eta B t))
  subst t
  exact ⟨hp,hq⟩

def jBinder (T x : Expr) := Expr.Id (T.shift 1 0) (x.shift 1 0) (.Var 0)

abbrev telescope (Γ : Scope) (T x : Expr) (A : Small Γ) (a : A.Section) :=
  extend (extend Γ T A) (jBinder T x) (A.Id a)

def motive (T x M : Expr) := Expr.Lam T (.Lam (jBinder T x) M)
def specialize (M y p : Expr) := (M.subst [y] 1).subst [p]

section
variable {x y p M : Expr} {u v : Level} {a b : A.Section}
  {r : (pathTy A a b).Section} {C : GpdFam.{1,0} (A.Id a).ext}

abbrev point (A : Small Γ) (a b : A.Section) (r : (pathTy A a b).Section) :=
  (A.Id a).pair (A.diag b) r

private theorem binderAt (T x y : Expr) :
    (jBinder T x).subst [y] = .Id T x y := by
  change Expr.Id ((T.shift 1 0).subst [y]) ((x.shift 1 0).subst [y]) (y.shift 0 0) = _
  rw [cancelShift T y 0 0 0 (by omega), cancelShift x y 0 0 0 (by omega)]
  simp only [Expr.shift_zero]

private theorem firstArg (hm : Denotes D (telescope Γ T x A a) M (.Sort v) (.ty C))
    (hy : Denotes D Γ y T (.tm A b)) :
    Denotes D (extend Γ (.Id T x y) (pathTy A a b)) (M.subst [y] 1) (.Sort v)
      (.ty (C.reindex ((A.Id a).lift (A.diag b)))) := by
  have h := transfer (Δ := extend Γ ((jBinder T x).subst [y]) (pathTy A a b)) (F := (A.Id a).lift (A.diag b)) hm (l := [y]) (u := 0) (c := 1) (fun _ _ _ _ _ _ _ h => weaken h)
    (under (Γ := extend Γ T A) (Δ := Γ) (l := [y]) (u := 0) (T := jBinder T x) (A := A.Id a) (F := A.diag b) (c := 0)
      (fun _ _ _ _ _ _ _ h => weaken h) (diag_realizes hy))
  rw [binderAt] at h
  exact h

theorem j_specialize (hm : Denotes D (telescope Γ T x A a) M (.Sort v) (.ty C))
    (hy : Denotes D Γ y T (.tm A b)) (hp : Denotes D Γ p (.Id T x y) (.tm _ r)) :
    Denotes D Γ (specialize M y p) (.Sort v) (.ty (C.reindex (point A a b r))) :=
  denotes_subst (firstArg hm hy) (diag_realizes hp)

private theorem jConvRaw (ht : Denotes D Γ T (.Sort u) (.ty A))
    (hx : Denotes D Γ x T (.tm A a)) (hm : Denotes D (telescope Γ T x A a) M (.Sort v) (.ty C))
    (hy : Denotes D Γ y T (.tm A b)) (hp : HasType D Γ.raw p (.Id T x y))
    (hr : HasType D Γ.raw (specialize M y p) (.Sort v)) :
    Conv D Γ.raw (.Sort v) (specialize M y p) (.App (.App (motive T x M) y) p) := by
  have hi := typed (Denotes.id ht hx hy)
  have hl := HasType.direct (Direct.lam hi (typed (firstArg hm hy)))
  have mid : HasType D Γ.raw (.App ((Expr.Lam (jBinder T x) M).subst [y]) p) (.Sort v) := by
    change HasType _ _ (.App (.Lam ((jBinder T x).subst [y]) (M.subst [y] 1)) p) _
    rw [binderAt]
    exact .direct (.app hl hp)
  have it : HasType D (T :: Γ.raw) (jBinder T x) (.Sort u) :=
    typed (Denotes.id (weaken (T := T) (A := A) ht) (weaken hx) (.var .here))
  have f := HasType.direct (Direct.lam (typed ht) (.direct (.lam it (typed hm))))
  have g : HasType D Γ.raw (.App (motive T x M) y) (.Pi (.Id T x y) (.Sort v)) := by
    rw [← binderAt]
    exact .direct (.app f (typed hy))
  exact .back hr (.compute .beta)
    (.back mid (.compute (.appFn .beta)) (.nil (.direct (.app g hp))))

private theorem jConv (ht : Denotes D Γ T (.Sort u) (.ty A))
    (hx : Denotes D Γ x T (.tm A a)) (hm : Denotes D (telescope Γ T x A a) M (.Sort v) (.ty C))
    (hy : Denotes D Γ y T (.tm A b)) (hp : Denotes D Γ p (.Id T x y) (.tm _ r)) :
    Conv D Γ.raw (.Sort v) (specialize M y p) (.App (.App (motive T x M) y) p) :=
  jConvRaw ht hx hm hy (typed hp) (typed (j_specialize hm hy hp))

/-- Interpretation at the actual endpoint and path, after depJ over the telescope. -/
def runJ (C : GpdFam.{1,0} (A.Id a).ext) (c : (C.reindex (A.introId a)).Section)
    (b : A.Section) (r : (pathTy A a b).Section) : (C.reindex (point A a b r)).Section :=
  (A.depJ a C c).reindex (point A a b r)

variable {z : Expr} {c : (C.reindex (A.introId a)).Section}

theorem j_sound (ht : Denotes D Γ T (.Sort u) (.ty A))
    (hx : Denotes D Γ x T (.tm A a)) (hm : Denotes D (telescope Γ T x A a) M (.Sort v) (.ty C))
    (hz : Denotes D Γ z (specialize M x (.Refl T x)) (.tm _ c))
    (hy : Denotes D Γ y T (.tm A b)) (hp : Denotes D Γ p (.Id T x y) (.tm _ r)) :
    let m := motive T x M
    let R := Expr.App (.App m y) p
    HasType D Γ.raw (.J m z p) R ∧ Conv D Γ.raw (.Sort v) (specialize M y p) R ∧
    Denotes D Γ (specialize M y p) (.Sort v) (.ty (C.reindex (point A a b r))) ∧
    Nonempty (C.reindex (point A a b r)).Section := by
  have it : HasType D (T :: Γ.raw) (jBinder T x) (.Sort u) :=
    typed (Denotes.id (weaken (T := T) (A := A) ht) (weaken hx) (.var .here))
  have f := HasType.direct (Direct.lam (typed ht) (.direct (.lam it (typed hm))))
  exact ⟨.direct (.j (typed hp) .intro (.direct (.freshApp (.direct (.freshApp f))))
    (.change (direct hz) (jConv ht hx hm hx (.refl ht hx)))),
    jConv ht hx hm hy hp, j_specialize hm hy hp, ⟨runJ C c b r⟩⟩

theorem j_beta (ht : Denotes D Γ T (.Sort u) (.ty A))
    (hx : Denotes D Γ x T (.tm A a)) (hm : Denotes D (telescope Γ T x A a) M (.Sort v) (.ty C))
    (hz : Denotes D Γ z (specialize M x (.Refl T x)) (.tm _ c)) :
    HasType D Γ.raw (.J (motive T x M) z (.Refl T x))
      (.App (.App (motive T x M) x) (.Refl T x)) ∧
    Step D (.J (motive T x M) z (.Refl T x)) z ∧
    Denotes D Γ z (specialize M x (.Refl T x)) (.tm _ (runJ C c a (A.refl a))) := by
  unfold runJ point
  refine ⟨(j_sound ht hx hm hz hx (.refl ht hx)).1, .j, ?_⟩
  rw [show (A.Id a).pair (A.diag a) (A.refl a) = A.introId a from rfl, depJ_refl]
  exact hz

private theorem binderSubst (T x : Expr) (args : List Expr) :
    (jBinder T x).subst args 1 = jBinder (T.subst args) (x.subst args) := by
  change Expr.Id ((T.shift 1 0).replace args 0 (0+1)) ((x.shift 1 0).replace args 0 (0+1))
    ((Expr.Var 0).subst args 1) = _
  rw [pushOne, pushOne]
  rfl

theorem j_motive_subst (hm : Denotes D (telescope Γ T x A a) M (.Sort v) (.ty C))
    {args F} (ρ : Realizes D Γ Δ F args) :
    Denotes D (telescope Δ (T.subst args) (x.subst args) (A.reindex F) (a.reindex F))
      (M.subst args 2) (.Sort v) (.ty (C.reindex (A.liftId a F))) := by
  unfold telescope
  rw [← binderSubst]
  have w : args ≠ [] → Weak D := fun _ _ _ _ _ _ _ h => weaken h
  have firstLift : Images D (extend Γ T A) (extend Δ (T.subst args) (A.reindex F))
      (A.lift F) args 0 1 := under w ρ
  exact transfer hm w (under (Γ := extend Γ T A)
    (Δ := extend Δ (T.subst args) (A.reindex F)) (T := jBinder T x) (A := A.Id a)
    (F := A.lift F) (l := args) (u := 0) (c := 1) w firstLift)

theorem j_subst {args : List Expr} (F : Δ.ctx ⥤ Γ.ctx) :
    (Expr.J (motive T x M) z p).subst args =
      .J (motive (T.subst args) (x.subst args) (M.subst args 2)) (z.subst args) (p.subst args) ∧
    (runJ C c b r).reindex F =
      runJ (Γ := Δ) (A := A.reindex F) (a := a.reindex F)
        (C.reindex (A.liftId a F)) (c.reindex F) (b.reindex F) (r.reindex F) := by
  constructor
  · change Expr.J (.Lam _ (.Lam ((jBinder T x).subst args 1) _)) _ _ = _
    rw [binderSubst]
    rfl
  · exact congrArg (fun s => s.reindex (point (Γ := Δ) (A.reindex F)
      (a.reindex F) (b.reindex F) (r.reindex F))) (A.depJ_subst a C c F)
end

section
variable {M z s n : Expr} {v : Level}
  {C : GpdFam.{1,0} (natTy Γ.ctx).ext}

abbrev natScope (Γ : Scope) := extend Γ .Nat (natTy Γ.ctx)
abbrev stepScope (Γ : Scope) (M : Expr) (C : GpdFam.{1,0} (natTy Γ.ctx).ext) :=
  extend (natScope Γ) M C

def stepResult (M : Expr) := (M.shift 2 1).subst [.Succ (.Var 1)]
def stepTerm (M s : Expr) := Expr.Lam .Nat (.Lam M s)

private theorem raised (hm : Denotes D (natScope Γ) M (.Sort v) (.ty C)) (E : Expr) :
    let F := C.proj.comp (natTy Γ.ctx).proj
    Denotes D (natScope (stepScope Γ E C)) (M.shift 2 1) (.Sort v)
      (.ty (C.reindex ((natTy Γ.ctx).lift F))) := by
  intro F
  have ρ : Images D Γ (stepScope Γ E C) F [] 2 0 := by
    intro i S m h
    have k := weaken (T := E) (A := C)
      (shiftSlot (D := D) (T := .Nat) (A := natTy Γ.ctx) h)
    rw [emptyReplace, emptyReplace]
    rw [← shifts (.Var i) 1 0 0 (by omega), ← shifts (S.shift (i+1) 0) 1 0 0 (by omega)]
    cases m <;> exact k
  rw [← emptyReplace]
  exact transfer hm (fun g => False.elim (g rfl))
    (under (Γ := Γ) (Δ := stepScope Γ E C) (T := .Nat) (A := natTy Γ.ctx)
      (F := F) (l := []) (u := 2) (c := 0) (fun g => False.elim (g rfl)) ρ)

theorem nat_step_type (hm : Denotes D (natScope Γ) M (.Sort v) (.ty C)) :
    Denotes D (stepScope Γ M C) (stepResult M) (.Sort v) (.ty (StepTy C)) :=
  denotes_subst (raised hm M) (diag_realizes (.succ (.var (.there .here))))

private theorem stepApp (hm : Denotes D (natScope Γ) M (.Sort v) (.ty C)) (E : Expr) :
    HasType D (E :: .Nat :: Γ.raw) (.App ((Expr.Lam .Nat M).shift 2 0) (.Succ (.Var 1))) (.Sort v) :=
  .direct (.app (.direct (.lam (.direct .nat) (typed (raised hm E))))
    (.direct (.succ (.direct (.var (A := .Nat) rfl)))))

private theorem stepConv (hm : Denotes D (natScope Γ) M (.Sort v) (.ty C)) :
    Conv D Γ.raw (.Sort (Level.zero.max (v.max v)))
      (.Pi .Nat (.Pi M (stepResult M))) (natStep (.Lam .Nat M)) := by
  have hf : HasType D (.Nat :: Γ.raw) (fresh (.Lam .Nat M)) (.Sort v) :=
    .direct (.freshApp (.direct (.lam (.direct .nat) (typed hm))))
  have h₁ := typed (nat_step_type hm)
  have h₂ := stepApp hm (fresh (.Lam .Nat M))
  have he : Step D (fresh (.Lam .Nat M)) M := by
    have h : Step D (fresh (.Lam .Nat M)) ((M.shift 1 1).subst [.Var 0]) := .beta
    rwa [freshDrop] at h
  have inner : Conv D (.Nat :: Γ.raw) (.Sort (v.max v)) (.Pi M (stepResult M))
      (.Pi (fresh (.Lam .Nat M)) (.App ((Expr.Lam .Nat M).shift 2 0) (.Succ (.Var 1)))) :=
    .link (.direct (.pi (typed hm) h₁))
      (.pi (.back (typed hm) (.compute he) (.nil hf))
        (.back h₁ (.compute .beta) (.nil (stepApp hm M))))
      (.nil (.direct (.pi hf h₂)))
  exact .link (.direct (.pi (.direct .nat) (.direct (.pi (typed hm) h₁))))
    (.pi (.nil (.direct .nat)) inner) (.nil (.direct (.pi (.direct .nat) (.direct (.pi hf h₂)))))

variable {b : (atNat C (lit Γ.ctx 0)).Section} {t : (StepTy C).Section}
  {k : (natTy Γ.ctx).Section}

theorem nat_sound (hm : Denotes D (natScope Γ) M (.Sort v) (.ty C))
    (hz : Denotes D Γ z (M.subst [.Zero]) (.tm _ b))
    (hs : Denotes D (stepScope Γ M C) s (stepResult M) (.tm _ t))
    (hn : Denotes D Γ n .Nat (.tm _ k)) :
    let m := Expr.Lam .Nat M
    HasType D Γ.raw (.ElimNat m z (stepTerm M s) n) (.App m n) ∧
    Conv D Γ.raw (.Sort v) (.App m n) (M.subst [n]) ∧
    Denotes D Γ (M.subst [n]) (.Sort v) (.ty (atNat C k)) ∧ Nonempty (atNat C k).Section := by
  have f := HasType.direct (Direct.lam (.direct .nat) (typed hm))
  have h := denotes_subst hm (diag_realizes hn)
  exact ⟨.direct (.elimNat (.direct (.freshApp f))
    (.change (direct hz) (.back (typed (denotes_subst hm (diag_realizes .zero))) (.compute .beta)
      (.nil (.direct (.app f (.direct .zero))))))
    (.change (.lam (.direct .nat) (.direct (.lam (typed hm) (typed hs)))) (stepConv hm))
    (typed hn)), .link (.direct (.app f (typed hn))) (.compute .beta) (.nil (typed h)), h,
    ⟨elimNat C b t k⟩⟩

theorem nat_zero (hm : Denotes D (natScope Γ) M (.Sort v) (.ty C))
    (hs : Denotes D (stepScope Γ M C) s (stepResult M) (.tm _ t))
    (hz : Denotes D Γ z (M.subst [.Zero]) (.tm _ b)) :
    let m := Expr.Lam .Nat M
    HasType D Γ.raw (.ElimNat m z (stepTerm M s) .Zero) (.App m .Zero) ∧
    HasType D Γ.raw (.ElimNat m z (stepTerm M s) (.NatLit 0)) (.App m (.NatLit 0)) ∧
    Step D (.ElimNat m z (stepTerm M s) .Zero) z ∧
    Step D (.ElimNat m z (stepTerm M s) (.NatLit 0)) z ∧
    Denotes D Γ z (M.subst [.Zero]) (.tm _ (elimNat C b t (lit Γ.ctx 0))) :=
  ⟨(nat_sound hm hz hs .zero).1, (nat_sound hm hz hs .lit).1, .zero, .litZero, hz⟩

/-- Interpret both beta contractions of the step applied to n and a
representative of the recursive value, retaining the resulting section. -/
theorem nat_succ (hm : Denotes D (natScope Γ) M (.Sort v) (.ty C))
    (hn : Denotes D Γ n .Nat (.tm _ k))
    (hs : Denotes D (stepScope Γ M C) s (stepResult M) (.tm _ t))
    (hz : Denotes D Γ z (M.subst [.Zero]) (.tm _ b)) :
    let recursor := Expr.ElimNat (.Lam .Nat M) z (stepTerm M s)
    HasType D Γ.raw (recursor (.Succ n)) (.App (.Lam .Nat M) (.Succ n)) ∧
    Step D (recursor (.Succ n)) (.App (.App (stepTerm M s) n) (recursor n)) ∧
    elimNat C b t (succ k) = stepAt C t k (elimNat C b t k) ∧
    ∀ i, Denotes D Γ i (M.subst [n]) (.tm _ (elimNat C b t k)) →
      Denotes D Γ (specialize s n i) (specialize (stepResult M) n i)
        (.tm _ (elimNat C b t (succ k))) := by
  refine ⟨(nat_sound hm hz hs (.succ hn)).1, .succ, elimNat_succ C b t k, ?_⟩
  intro i hi
  have h := transfer (Δ := extend Γ (M.subst [n]) (atNat C k))
    (F := C.lift ((natTy Γ.ctx).diag k)) hs (l := [n]) (u := 0) (c := 1)
    (fun _ _ _ _ _ _ _ h => weaken h)
    (under (Γ := natScope Γ) (Δ := Γ) (l := [n]) (u := 0) (T := M) (A := C)
      (F := (natTy Γ.ctx).diag k) (c := 0)
      (fun _ _ _ _ _ _ _ h => weaken h) (diag_realizes hn))
  rw [elimNat_succ]
  exact denotes_subst h (diag_realizes hi)

theorem nat_lit_succ (j : Nat) (hm : Denotes D (natScope Γ) M (.Sort v) (.ty C))
    (hs : Denotes D (stepScope Γ M C) s (stepResult M) (.tm _ t))
    (hz : Denotes D Γ z (M.subst [.Zero]) (.tm _ b)) :
    let recursor := Expr.ElimNat (.Lam .Nat M) z (stepTerm M s)
    HasType D Γ.raw (recursor (.NatLit (j+1))) (.App (.Lam .Nat M) (.NatLit (j+1))) ∧
    Step D (recursor (.NatLit (j+1))) (.App (.App (stepTerm M s) (.NatLit j)) (recursor (.NatLit j))) ∧
    elimNat C b t (lit Γ.ctx (j+1)) = stepAt C t (lit Γ.ctx j) (elimNat C b t (lit Γ.ctx j)) :=
  ⟨(nat_sound hm hz hs .lit).1, .litSucc, elimNat_succ C b t (lit Γ.ctx j)⟩

end

theorem empty_sound {M e v} {C : GpdFam.{1,0} (emptyTy Γ.ctx).ext}
    {a : (emptyTy Γ.ctx).Section} (hu : Valid D .zero)
    (hm : Denotes D (extend Γ (.Empty .zero) (emptyTy Γ.ctx)) M (.Sort v) (.ty C))
    (he : Denotes D Γ e (.Empty .zero) (.tm _ a)) :
    let m := Expr.Lam (.Empty .zero) M
    HasType D Γ.raw (.ElimEmpty m e) (.App m e) ∧
    Conv D Γ.raw (.Sort v) (.App m e) (M.subst [e]) ∧
    Denotes D Γ (M.subst [e]) (.Sort v) (.ty (C.reindex ((emptyTy Γ.ctx).diag a))) ∧
    Nonempty (C.reindex ((emptyTy Γ.ctx).diag a)).Section := by
  have f := HasType.direct (Direct.lam (.direct (.empty hu)) (typed hm))
  have h := denotes_subst hm (diag_realizes he)
  exact ⟨.direct (.elimEmpty (typed he) (.direct (.freshApp f))),
    .link (.direct (.app f (typed he))) (.compute .beta) (.nil (typed h)), h, ⟨absurd C a⟩⟩

end K1.Gpd.Interp

namespace K1.Gpd.Interp
open GpdFam
namespace Core
namespace Dependent

/-- Typed computations on endpoints. Both expressions and sections may change. -/
inductive Endpoint (D : Signature) (Γ : Scope) :
    (T : Expr) → (A : Small Γ) → Expr → A.Section → Expr → A.Section → Prop where
  | same : Denotes D Γ x T (.tm A a) → Endpoint D Γ T A x a x a
  | zero : Endpoint D Γ .Nat (natTy Γ.ctx) (.NatLit 0) (lit Γ.ctx 0) .Zero (lit Γ.ctx 0)
  | litSucc : Endpoint D Γ .Nat (natTy Γ.ctx) (.NatLit (n+1)) (lit Γ.ctx (n+1))
      (.Succ (.NatLit n)) (succ (lit Γ.ctx n))
  | beta {A : Small Γ} {B : GpdFam.{1,0} A.ext} {b : B.Section} {a : A.Section} :
      Denotes D Γ T (.Sort u) (.ty A) → Denotes D (extend Γ T A) e S (.tm B b) →
      Denotes D Γ x T (.tm A a) →
      Endpoint D Γ (S.subst [x]) (B.reindex (A.diag a))
        (.App (.Lam T e) x) (A.app B (A.lam B b) a) (e.subst [x]) (b.reindex (A.diag a))
  | sym : Endpoint D Γ T A x a y b → Endpoint D Γ T A y b x a
  | chain : Endpoint D Γ T A x a y b → Endpoint D Γ T A y b z c → Endpoint D Γ T A x a z c

section
variable {Γ : Scope} {D : Signature} {T S : Expr} {A B : Small Γ}
theorem endpoint_sound {x y a b} (h : Endpoint D Γ T A x a y b) :
    Conv D Γ.raw T x y ∧ a = b := by
  induction h with
  | same d => exact ⟨.nil (typed d), rfl⟩
  | zero => exact ⟨.link (.direct .natLit) .litZero (.nil (.direct .zero)), rfl⟩
  | litSucc => exact ⟨.link (.direct .natLit) .litSucc
      (.nil (.direct (.succ (.direct .natLit)))), rfl⟩
  | beta t e x =>
    obtain ⟨l,r⟩ := Interp.beta t e x
    exact ⟨.link (typed l) (.compute .beta) (.nil (typed r)), GpdFam.app_lam ..⟩
  | sym _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | chain _ _ l r => exact ⟨l.1.trans r.1, l.2.trans r.2⟩

end
/-- Type conversion generated by beta and congruence, closed under finite zigzags. -/
inductive Change (D : Signature) : (Γ : Scope) → Expr → Small Γ → Expr → Small Γ → Prop where
  | same : Denotes D Γ T (.Sort .zero) (.ty A) → Change D Γ T A T A
  | beta {Γ : Scope} {A : Small Γ} {B : GpdFam.{1,0} A.ext} {a : A.Section} :
      Denotes D Γ T (.Sort .zero) (.ty A) →
      Denotes D (extend Γ T A) S (.Sort .zero) (.ty B) → Denotes D Γ x T (.tm A a) →
      Change D Γ (.App (.Lam T S) x) (B.reindex (A.diag a))
        (S.subst [x]) (B.reindex (A.diag a))
  | id : Denotes D Γ T (.Sort .zero) (.ty A) →
      Endpoint D Γ T A x a z c → Endpoint D Γ T A y b w d →
      Change D Γ (.Id T x y) (pathTy A a b) (.Id T z w) (pathTy A c d)
  | pi : Denotes D Γ T (.Sort .zero) (.ty A) → Change D (extend Γ T A) S B U C →
      Change D Γ (.Pi T S) (A.PiTy B) (.Pi T U) (A.PiTy C)
  | sigma : Denotes D Γ T (.Sort .zero) (.ty A) → Change D (extend Γ T A) S B U C →
      Change D Γ (.Sigma T S) (A.SigmaTy B) (.Sigma T U) (A.SigmaTy C)
  | sym : Change D Γ T A S B → Change D Γ S B T A
  | chain : Change D Γ T A S B → Change D Γ S B U C → Change D Γ T A U C

variable {Γ : Scope} {D : Signature} {T S : Expr} {A B : Small Γ}
theorem change_sound (h : Change D Γ T A S B) :
    Conv D Γ.raw (.Sort .zero) T S ∧ A = B := by
  induction h with
  | same d => exact ⟨.nil (typed d), rfl⟩
  | beta t s x =>
    exact ⟨.link (.direct (.app (.direct (.lam (typed t) (typed s))) (typed x)))
      (.compute .beta) (.nil (typed (denotes_subst s (diag_realizes x)))), rfl⟩
  | id t x y =>
    obtain ⟨p,hp⟩ := endpoint_sound x
    obtain ⟨q,hq⟩ := endpoint_sound y
    exact ⟨.link (.direct (.id (typed t) p.left q.left)) (.id (.nil (typed t)) p q)
      (.nil (.direct (.id (typed t) p.right q.right))), by rw [hp,hq]⟩
  | pi t _ ih =>
    rw [← Level.max_zero_zero]
    exact ⟨.link (.direct (.pi (typed t) ih.1.left)) (.pi (.nil (typed t)) ih.1)
      (.nil (.direct (.pi (typed t) ih.1.right))), congrArg _ ih.2⟩
  | sigma t _ ih =>
    rw [← Level.max_zero_zero]
    exact ⟨.link (.direct (.sigma (typed t) ih.1.left)) (.sigma (.nil (typed t)) ih.1)
      (.nil (.direct (.sigma (typed t) ih.1.right))), congrArg _ ih.2⟩
  | sym _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | chain _ _ l r => exact ⟨l.1.trans r.1, l.2.trans r.2⟩

def move (h : Change D Γ T A S B) (a : A.Section) : B.Section :=
  (change_sound h).2 ▸ a

theorem move_coherent (h : Change D Γ T A S B) (a : A.Section) :
    HEq (move h a) a := by
  unfold move
  generalize (change_sound h).2 = e
  cases e
  rfl

end Dependent
open Dependent

/-- Recursive extension of the simple core. Semantic indices record the
chosen fibre and section at every node. Motive conversions are raw K1 paths. -/
inductive Full (D : Signature) : (Γ : Scope) → Expr → Expr → Meaning Γ → Prop where
  | var : Slot Γ i S m → Full D Γ (.Var i) (S.shift (i+1) 0) m
  | sort : Valid D .zero → Full D Γ (.Sort .zero) (.Sort Level.zero.succ) (.sort (sortFam Γ))
  | unit : Valid D .zero → Full D Γ (.Unit .zero) (.Sort .zero) (.ty (unitTy Γ.ctx))
  | empty : Valid D .zero → Full D Γ (.Empty .zero) (.Sort .zero) (.ty (emptyTy Γ.ctx))
  | triv : Valid D .zero → Full D Γ (.Triv .zero) (.Unit .zero) (.tm _ (triv Γ.ctx))
  | nat : Full D Γ .Nat (.Sort .zero) (.ty (natTy Γ.ctx))
  | zero : Full D Γ .Zero .Nat (.tm _ (lit Γ.ctx 0))
  | lit : Full D Γ (.NatLit k) .Nat (.tm _ (lit Γ.ctx k))
  | succ : Full D Γ n .Nat (.tm (natTy Γ.ctx) t) →
      Full D Γ (.Succ n) .Nat (.tm _ (succ t))
  | pi : Full D Γ T (.Sort u) (.ty A) →
      Full D (extend Γ T A) S (.Sort v) (.ty B) →
      Full D Γ (.Pi T S) (.Sort (u.max v)) (.ty (A.PiTy B))
  | sigma : Full D Γ T (.Sort u) (.ty A) →
      Full D (extend Γ T A) S (.Sort v) (.ty B) →
      Full D Γ (.Sigma T S) (.Sort (u.max v)) (.ty (A.SigmaTy B))
  | lam : Full D Γ T (.Sort u) (.ty A) →
      Full D (extend Γ T A) e S (.tm B b) →
      Full D Γ (.Lam T e) (.Pi T S) (.tm _ (A.lam B b))
  | app {Γ : Scope} {A : Small Γ} {B : GpdFam.{1,0} A.ext}
      {g : (A.PiTy B).Section} {a : A.Section} : Full D Γ f (.Pi T S) (.tm (A.PiTy B) g) → Full D Γ x T (.tm A a) →
      Full D Γ (.App f x) (S.subst [x]) (.tm _ (A.app B g a))
  | pair {Γ : Scope} {A : Small Γ} {B : GpdFam.{1,0} A.ext}
      {a : A.Section} {b : (B.reindex (A.diag a)).Section} : Full D Γ (.Sigma T S) (.Sort u) (.ty (A.SigmaTy B)) →
      Full D Γ x T (.tm A a) → Full D Γ y (S.subst [x]) (.tm (B.reindex (A.diag a)) b) →
      Full D Γ (.Pair (.Sigma T S) x y) (.Sigma T S) (.tm _ (A.pack B a b))
  | fst {Γ : Scope} {A : Small Γ} {B : GpdFam.{1,0} A.ext}
      {r : (A.SigmaTy B).Section} : Full D Γ p (.Sigma T S) (.tm (A.SigmaTy B) r) →
      Full D Γ (.Fst p) T (.tm A (A.fst B r))
  | snd {Γ : Scope} {A : Small Γ} {B : GpdFam.{1,0} A.ext}
      {r : (A.SigmaTy B).Section} : Full D Γ p (.Sigma T S) (.tm (A.SigmaTy B) r) →
      Full D Γ (.Snd p) (S.subst [.Fst p]) (.tm _ (A.snd B r))
  | id : Full D Γ T (.Sort u) (.ty A) → Full D Γ x T (.tm A a) →
      Full D Γ y T (.tm A b) → Full D Γ (.Id T x y) (.Sort u) (.ty (pathTy A a b))
  | refl : Full D Γ T (.Sort u) (.ty A) → Full D Γ x T (.tm A a) →
      Full D Γ (.Refl T x) (.Id T x x) (.tm _ (A.refl a))

  | change {Γ : Scope} {A B : Small Γ} {a : A.Section} (h : Change D Γ T A S B) :
      Full D Γ e T (.tm A a) → Full D Γ e S (.tm B (move h a))
  | elimEmpty {Γ : Scope} {C : GpdFam.{1,0} (emptyTy Γ.ctx).ext}
      {a : (emptyTy Γ.ctx).Section} :
      Valid D .zero →
      Full D (extend Γ (.Empty .zero) (emptyTy Γ.ctx)) M (.Sort v) (.ty C) →
      Conv D Γ.raw (.Sort .zero) (.App (.Lam (.Empty .zero) M) e) (M.subst [e]) →
      Full D Γ e (.Empty .zero) (.tm _ a) →
      Full D Γ (.ElimEmpty (.Lam (.Empty .zero) M) e) (M.subst [e])
        (.tm _ (GpdFam.absurd C a))
  | elimNat {Γ : Scope} {C : GpdFam.{1,0} (natTy Γ.ctx).ext}
      {b : (atNat C (lit Γ.ctx 0)).Section} {t : (StepTy C).Section}
      {k : (natTy Γ.ctx).Section} :
      Full D (natScope Γ) M (.Sort .zero) (.ty C) →
      Full D Γ z (M.subst [.Zero]) (.tm _ b) →
      Full D (stepScope Γ M C) s (stepResult M) (.tm _ t) →
      Full D Γ n .Nat (.tm _ k) →
      Conv D Γ.raw (.Sort .zero) (M.subst [.Zero]) (.App (.Lam .Nat M) .Zero) →
      Conv D Γ.raw (.Sort (Level.zero.max (.max .zero .zero)))
        (.Pi .Nat (.Pi M (stepResult M))) (natStep (.Lam .Nat M)) →
      Conv D Γ.raw (.Sort .zero) (.App (.Lam .Nat M) n) (M.subst [n]) →
      Full D Γ (.ElimNat (.Lam .Nat M) z (stepTerm M s) n) (M.subst [n])
        (.tm _ (GpdFam.elimNat C b t k))
  | j {Γ : Scope} {A : Small Γ} {a b : A.Section} {r : (pathTy A a b).Section}
      {C : GpdFam.{1,0} (A.Id a).ext} {c : (C.reindex (A.introId a)).Section} :
      Full D Γ T (.Sort u) (.ty A) → Full D Γ x T (.tm A a) →
      Full D (telescope Γ T x A a) M (.Sort .zero) (.ty C) →
      Full D Γ z (specialize M x (.Refl T x)) (.tm _ c) →
      Full D Γ y T (.tm A b) → Full D Γ p (.Id T x y) (.tm _ r) →
      HasType D (T :: Γ.raw) (jBinder T x) (.Sort u) →
      Conv D Γ.raw (.Sort .zero) (specialize M x (.Refl T x))
        (.App (.App (motive T x M) x) (.Refl T x)) →
      Conv D Γ.raw (.Sort .zero) (.App (.App (motive T x M) y) p) (specialize M y p) →
      Full D Γ (.J (motive T x M) z p) (specialize M y p)
        (.tm _ (runJ C c b r))


private inductive Checked (D : Signature) (G : Ctx) (e : Expr) : Expr → Prop where
  | direct : Direct D G e T → Checked D G e T
  | change : Direct D G e U → Conv D G (.Sort .zero) U T → Checked D G e T

variable {D : Signature} {Γ : Scope} {e T : Expr} {m : Meaning Γ}
private theorem Checked.raw {G} (h : Checked D G e T) : HasType D G e T := by
  cases h with
  | direct d => exact .direct d
  | change d c => exact .change d c

private theorem Checked.castTy {G S} (h : Checked D G e T) (k : Conv D G (.Sort .zero) T S) :
    Checked D G e S := by
  cases h with
  | direct d => exact .change d k
  | change d c => exact .change d (c.trans k)

private theorem checkFull (h : Full D Γ e T m) : Checked D Γ.raw e T := by
  induction h with
  | var h => exact .direct (.var (lookup h))
  | sort h => exact .direct (.sort h)
  | unit h => exact .direct (.unit h)
  | empty h => exact .direct (.empty h)
  | triv h => exact .direct (.triv h)
  | nat => exact .direct (.nat)
  | zero => exact .direct (.zero)
  | lit => exact .direct (.natLit)
  | succ _ ih => exact .direct (.succ ih.raw)
  | pi _ _ a b => exact .direct (.pi a.raw b.raw)
  | sigma _ _ a b => exact .direct (.sigma a.raw b.raw)
  | lam _ _ a b => exact .direct (.lam a.raw b.raw)
  | app _ _ f x => exact .direct (.app f.raw x.raw)
  | pair _ _ _ t x y => exact .direct (.pair t.raw (.nil t.raw) x.raw y.raw)
  | fst _ p => exact .direct (.fst p.raw)
  | snd _ p => exact .direct (.snd p.raw)
  | id _ _ _ t x y => exact .direct (.id t.raw x.raw y.raw)
  | refl _ _ t x => exact .direct (.refl t.raw x.raw)
  | change c _ ih => exact ih.castTy (change_sound c).1
  | elimEmpty v _ conv _ m e =>
    exact .change (.elimEmpty e.raw (.direct (.freshApp (.direct (.lam (.direct (.empty v)) m.raw))))) conv
  | elimNat _ _ _ _ cz cs cn m z s n =>
    exact .change (.elimNat (.direct (.freshApp (.direct (.lam (.direct .nat) m.raw))))
      (z.castTy cz).raw (.change (.lam (.direct .nat) (.direct (.lam m.raw s.raw))) cs) n.raw) cn
  | j _ _ _ _ _ _ it cz cp t _ m z _ p =>
    have f := HasType.direct (Direct.lam t.raw (.direct (.lam it m.raw)))
    exact .change (.j p.raw .intro (.direct (.freshApp (.direct (.freshApp f)))) (z.castTy cz).raw) cp

theorem Full.hasType (h : Full D Γ e T m) : HasType D Γ.raw e T := (checkFull h).raw

theorem Full.convert {A B : Small Γ} {a : A.Section} {S}
    (h : Full D Γ e T (.tm A a)) (c : Change D Γ T A S B) :
    ∃ b : B.Section, Full D Γ e S (.tm B b) ∧ HEq b a :=
  ⟨move c a, .change c h, move_coherent c a⟩

theorem Full.ofDenotes (h : Denotes D Γ e T m) : Full D Γ e T m := by
  induction h with
  | var h => exact .var h
  | sort h => exact .sort h
  | unit h => exact .unit h
  | empty h => exact .empty h
  | triv h => exact .triv h
  | nat => exact .nat
  | zero => exact .zero
  | lit => exact .lit
  | succ _ n => exact .succ n
  | pi _ _ a b => exact .pi a b
  | sigma _ _ a b => exact .sigma a b
  | lam _ _ a b => exact .lam a b
  | app _ _ a b => exact .app a b
  | pair _ _ _ t a b => exact .pair t a b
  | fst _ p => exact .fst p
  | snd _ p => exact .snd p
  | id _ _ _ t a b => exact .id t a b
  | refl _ _ t a => exact .refl t a

end Core

variable {Γ Δ : Scope} {D : Signature} {A : Small Γ} {T : Expr}

/-! A syntax-only judgement over an open signature of atomic types and terms.
Besides simple arrows and products, loopsAt and bundle bind a point
in its self-identity type. Extend supplies local variables. -/
namespace Core

inductive Ty (ι : Type) where
  | atom (i : ι)
  | nat
  | unit
  | empty
  | arr (a b : Ty ι)
  | prod (a b : Ty ι)
  | loopsAt (a : Ty ι)
  | bundle (a : Ty ι)

variable {ι : Type}

def selfId (T : Expr) := Expr.Id (T.shift 1 0) (.Var 0) (.Var 0)

abbrev selfFam (A : Small Γ) := pathTy (A.reindex A.proj) A.var A.var

def Ty.raw (X : ι → Expr) : Ty ι → Expr
  | .atom i => X i
  | .nat => .Nat
  | .unit => .Unit .zero
  | .empty => .Empty .zero
  | .arr a b => .Pi (a.raw X) ((b.raw X).shift 1 0)
  | .prod a b => .Sigma (a.raw X) ((b.raw X).shift 1 0)

  | .loopsAt a => .Pi (a.raw X) (selfId (a.raw X))
  | .bundle a => .Sigma (a.raw X) (selfId (a.raw X))

def Ty.den (V : ι → Small Γ) : Ty ι → Small Γ
  | .atom i => V i
  | .nat => natTy Γ.ctx
  | .unit => unitTy Γ.ctx
  | .empty => emptyTy Γ.ctx
  | .arr a b => (a.den V).PiTy ((b.den V).reindex (a.den V).proj)
  | .prod a b => (a.den V).SigmaTy ((b.den V).reindex (a.den V).proj)
  | .loopsAt a => (a.den V).PiTy (selfFam (a.den V))
  | .bundle a => (a.den V).SigmaTy (selfFam (a.den V))

inductive Extend (R : Expr → Ty ι → Prop) (a : Ty ι) : Expr → Ty ι → Prop where
  | here : Extend R a (.Var 0) a
  | there : R e b → Extend R a (e.shift 1 0) b

def liftRaw (X : ι → Expr) (i : ι) := (X i).shift 1 0

inductive Deriv : (ι → Expr) → (Expr → Ty ι → Prop) → Expr → Ty ι → Prop where
  | var : R e a → Deriv X R e a
  | lam : Deriv (liftRaw X) (Extend R a) e b → Deriv X R (.Lam (a.raw X) e) (.arr a b)
  | app : Deriv X R f (.arr a b) → Deriv X R x a → Deriv X R (.App f x) b
  | pair : Deriv X R x a → Deriv X R y b →
      Deriv X R (.Pair ((Ty.prod a b).raw X) x y) (.prod a b)
  | fst : Deriv X R p (.prod a b) → Deriv X R (.Fst p) a
  | snd : Deriv X R p (.prod a b) → Deriv X R (.Snd p) b
  | zero : Deriv X R .Zero .nat
  | lit : Deriv X R (.NatLit n) .nat
  | succ : Deriv X R e .nat → Deriv X R (.Succ e) .nat
  | triv : Deriv X R (.Triv .zero) .unit
  | reflexive (a : Ty ι) : Deriv X R
      (.Lam (a.raw X) (.Refl ((a.raw X).shift 1 0) (.Var 0))) (.loopsAt a)
  | packLoop : Deriv X R x a → Deriv X R f (.loopsAt a) →
      Deriv X R (.Pair ((Ty.bundle a).raw X) x (.App f x)) (.bundle a)
  | base : Deriv X R p (.bundle a) → Deriv X R (.Fst p) a
  | pathRec {X : ι → Expr} {R : Expr → Ty ι → Prop} {x : Expr} {a : Ty ι} {f z : Expr} {b : Ty ι} :
      R x a → Deriv X R f (.loopsAt a) → Deriv X R z b →
      Deriv X R (.J (motive (a.raw X) x ((b.raw X).shift 2 0)) z (.App f x)) b
  | escape (b : Ty ι) : Deriv X R e .empty →
      Deriv X R (.ElimEmpty (.Lam (.Empty .zero) ((b.raw X).shift 1 0)) e) b
  | iterate : Deriv X R z b →
      Deriv (liftRaw (liftRaw X)) (Extend (Extend R .nat) b) s b →
      Deriv X R n .nat →
      Deriv X R (.ElimNat (.Lam .Nat ((b.raw X).shift 1 0)) z
        (stepTerm ((b.raw X).shift 1 0) s) n) b

variable {X : ι → Expr} {R : Expr → Ty ι → Prop} {V : ι → Small Γ}

structure Model (D : Signature) (Γ : Scope) (X : ι → Expr)
    (R : Expr → Ty ι → Prop) (V : ι → Small Γ) : Prop where
  valid : Valid D .zero
  atom : ∀ i, Denotes D Γ (X i) (.Sort .zero) (.ty (V i))
  term : ∀ {e a}, R e a → ∃ s : (Ty.den V a).Section, Denotes D Γ e (a.raw X) (.tm _ s)

private theorem rawLift (X : ι → Expr) (a : Ty ι) :
    a.raw (liftRaw X) = (a.raw X).shift 1 0 := by
  induction a with
  | loopsAt a ha | bundle a ha =>
    simp only [Ty.raw, ha, selfId]
    have e : ((a.raw X).shift 1 0).shift 1 0 = ((a.raw X).shift 1 0).shift 1 1 :=
      (shifts _ 1 0 0 (by omega)).trans (shifts _ 1 1 0 (by omega)).symm
    rw [e]
    rfl
  | arr a b ha hb | prod a b ha hb =>
    simp only [Ty.raw, ha, hb]
    have e : ((b.raw X).shift 1 0).shift 1 0 = ((b.raw X).shift 1 0).shift 1 1 :=
      (shifts _ 1 0 0 (by omega)).trans (shifts _ 1 1 0 (by omega)).symm
    rw [e]
    rfl
  | _ => rfl

private theorem denLift (V : ι → Small Γ) (a : Ty ι) (F : Δ.ctx ⥤ Γ.ctx) :
    a.den (Γ := Δ) (fun i => (V i).reindex F) = (a.den V).reindex F := by
  induction a with
  | loopsAt a ha => rw [Ty.den, Ty.den, ha, Pi_subst]; rfl
  | bundle a ha => rw [Ty.den, Ty.den, ha, Sigma_subst]; rfl
  | arr a b ha hb => rw [Ty.den, Ty.den, ha, hb, Pi_subst]; rfl
  | prod a b ha hb => rw [Ty.den, Ty.den, ha, hb, Sigma_subst]; rfl
  | _ => rfl

def Ty.level : Ty ι → Level
  | .arr a b | .prod a b => a.level.max b.level
  | .loopsAt a | .bundle a => a.level.max a.level
  | _ => .zero

theorem formation (h : Model D Γ X R V) (a : Ty ι) :
    Denotes D Γ (a.raw X) (.Sort a.level) (.ty (a.den V)) := by
  induction a with
  | loopsAt a ha => exact .pi ha (.id (weaken ha) (.var .here) (.var .here))
  | bundle a ha => exact .sigma ha (.id (weaken ha) (.var .here) (.var .here))
  | atom i => exact h.atom i
  | nat => exact .nat
  | unit => exact .unit h.valid
  | empty => exact .empty h.valid
  | arr a b ha hb => exact Denotes.pi ha (weaken (A := a.den V) (T := a.raw X) hb)
  | prod a b ha hb => exact Denotes.sigma ha (weaken (A := a.den V) (T := a.raw X) hb)

private theorem snoc (h : Model D Γ X R V) (a : Ty ι) :
    Model D (extend Γ (a.raw X) (a.den V)) (liftRaw X) (Extend R a)
      (fun i => (V i).reindex (a.den V).proj) := by
  refine ⟨h.valid, fun i => weaken (h.atom i), ?_⟩
  intro e b r
  rw [rawLift, denLift]
  cases r with
  | here => exact ⟨_, .var .here⟩
  | there d =>
    obtain ⟨s,hs⟩ := h.term d
    exact ⟨_, weaken hs⟩

private theorem dropArg (S x : Expr) : (S.shift 1 0).subst [x] = S := by
  rw [cancelShift S x 0 0 0 (by omega), Expr.shift_zero]

private theorem smallLevel (a : Ty ι) : a.level = .zero := by
  induction a <;> simp only [Ty.level, *, Level.max_zero_zero]

private theorem smallFormation (h : Model D Γ X R V) (a : Ty ι) :
    Denotes D Γ (a.raw X) (.Sort .zero) (.ty (a.den V)) := by
  have t := formation h a
  rwa [smallLevel] at t

private theorem constantStep (S : Expr) :
    stepResult (S.shift 1 0) = (S.shift 1 0).shift 1 0 := by
  unfold stepResult
  rw [← shifts _ 1 0 1 (by omega), shifts S 1 1 0 (by omega),
    shifts S 2 1 0 (by omega), cancelShift S _ 2 0 0 (by omega), shifts S 1 0 0 (by omega)]

private theorem constBeta {B : Small Γ} {S x}
    (ht : HasType D Γ.raw T (.Sort .zero)) (hb : Denotes D Γ S (.Sort .zero) (.ty B))
    (hx : HasType D Γ.raw x T) (A : Small Γ) :
    Conv D Γ.raw (.Sort .zero) (.App (.Lam T (S.shift 1 0)) x) ((S.shift 1 0).subst [x]) :=
  .link (.direct (.app (.direct (.lam ht (typed (weaken (T := T) (A := A) hb)))) hx))
    (.compute .beta) (.nil (by rw [dropArg]; exact typed hb))

private theorem selfAt (T x : Expr) : (selfId T).subst [x] = .Id T x x := by
  change Expr.Id ((T.shift 1 0).subst [x]) (x.shift 0 0) (x.shift 0 0) = _
  rw [dropArg, Expr.shift_zero]

private theorem constantJ (S y p : Expr) : specialize (S.shift 2 0) y p = S := by
  unfold specialize
  rw [cancelShift S y 1 1 0 (by omega), dropArg]

theorem sound {e a} (d : Deriv X R e a) (h : Model D Γ X R V) :
    ∃ s : (Ty.den V a).Section, Full D Γ e (a.raw X) (.tm _ s) := by
  induction d generalizing Γ with
  | var r => obtain ⟨a,d⟩ := h.term r; exact ⟨a,.ofDenotes d⟩
  | @lam X R a e b _ ih =>
    have k := ih (snoc h a)
    rw [denLift, rawLift] at k
    obtain ⟨s,hs⟩ := k
    exact ⟨_, .lam (.ofDenotes (formation h a)) hs⟩
  | app _ _ fn arg =>
    obtain ⟨f,hf⟩ := fn h
    obtain ⟨x,hx⟩ := arg h
    simp only [Ty.den, Ty.raw] at hf
    have k := Full.app hf hx
    rw [dropArg] at k
    exact ⟨_, k⟩
  | @pair X R x a y b _ _ l r =>
    obtain ⟨s,hs⟩ := l h
    obtain ⟨t,ht⟩ := r h
    exact ⟨_, .pair (.ofDenotes (formation h (.prod a b))) hs (by rw [dropArg]; exact ht)⟩
  | fst _ ih =>
    obtain ⟨s,hs⟩ := ih h
    exact ⟨_, .fst hs⟩
  | snd _ ih =>
    obtain ⟨s,hs⟩ := ih h
    simp only [Ty.den, Ty.raw] at hs
    have k := Full.snd hs
    rw [dropArg] at k
    exact ⟨_, k⟩
  | reflexive a =>
    have t := formation h a
    exact ⟨_, .lam (.ofDenotes t) (.refl (.ofDenotes (weaken t)) (.var .here))⟩
  | @packLoop X R x a f _ _ ix iff =>
    obtain ⟨v,hv⟩ := ix h
    obtain ⟨g,hg⟩ := iff h
    exact ⟨_, .pair (.ofDenotes (formation h (.bundle a))) hv (.app hg hv)⟩
  | base _ ih =>
    obtain ⟨v,hv⟩ := ih h
    exact ⟨_, .fst hv⟩
  | @pathRec X R x a f z b rx _ _ fn base =>
    obtain ⟨v,hv⟩ := h.term rx
    obtain ⟨g,hg⟩ := fn h
    obtain ⟨w,hw⟩ := base h
    have t := formation h a
    have u := smallFormation h b
    have p := Full.app (B := selfFam (a.den V)) (S := selfId (a.raw X)) hg (.ofDenotes hv)
    rw [selfAt] at p
    have it := Denotes.id (weaken (T := a.raw X) (A := a.den V) t) (weaken hv) (.var .here)
    let C := ((b.den V).reindex (a.den V).proj).reindex ((a.den V).Id v).proj
    have m : Denotes D (telescope Γ (a.raw X) x (a.den V) v)
        ((b.raw X).shift 2 0) (.Sort .zero) (.ty C) := by
      rw [← shifts _ 1 0 0 (by omega)]
      exact weaken (weaken u)
    have d := Full.j (Γ := Γ) (A := a.den V) (a := v) (c := w) (C := C) (z := z) (.ofDenotes t) (.ofDenotes hv) (.ofDenotes m)
      (by rw [constantJ]; exact hw) (.ofDenotes hv) p (typed it)
      (jConv t hv m hv (.refl t hv))
      (jConvRaw t hv m hv p.hasType (by rw [constantJ]; exact typed u)).symm
    rw [constantJ] at d
    exact ⟨_,d⟩
  | escape b _ ih =>
    obtain ⟨v,hv⟩ := ih h
    have t := smallFormation h b
    have k := Full.elimEmpty h.valid (.ofDenotes (weaken t))
      (constBeta (.direct (.empty h.valid)) t hv.hasType (emptyTy Γ.ctx)) hv
    rw [dropArg] at k
    exact ⟨_,k⟩
  | @iterate X R z b s n _ _ _ iz istn inat =>
    obtain ⟨v,hv⟩ := iz h
    obtain ⟨k,hk⟩ := inat h
    have q := istn (snoc (snoc h .nat) b)
    let W : ι → Small (natScope Γ) := fun i => (V i).reindex (natTy Γ.ctx).proj
    change ∃ w, Full D (extend (natScope Γ) (b.raw (liftRaw X)) (b.den W)) s
      (b.raw (liftRaw (liftRaw X)))
      (.tm (Ty.den (fun i => (W i).reindex (b.den W).proj) b) w) at q
    rw [denLift (Γ := natScope Γ) (Δ := extend (natScope Γ) (b.raw (liftRaw X)) (b.den W))
      W b (b.den W).proj] at q
    rw [show b.den W = (b.den V).reindex (natTy Γ.ctx).proj from
      denLift (Γ := Γ) (Δ := natScope Γ) V b (natTy Γ.ctx).proj] at q
    rw [rawLift X b, rawLift, rawLift] at q
    obtain ⟨w,hw⟩ := q
    have t := smallFormation h b
    have m := weaken (A := natTy Γ.ctx) (T := .Nat) t
    have d := Full.elimNat (Γ := Γ) (C := (b.den V).reindex (natTy Γ.ctx).proj)
      (z := z) (s := s) (b := v) (t := w) (.ofDenotes m)
      (by rw [dropArg]; exact hv) (by rw [constantStep]; exact hw) hk
      (constBeta (.direct .nat) t (.direct .zero) (natTy Γ.ctx)).symm (stepConv m)
      (constBeta (.direct .nat) t hk.hasType (natTy Γ.ctx))
    rw [dropArg] at d
    exact ⟨_,d⟩
  | zero => exact ⟨_, .zero⟩
  | lit => exact ⟨_, .lit⟩
  | succ _ ih =>
    obtain ⟨s,hs⟩ := ih h
    exact ⟨_, .succ hs⟩
  | triv => exact ⟨_, .triv h.valid⟩

theorem hasType {e a} (d : Deriv X R e a) (h : Model D Γ X R V) :
    HasType D Γ.raw e (a.raw X) := by
  obtain ⟨_,hs⟩ := sound d h
  exact hs.hasType

end Core

namespace Test
open Core

/-- The syntax of a pointed type with named loops. All parallel loop
equalities are available as types, including the diagonal ones. -/
inductive Atom (ι : Type) where
  | carrier
  | loop
  | eq (i j : ι)

structure Names (ι : Type) where
  type : Expr
  pt : Expr
  path : ι → Expr

variable {ι : Type}

def Names.raw (N : Names ι) : Atom ι → Expr
  | .carrier => N.type
  | .loop => .Id N.type N.pt N.pt
  | .eq i j => .Id (.Id N.type N.pt N.pt) (N.path i) (N.path j)

inductive Given (N : Names ι) : Expr → Ty (Atom ι) → Prop where
  | pt : Given N N.pt (.atom .carrier)
  | path (i) : Given N (N.path i) (.atom .loop)
  | refl (i) : Given N (.Refl (N.raw .loop) (N.path i)) (.atom (.eq i i))

private def interp (A : Small Γ) (a : A.Section) (r : ι → (pathTy A a a).Section) :
    Atom ι → Small Γ
  | .carrier => A
  | .loop => pathTy A a a
  | .eq i j => pathTy (pathTy A a a) (r i) (r j)

private theorem model {N : Names ι} {a : A.Section} {r : ι → (pathTy A a a).Section}
    (ht : Denotes D Γ N.type (.Sort .zero) (.ty A))
    (hx : Denotes D Γ N.pt N.type (.tm A a))
    (hp : ∀ i, Denotes D Γ (N.path i) (N.raw .loop) (.tm _ (r i))) :
    Model D Γ N.raw (Given N) (interp A a r) := by
  have hl := Denotes.id ht hx hx
  refine ⟨by simp [Valid, Level.Canonical, Level.zero, Level.constant], ?_, ?_⟩
  · intro i
    cases i with
    | carrier => exact ht
    | loop => exact hl
    | eq i j => exact .id hl (hp i) (hp j)
  · intro e b h
    cases h with
    | pt => exact ⟨_,hx⟩
    | path i => exact ⟨_,hp i⟩
    | refl i => exact ⟨_,.refl hl (hp i)⟩

def kNames : Names Bool :=
  ⟨.Var 2, .Var 1, fun i => if i then .Refl (.Var 2) (.Var 1) else .Var 0⟩

inductive LoopName where
  | left | right | base

def uipNames : Names LoopName :=
  ⟨.Var 3, .Var 2, fun | .left => .Var 1 | .right => .Var 0 | .base => .Refl (.Var 3) (.Var 2)⟩

-- A positive control at the diagonal, with weakening and beta.
example : Deriv kNames.raw (Given kNames)
    (.App (.Lam .Nat ((Expr.Refl (kNames.raw .loop) (kNames.path false)).shift 1 0)) .Zero)
    (.atom (.eq false false)) :=
  .app (a := .nat) (Deriv.lam (X := kNames.raw) (R := Given kNames) (a := .nat)
    (.var (.there (Given.refl (N := kNames) false)))) .zero

private def emptySig : Signature := ⟨0, fun _ => none, fun _ _ => .Nat, fun _ _ => none⟩

theorem no_k_deriv (e : Expr) :
    ¬ Deriv kNames.raw (Given kNames) e (.atom (.eq false true)) := by
  intro d
  have t : Denotes emptySig loops (.Var 2) (.Sort .zero)
      (.ty ((X.reindex X.proj).reindex L.proj)) := .var (.there (.there .code))
  have x : Denotes emptySig loops (.Var 1) (.Var 2)
      (.tm _ (X.var.reindex L.proj)) := .var (.there .here)
  let r : Bool → (L.reindex L.proj).Section
    | false => L.var
    | true => ((X.reindex X.proj).reindex L.proj).refl (X.var.reindex L.proj)
  have h := model (Γ := loops) (A := (X.reindex X.proj).reindex L.proj)
    (a := X.var.reindex L.proj) (N := kNames) (r := r) t x (by
    intro i; cases i
    · exact .var .here
    · exact .refl t x)
  obtain ⟨s,_⟩ := sound d h
  exact no_k_section ⟨s⟩

theorem no_uip_deriv (e : Expr) :
    ¬ Deriv uipNames.raw (Given uipNames) e (.atom (.eq .left .right)) := by
  intro d
  have t : Denotes emptySig twice (.Var 3) (.Sort .zero)
      (.ty (((X.reindex X.proj).reindex L.proj).reindex (L.reindex L.proj).proj)) :=
    .var (.there (.there (.there .code)))
  have x : Denotes emptySig twice (.Var 2) (.Var 3)
      (.tm _ ((X.var.reindex L.proj).reindex (L.reindex L.proj).proj)) :=
    .var (.there (.there .here))
  let r : LoopName → ((L.reindex L.proj).reindex (L.reindex L.proj).proj).Section
    | .left => L.var.reindex (L.reindex L.proj).proj
    | .right => (L.reindex L.proj).var
    | .base => (((X.reindex X.proj).reindex L.proj).reindex (L.reindex L.proj).proj).refl
        ((X.var.reindex L.proj).reindex (L.reindex L.proj).proj)
  have h := model (Γ := twice)
    (A := ((X.reindex X.proj).reindex L.proj).reindex (L.reindex L.proj).proj)
    (a := (X.var.reindex L.proj).reindex (L.reindex L.proj).proj) (N := uipNames) (r := r) t x (by
    intro i; cases i
    · exact .var (.there .here)
    · exact .var .here
    · exact .refl t x)
  obtain ⟨s,_⟩ := sound d h
  exact no_uip_section ⟨s⟩

end Test

end K1.Gpd.Interp
