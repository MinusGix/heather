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

private inductive Checked (D : Signature) (G : Ctx) (e : Expr) : Expr → Prop where
  | direct : Direct D G e T → Checked D G e T
  | change : Direct D G e U → Conv D G (.Sort .zero) U T → Checked D G e T

section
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

/- Motive computations instantiate a binder after ambient substitution.
Allow compositions of replacements, checking each variable image under
arbitrary prefixes so that lifting needs no structural axiom for HasType. -/
namespace Stability

private abbrev Map := Nat → Nat → Expr

private def compose (f g : Map) : Map := fun d i => (f d i).mapVars g d

private theorem composite (f g : Map) (e : Expr) (d : Nat) :
    e.mapVars (compose f g) d = (e.mapVars f d).mapVars g d := by
  induction e generalizing d <;> simp only [Expr.mapVars, *] <;> rfl

private def rep (l : List Expr) (u : Nat) : Map := fun d i => (Expr.Var i).replace l u d

private def offset (f : Map) (c : Nat) : Map := fun d => f (d+c)

private theorem offsetAct (f : Map) (c : Nat) (e : Expr) (d : Nat) :
    e.mapVars (offset f c) d = e.mapVars f (d+c) := by
  induction e generalizing d <;> simp only [Expr.mapVars, *, Nat.add_right_comm _ 1 c] <;> rfl

private inductive Maps : Map → Prop where
  | offset : Maps f → ∀ c, Maps (offset f c)
  | base (l u) : Maps (rep l u)
  | comp : Maps f → Maps g → Maps (compose f g)

private structure Sub where
  f : Map
  ok : Maps f
  cut : Nat

private abbrev act (σ : Sub) (e : Expr) := e.mapVars σ.f σ.cut
private def up (σ : Sub) : Sub := {σ with cut := σ.cut + 1}

private theorem fixed (σ : Sub) (i : Nat) (h : i < σ.cut) : act σ (.Var i) = .Var i := by
  obtain ⟨f,hf,c⟩ := σ
  change i < c at h
  change (Expr.Var i).mapVars f c = _
  induction hf generalizing c with
  | offset _ n ih => rw [offsetAct]; exact ih _ (by omega)
  | base => simp [Expr.mapVars, rep, Expr.replace, h]
  | comp _ _ a b => rw [composite, a c h, b c h]

private theorem liftShift (σ : Sub) (e : Expr) (d : Nat) :
    (e.shift 1 d).mapVars σ.f (d + σ.cut + 1) =
    (e.mapVars σ.f (d + σ.cut)).shift 1 d := by
  obtain ⟨f,hf,c⟩ := σ
  change (e.shift 1 d).mapVars f (d+c+1) = (e.mapVars f (d+c)).shift 1 d
  induction hf generalizing e c with
  | offset _ n ih =>
    rw [offsetAct, offsetAct, show d+c+1+n = d+(c+n)+1 by omega, Nat.add_assoc d c n]
    exact ih _ _
  | base l u => exact push e l u c d
  | comp _ _ a b => rw [composite, a, b, composite]

private theorem liftSub (σ : Sub) (e x : Expr) (d : Nat) :
    (e.subst [x] d).mapVars σ.f (d + σ.cut) =
    (e.mapVars σ.f (d + σ.cut + 1)).subst [act σ x] d := by
  obtain ⟨f,hf,c⟩ := σ
  change (e.subst [x] d).mapVars f (d+c) = (e.mapVars f (d+c+1)).subst [x.mapVars f c] d
  induction hf generalizing e x c with
  | offset _ n ih =>
    rw [offsetAct, offsetAct, offsetAct, show d+c+1+n = d+(c+n)+1 by omega, Nat.add_assoc d c n]
    exact ih _ _ _
  | base l u => exact commute e x l u c d
  | comp _ _ a b => rw [composite, a, b, composite, composite]

private theorem pushAct (σ : Sub) (e : Expr) :
    act (up σ) (e.shift 1 0) = (act σ e).shift 1 0 := by
  simpa only [Nat.zero_add] using liftShift σ e 0

private theorem subAct (σ : Sub) (e x : Expr) :
    act σ (e.subst [x]) = (act (up σ) e).subst [act σ x] := by
  simpa only [Nat.zero_add] using liftSub σ e x 0

private theorem bindAct (σ : Sub) (T x : Expr) :
    act (up σ) (jBinder T x) = jBinder (act σ T) (act σ x) := by
  change Expr.Id (act (up σ) (T.shift 1 0)) (act (up σ) (x.shift 1 0))
    (act (up σ) (.Var 0)) = _
  rw [pushAct, pushAct, fixed _ _ (Nat.zero_lt_succ _)]
  rfl

private theorem specAct (σ : Sub) (M y p : Expr) :
    act σ (specialize M y p) = specialize (act (up (up σ)) M) (act σ y) (act σ p) := by
  unfold specialize
  rw [subAct]
  have k := liftSub σ M y 1
  rw [Nat.add_comm 1] at k
  exact congrArg (fun e => Expr.subst e [act σ p]) k

private theorem stepAct (σ : Sub) (M : Expr) :
    act (up (up σ)) (stepResult M) = stepResult (act (up σ) M) := by
  unfold stepResult
  rw [subAct]
  have k (τ : Sub) (e : Expr) := liftShift τ e 1
  have w (τ : Sub) (e : Expr) :
      act (up (up τ)) (e.shift 1 1) = (act (up τ) e).shift 1 1 := by
    simpa only [Nat.add_comm 1] using k τ e
  rw [← shifts M 1 0 1 (by omega), ← shifts (act (up σ) M) 1 0 1 (by omega),
    Nat.add_zero, w, w]
  have h := fixed (up (up σ)) 1 (by simp [up])
  exact congrArg (fun x => Expr.subst _ [Expr.Succ x]) h

variable {G : Ctx} {σ : Sub} {A : Small Γ} {S x : Expr}

private def Persistent (D : Signature) (G : Ctx) (e T : Expr) :=
  ∀ P : Ctx, Checked D (P ++ G) (e.shift P.length 0) (T.shift P.length 0)

private theorem now (h : Persistent D G e T) : Checked D G e T := by
  simpa only [List.nil_append, List.length_nil, Expr.shift_zero] using h []

private theorem later (h : Persistent D G e T) :
    Persistent D (S :: G) (e.shift 1 0) (T.shift 1 0) := by
  have add (x : Expr) (n : Nat) : (x.shift 1 0).shift n 0 = x.shift (n+1) 0 := by
    induction n with
    | zero => rw [Expr.shift_zero]
    | succ n ih => rw [← shifts _ n 0 0 (by omega), ih, shifts _ (n+1) 0 0 (by omega)]
  intro P
  rw [add, add]
  simpa only [List.append_assoc, List.singleton_append, List.length_append, List.length_cons,
    List.length_nil] using h (P ++ [S])

private theorem persistVar {i} (h : G[i]? = some T) :
    Persistent D G (.Var i) (T.shift (i+1) 0) := by
  intro P
  have aux (n : Nat) : (T.shift (i+1) 0).shift n 0 = T.shift (i+n+1) 0 := by
    induction n with
    | zero => rw [Expr.shift_zero]
    | succ n ih => rw [← shifts _ n 0 0 (by omega), ih, shifts _ _ 0 0 (by omega), Nat.add_succ]; rfl
  rw [aux]
  apply Checked.direct
  change Direct _ _ (.Var (i + P.length)) _
  apply Direct.var
  rw [Nat.add_comm, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact h
private def Env (D : Signature) (Γ : Scope) (G : Ctx) (σ : Sub) :=
  ∀ {i S m}, Slot Γ i S m → Persistent D G (act σ (.Var i)) (act σ (S.shift (i+1) 0))

end Stability
end
open Stability

/-- A comparison that survives every persistent assignment of the slots. -/
def StableConv (D : Signature) (Γ : Scope) (T x y : Expr) :=
  ∀ {G σ}, Env D Γ G σ → Conv D G (act σ T) (act σ x) (act σ y)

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
  | cast {Γ : Scope} {A : Small Γ} {a : A.Section} :
      StableConv D Γ (.Sort .zero) T S →
      Full D Γ e T (.tm A a) → Full D Γ e S (.tm A a)

variable {D : Signature} {Γ : Scope} {e T : Expr} {m : Meaning Γ}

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

namespace Stability
variable {G : Ctx} {σ : Sub} {A : Small Γ} {S x : Expr}

private theorem liftEnv (ρ : Env D Γ G σ) :
    Env D (extend Γ T A) (act σ T :: G) (up σ) := by
  intro i S m h
  apply slotCases h (fun i S _ => Persistent D (act σ T :: G)
    (act (up σ) (.Var i)) (act (up σ) (S.shift (i+1) 0)))
  · rw [fixed _ _ (Nat.zero_lt_succ _), pushAct]
    exact persistVar rfl
  · intro j R n hn
    rw [← shifts R (j+1) 0 0 (by omega), pushAct,
      show Expr.Var (j+1) = (Expr.Var j).shift 1 0 from rfl, pushAct]
    exact later (ρ hn)

private def after (σ : Sub) (l : List Expr) (u : Nat) : Sub :=
  ⟨_, .comp (.offset σ.ok σ.cut) (.base l u), 0⟩

private theorem afterAct (σ : Sub) (l : List Expr) (u : Nat) (e : Expr) :
    act (after σ l u) e = (act σ e).replace l u 0 := by
  unfold act after
  rw [composite, offsetAct, Nat.zero_add]
  rfl

private theorem instEnv (ρ : Env D Γ G σ) (a : Persistent D G x (act σ T)) :
    Env D (extend Γ T A) G (after (up σ) [x] 0) := by
  intro i S m h
  apply slotCases h (fun i S _ => Persistent D G
    (act (after (up σ) [x] 0) (.Var i)) (act (after (up σ) [x] 0) (S.shift (i+1) 0)))
  · rw [afterAct, afterAct, fixed _ _ (Nat.zero_lt_succ _), pushAct]
    change Persistent _ _ (x.shift 0 0) (((act σ T).shift 1 0).subst [x])
    rw [Expr.shift_zero, cancelShift _ _ 0 0 0 (by omega), Expr.shift_zero]
    exact a
  · intro j R n hn
    have drop (e : Expr) : act (after (up σ) [x] 0) (e.shift 1 0) = act σ e := by
      rw [afterAct, pushAct]
      exact (cancelShift _ x 0 0 0 (by omega)).trans (Expr.shift_zero ..)
    rw [← shifts R (j+1) 0 0 (by omega), show Expr.Var (j+1) = (Expr.Var j).shift 1 0 from rfl,
      drop, drop]
    exact ρ hn

private theorem prefixEnv (ρ : Env D Γ G σ) (P : Ctx) :
    Env D Γ (P ++ G) (after σ [] P.length) := by
  intro i S m h
  rw [afterAct, afterAct, emptyReplace, emptyReplace]
  induction P with
  | nil => simp only [List.length_nil, Expr.shift_zero, List.nil_append]; exact ρ h
  | cons s p ih =>
    rw [List.length_cons, ← shifts _ p.length 0 0 (by omega),
      ← shifts (act σ (S.shift (i+1) 0)) p.length 0 0 (by omega)]
    exact later ih

/-- A raw derivation can be replayed after any composition with typed images. -/
private def Good (D : Signature) (Γ : Scope) (e T : Expr) :=
  ∀ {G σ}, Env D Γ G σ → Checked D G (act σ e) (act σ T)

private theorem persist (h : Good D Γ e T) (ρ : Env D Γ G σ) :
    Persistent D G (act σ e) (act σ T) := by
  intro P
  have k := h (prefixEnv ρ P)
  rw [afterAct, afterAct, emptyReplace, emptyReplace] at k
  exact k

private theorem instantiate (h : Good D (extend Γ T A) e S) (ρ : Env D Γ G σ)
    (a : Persistent D G x (act σ T)) :
    Checked D G ((act (up σ) e).subst [x]) ((act (up σ) S).subst [x]) := by
  have k := h (instEnv ρ a)
  rw [afterAct, afterAct] at k
  exact k

private theorem simple (h : Denotes D Γ e T m) : Good D Γ e T := by
  induction h <;> intro G σ ρ
  case var h => exact now (ρ h)
  case sort h => exact .direct (.sort h)
  case unit h => exact .direct (.unit h)
  case empty h => exact .direct (.empty h)
  case triv h => exact .direct (.triv h)
  case nat => exact .direct .nat
  case zero => exact .direct .zero
  case lit => exact .direct .natLit
  case succ n => exact .direct (.succ (n ρ).raw)
  case pi a b => exact .direct (.pi (a ρ).raw (b (liftEnv ρ)).raw)
  case sigma a b => exact .direct (.sigma (a ρ).raw (b (liftEnv ρ)).raw)
  case lam a b => exact .direct (.lam (a ρ).raw (b (liftEnv ρ)).raw)
  case app f a => rw [subAct]; exact .direct (.app (f ρ).raw (a ρ).raw)
  case pair t a b =>
    have k := b ρ
    rw [subAct] at k
    exact .direct (.pair (t ρ).raw (.nil (t ρ).raw) (a ρ).raw k.raw)
  case fst p => exact .direct (.fst (p ρ).raw)
  case snd p => rw [subAct]; exact .direct (.snd (p ρ).raw)
  case id t a b => exact .direct (.id (t ρ).raw (a ρ).raw (b ρ).raw)
  case refl t a => exact .direct (.refl (t ρ).raw (a ρ).raw)

private theorem endpoint {a b y} (h : Endpoint D Γ T A x a y b) (ρ : Env D Γ G σ) :
    Conv D G (act σ T) (act σ x) (act σ y) := by
  induction h with
  | same d => exact .nil (simple d ρ).raw
  | zero => exact .link (.direct .natLit) .litZero (.nil (.direct .zero))
  | litSucc => exact .link (.direct .natLit) .litSucc (.nil (.direct (.succ (.direct .natLit))))
  | beta t e x =>
    rw [subAct, subAct]
    exact .link (.direct (.app (.direct (.lam (simple t ρ).raw (simple e (liftEnv ρ)).raw))
      (simple x ρ).raw)) (.compute .beta)
      (.nil (instantiate (simple e) ρ (persist (simple x) ρ)).raw)
  | sym _ ih => exact ih.symm
  | chain _ _ l r => exact l.trans r

private theorem changePath {B} (h : Change D Γ T A S B) (ρ : Env D Γ G σ) :
    Conv D G (.Sort .zero) (act σ T) (act σ S) := by
  induction h generalizing G σ with
  | same d => exact .nil (simple d ρ).raw
  | beta t e x =>
    rw [subAct]
    exact .link (.direct (.app (.direct (.lam (simple t ρ).raw (simple e (liftEnv ρ)).raw))
      (simple x ρ).raw)) (.compute .beta)
      (.nil (instantiate (simple e) ρ (persist (simple x) ρ)).raw)
  | id t x y =>
    have p := endpoint x ρ
    have q := endpoint y ρ
    exact .link (.direct (.id (simple t ρ).raw p.left q.left))
      (.id (.nil (simple t ρ).raw) p q) (.nil (.direct (.id (simple t ρ).raw p.right q.right)))
  | pi t _ ih =>
    have k := ih (liftEnv ρ)
    rw [← Level.max_zero_zero]
    exact .link (.direct (.pi (simple t ρ).raw k.left)) (.pi (.nil (simple t ρ).raw) k)
      (.nil (.direct (.pi (simple t ρ).raw k.right)))
  | sigma t _ ih =>
    have k := ih (liftEnv ρ)
    rw [← Level.max_zero_zero]
    exact .link (.direct (.sigma (simple t ρ).raw k.left)) (.sigma (.nil (simple t ρ).raw) k)
      (.nil (.direct (.sigma (simple t ρ).raw k.right)))
  | sym _ ih => exact (ih ρ).symm
  | chain _ _ l r => exact (l ρ).trans (r ρ)

variable {M y p : Expr} {u : Level}

private theorem appPath (hm : Good D (extend Γ T A) M (.Sort .zero)) (ρ : Env D Γ G σ)
    (ht : HasType D G (act σ T) (.Sort u)) (a : Persistent D G x (act σ T)) :
    Conv D G (.Sort .zero) (.App (.Lam (act σ T) (act (up σ) M)) x)
      ((act (up σ) M).subst [x]) :=
  .link (.direct (.app (.direct (.lam ht (hm (liftEnv ρ)).raw)) (now a).raw))
    (.compute .beta) (.nil (instantiate hm ρ a).raw)

private theorem raisedMotive (hm : Good D (natScope Γ) M (.Sort .zero))
    (ρ : Env D Γ G σ) (E : Expr) :
    HasType D (.Nat :: E :: .Nat :: G) ((act (up σ) M).shift 2 1) (.Sort .zero) := by
  have k := (hm (liftEnv (prefixEnv ρ [E,.Nat]))).raw
  have w : act (up (after σ [] 2)) M = (act (up σ) M).shift 2 1 := by
    change M.mapVars (compose (offset σ.f σ.cut) (rep [] 2)) 1 = _
    rw [composite, offsetAct, Nat.add_comm 1]
    exact emptyReplace _ 2 1
  change HasType _ _ (act (up (after σ [] 2)) M) (.Sort .zero) at k
  rwa [w] at k

private theorem natPath (hm : Good D (natScope Γ) M (.Sort .zero)) (ρ : Env D Γ G σ) :
    let N := act (up σ) M
    Conv D G (.Sort (Level.zero.max (.max .zero .zero)))
      (.Pi .Nat (.Pi N (stepResult N))) (natStep (.Lam .Nat N)) := by
  intro N
  have m : HasType D (.Nat :: G) N (.Sort .zero) := (hm (liftEnv ρ)).raw
  have hf : HasType D (.Nat :: G) (fresh (.Lam .Nat N)) (.Sort .zero) :=
    .direct (.freshApp (.direct (.lam (.direct .nat) m)))
  have arg : Persistent D (N :: .Nat :: G) (.Succ (.Var 1)) .Nat := by
    intro P
    have v : Persistent D (N :: .Nat :: G) (.Var 1) .Nat :=
      persistVar (T := .Nat) rfl
    exact .direct (.succ (v P).raw)
  have h₁ : HasType D (N :: .Nat :: G) (stepResult N) (.Sort .zero) := by
    have h := (instantiate hm (prefixEnv ρ [N,.Nat]) arg).raw
    change HasType _ _ ((M.mapVars (compose (offset σ.f σ.cut) (rep [] 2)) 1).subst [_]) _ at h
    rw [composite, offsetAct, Nat.add_comm 1] at h
    have w (e : Expr) : e.mapVars (rep [] 2) 1 = e.shift 2 1 := emptyReplace _ _ _
    rw [w] at h
    exact h
  have app (E : Expr) : HasType D (E :: .Nat :: G)
      (.App ((Expr.Lam .Nat N).shift 2 0) (.Succ (.Var 1))) (.Sort .zero) :=
    .direct (.app (.direct (.lam (.direct .nat) (raisedMotive hm ρ E)))
      (.direct (.succ (.direct (.var (A := .Nat) rfl)))))
  have he : Step D (fresh (.Lam .Nat N)) N := by
    have h : Step D (fresh (.Lam .Nat N)) ((N.shift 1 1).subst [.Var 0]) := .beta
    rwa [freshDrop] at h
  have inner : Conv D (.Nat :: G) (.Sort (Level.zero.max .zero)) (.Pi N (stepResult N))
      (.Pi (fresh (.Lam .Nat N)) (.App ((Expr.Lam .Nat N).shift 2 0) (.Succ (.Var 1)))) :=
    .link (.direct (.pi m h₁))
      (.pi (.back m (.compute he) (.nil hf)) (.back h₁ (.compute .beta) (.nil (app N))))
      (.nil (.direct (.pi hf (app _))))
  exact .link (.direct (.pi (.direct .nat) inner.left)) (.pi (.nil (.direct .nat)) inner)
    (.nil (.direct (.pi (.direct .nat) inner.right)))

private theorem binderType (ht : Good D Γ T (.Sort u)) (hx : Good D Γ x T)
    (ρ : Env D Γ G σ) :
    HasType D (act σ T :: G) (jBinder (act σ T) (act σ x)) (.Sort u) :=
  .direct (.id (now (later (persist ht ρ))).raw (now (later (persist hx ρ))).raw
    (.direct (.var rfl)))

private theorem jPath {a : A.Section}
    (ht : Good D Γ T (.Sort u)) (hx : Good D Γ x T)
    (hm : Good D (telescope Γ T x A a) M (.Sort .zero)) (ρ : Env D Γ G σ)
    (hy : Persistent D G y (act σ T))
    (hp : Persistent D G p (.Id (act σ T) (act σ x) y)) :
    let N := act (up (up σ)) M
    Conv D G (.Sort .zero) (specialize N y p)
      (.App (.App (motive (act σ T) (act σ x) N) y) p) := by
  intro N
  have k := (hm (liftEnv (liftEnv ρ))).raw
  change HasType D (act (up σ) (jBinder T x) :: act σ T :: G) N (.Sort .zero) at k
  rw [bindAct] at k
  have f := HasType.direct (Direct.lam (ht ρ).raw (.direct (.lam (binderType ht hx ρ) k)))
  let τ := after (up σ) [y] 0
  have r : Env D (extend Γ T A) G τ := instEnv ρ hy
  have b : act τ (jBinder T x) = .Id (act σ T) (act σ x) y := by
    unfold τ
    rw [afterAct, bindAct]
    exact binderAt ..
  have w : act (up τ) M = N.subst [y] 1 := by
    change M.mapVars (compose (offset σ.f (σ.cut+1)) (rep [y] 0)) 1 = _
    rw [composite, offsetAct, Nat.add_comm 1]
    rfl
  have hl := (hm (liftEnv r)).raw
  rw [b,w] at hl
  have hr := (instantiate hm r (x := p) (by rw [b]; exact hp)).raw
  rw [w] at hr
  have hi := HasType.direct (Direct.id (ht ρ).raw (hx ρ).raw (now hy).raw)
  have mid : HasType D G (.App ((Expr.Lam (jBinder (act σ T) (act σ x)) N).subst [y]) p)
      (.Sort .zero) := by
    change HasType _ _ (.App (.Lam ((jBinder _ _).subst [y]) (N.subst [y] 1)) p) _
    rw [binderAt]
    exact .direct (.app (.direct (.lam hi hl)) (now hp).raw)
  have g : HasType D G (.App (motive (act σ T) (act σ x) N) y)
      (.Pi (.Id (act σ T) (act σ x) y) (.Sort .zero)) := by
    rw [← binderAt]
    exact .direct (.app f (now hy).raw)
  exact .back hr (.compute .beta)
    (.back mid (.compute (.appFn .beta)) (.nil (.direct (.app g (now hp).raw))))

private theorem motiveAct (σ : Sub) (T x M : Expr) :
    act σ (motive T x M) = motive (act σ T) (act σ x) (act (up (up σ)) M) := by
  change Expr.Lam _ (.Lam (act (up σ) (jBinder T x)) _) = _
  rw [bindAct]
  rfl

private def SmallSort (m : Meaning Γ) (T : Expr) : Prop :=
  match m with
  | .ty _ => T = .Sort .zero
  | _ => True

private theorem slotSort {i} (h : Slot Γ i T m) : SmallSort m T := by
  induction h with
  | here => trivial
  | code => rfl
  | @there _ _ _ n _ _ _ ih | @underSort _ _ _ n _ ih => cases n <;> exact ih

private theorem smallSort (h : Full D Γ e T m) : SmallSort m T := by
  induction h <;> try trivial
  case var h =>
    have k := slotSort h
    rename_i G i S n
    cases n <;> try trivial
    change _ = Expr.Sort .zero at k
    rw [k]
    rfl
  case pi a b | sigma a b =>
    simp only [SmallSort, Expr.Sort.injEq] at a b ⊢
    rw [a,b,Level.max_zero_zero]

/-- Rebuild the eliminator comparisons from the induction hypotheses.
No stability assumption is made about the supplied Conv paths. -/
private theorem full (h : Full D Γ e T m) : Good D Γ e T := by
  induction h <;> intro G σ ρ
  case var h => exact now (ρ h)
  case sort h => exact .direct (.sort h)
  case unit h => exact .direct (.unit h)
  case empty h => exact .direct (.empty h)
  case triv h => exact .direct (.triv h)
  case nat => exact .direct .nat
  case zero => exact .direct .zero
  case lit => exact .direct .natLit
  case succ n => exact .direct (.succ (n ρ).raw)
  case pi a b => exact .direct (.pi (a ρ).raw (b (liftEnv ρ)).raw)
  case sigma a b => exact .direct (.sigma (a ρ).raw (b (liftEnv ρ)).raw)
  case lam a b => exact .direct (.lam (a ρ).raw (b (liftEnv ρ)).raw)
  case app f a => rw [subAct]; exact .direct (.app (f ρ).raw (a ρ).raw)
  case pair t a b =>
    have k := b ρ
    rw [subAct] at k
    exact .direct (.pair (t ρ).raw (.nil (t ρ).raw) (a ρ).raw k.raw)
  case fst p => exact .direct (.fst (p ρ).raw)
  case snd p => rw [subAct]; exact .direct (.snd (p ρ).raw)
  case id t a b => exact .direct (.id (t ρ).raw (a ρ).raw (b ρ).raw)
  case refl t a => exact .direct (.refl (t ρ).raw (a ρ).raw)
  case cast c _ ih => exact (ih ρ).castTy (c ρ)
  case change c _ ih => exact (ih ρ).castTy (changePath c ρ)
  case elimEmpty v hm _ _ m e =>
    have lev := smallSort hm
    simp only [SmallSort, Expr.Sort.injEq] at lev
    cases lev
    rw [subAct]
    exact .change (.elimEmpty (e ρ).raw (.direct (.freshApp
      (.direct (.lam (.direct (.empty v)) (m (liftEnv ρ)).raw)))))
      (appPath m ρ (.direct (.empty v)) (persist e ρ))
  case elimNat m z s n =>
    have b := z ρ
    have t := s (liftEnv (liftEnv ρ))
    rw [stepAct] at t
    rw [subAct] at b ⊢
    have k := (m (liftEnv ρ)).raw
    exact .change (.elimNat (.direct (.freshApp (.direct (.lam (.direct .nat) k))))
      (b.castTy (appPath m ρ (.direct .nat) (x := .Zero) (fun _ => .direct .zero)).symm).raw
      (.change (.lam (.direct .nat) (.direct (.lam k t.raw))) (natPath m ρ)) (n ρ).raw)
      (appPath m ρ (.direct .nat) (persist n ρ))
  case j t x m z y p =>
    have k := (m (liftEnv (liftEnv ρ))).raw
    rw [bindAct] at k
    have f := HasType.direct (Direct.lam (t ρ).raw (.direct (.lam (binderType t x ρ) k)))
    have b := z ρ
    rw [specAct] at b ⊢
    change Checked _ _ (.J (act σ (motive _ _ _)) _ _) _
    rw [motiveAct]
    exact .change (.j (p ρ).raw .intro (.direct (.freshApp (.direct (.freshApp f))))
      (b.castTy (jPath t x m ρ (persist x ρ) (fun P =>
        .direct (.refl (persist t ρ P).raw (persist x ρ P).raw)))).raw)
      (jPath t x m ρ (persist y ρ) (persist p ρ)).symm

private def identity : Sub := ⟨_, .base [] 0, 0⟩

private theorem unchanged (e : Expr) : act identity e = e :=
  (emptyReplace e 0 0).trans (Expr.shift_zero ..)

private theorem identityEnv : Env D Γ Γ.raw identity := by
  intro i S m h
  rw [unchanged, unchanged]
  exact persistVar (lookup h)

private theorem persistentFull (h : Full D Γ e T m) : Persistent D Γ.raw e T := by
  have k := persist (full h) identityEnv
  rw [unchanged, unchanged] at k
  exact k

variable {Δ : Scope} {F : Δ.ctx ⥤ Γ.ctx} {l : List Expr} {u' c : Nat}

private def replacement (l : List Expr) (n c : Nat) : Sub := ⟨_, .base l n, c⟩

private theorem endTransfer {a b} (h : Endpoint D Γ T A x a y b)
    (w : l ≠ [] → Weak D) (ρ : Images D Γ Δ F l u' c) :
    Endpoint D Δ (T.replace l u' c) (A.reindex F)
      (x.replace l u' c) (a.reindex F) (y.replace l u' c) (b.reindex F) := by
  induction h with
  | same d => exact .same (transfer d w ρ)
  | zero => exact .zero
  | litSucc => exact .litSucc
  | beta t e x =>
    rw [single, single, app_lam]
    have k := Endpoint.beta (transfer t w ρ) (transfer e w (under w ρ)) (transfer x w ρ)
    rw [app_lam] at k
    exact k
  | sym _ ih => exact .sym ih
  | chain _ _ a b => exact .chain a b

private theorem changeTransfer {B} (h : Change D Γ T A S B)
    (w : l ≠ [] → Weak D) (ρ : Images D Γ Δ F l u' c) :
    Change D Δ (T.replace l u' c) (A.reindex F) (S.replace l u' c) (B.reindex F) := by
  induction h generalizing Δ c with
  | same d => exact .same (transfer d w ρ)
  | beta t s x =>
    rw [single]
    exact .beta (transfer t w ρ) (transfer s w (under w ρ)) (transfer x w ρ)
  | id t x y =>
    exact .id (transfer t w ρ) (endTransfer x w ρ) (endTransfer y w ρ)
  | pi t _ ih =>
    rw [Pi_subst, Pi_subst]
    exact .pi (transfer t w ρ) (ih (under w ρ))
  | sigma t _ ih =>
    rw [Sigma_subst, Sigma_subst]
    exact .sigma (transfer t w ρ) (ih (under w ρ))
  | sym _ ih => exact .sym (ih ρ)
  | chain _ _ a b => exact .chain (a ρ) (b ρ)

private theorem unchangedUp (d : Nat) (e : Expr) :
    e.mapVars identity.f d = e := (emptyReplace e 0 d).trans (Expr.shift_zero ..)

end Stability
open Stability

namespace Dependent
variable {Δ : Scope} {A B : Small Γ} {S : Expr} {F : Δ.ctx ⥤ Γ.ctx}

theorem Change.subst (h : Change D Γ T A S B) {args} (ρ : Realizes D Γ Δ F args) :
    Change D Δ (T.subst args) (A.reindex F) (S.subst args) (B.reindex F) :=
  changeTransfer h (fun _ _ _ _ _ _ _ b => Interp.weaken b) ρ

/-- The comparison in the target may have been derived independently. -/
theorem move_reindex {U V} (h : Change D Γ T A S B)
    (k : Change D Δ U (A.reindex F) V (B.reindex F)) (a : A.Section) :
    (move h a).reindex F = move k (a.reindex F) := by
  have aux {P Q : Small Γ} (p : P = Q) (x : P.Section) (y : Q.Section) (e : HEq x y) :
      HEq (x.reindex F) (y.reindex F) := by cases p; cases e; rfl
  exact eq_of_heq ((aux (change_sound h).2.symm _ _ (move_coherent h a)).trans
    (move_coherent k _).symm)

end Dependent

theorem Full.hasType (h : Full D Γ e T m) : HasType D Γ.raw e T :=
  (now (persistentFull h)).raw

theorem Full.small_level {u} {A : Small Γ} (h : Full D Γ e (.Sort u) (.ty A)) :
    u = Level.zero := Expr.Sort.inj (smallSort h)

section
variable {M z s n p x y : Expr} {u : Level}

theorem Full.emptyRec {C : GpdFam.{1,0} (emptyTy Γ.ctx).ext}
    {a : (emptyTy Γ.ctx).Section} (v : Valid D .zero)
    (hm : Full D (extend Γ (.Empty .zero) (emptyTy Γ.ctx)) M (.Sort u) (.ty C))
    (he : Full D Γ e (.Empty .zero) (.tm _ a)) :
    Full D Γ (.ElimEmpty (.Lam (.Empty .zero) M) e) (M.subst [e])
      (.tm _ (GpdFam.absurd C a)) := by
  cases hm.small_level
  apply Full.elimEmpty v hm _ he
  have k := appPath (full hm) identityEnv (.direct (.empty v)) (persistentFull he)
  have w : act (up identity) M = M := unchangedUp 1 M
  rwa [w] at k

theorem Full.natRec {C : GpdFam.{1,0} (natTy Γ.ctx).ext}
    {b : (atNat C (GpdFam.lit Γ.ctx 0)).Section} {t : (StepTy C).Section}
    {k : (natTy Γ.ctx).Section}
    (hm : Full D (natScope Γ) M (.Sort .zero) (.ty C))
    (hz : Full D Γ z (M.subst [.Zero]) (.tm _ b))
    (hs : Full D (stepScope Γ M C) s (stepResult M) (.tm _ t))
    (hn : Full D Γ n .Nat (.tm _ k)) :
    Full D Γ (.ElimNat (.Lam .Nat M) z (stepTerm M s) n) (M.subst [n])
      (.tm _ (GpdFam.elimNat C b t k)) := by
  have w : act (up identity) M = M := unchangedUp 1 M
  have a := appPath (full hm) identityEnv (.direct .nat) (x := .Zero) (fun _ => .direct .zero)
  have r := appPath (full hm) identityEnv (.direct .nat) (persistentFull hn)
  have q := natPath (full hm) identityEnv
  simp only [w] at a r q
  exact .elimNat hm hz hs hn a.symm q r

theorem Full.pathRec {A : Small Γ} {a b : A.Section} {r : (pathTy A a b).Section}
    {C : GpdFam.{1,0} (A.Id a).ext} {c : (C.reindex (A.introId a)).Section}
    (ht : Full D Γ T (.Sort u) (.ty A)) (hx : Full D Γ x T (.tm A a))
    (hm : Full D (telescope Γ T x A a) M (.Sort .zero) (.ty C))
    (hz : Full D Γ z (specialize M x (.Refl T x)) (.tm _ c))
    (hy : Full D Γ y T (.tm A b)) (hp : Full D Γ p (.Id T x y) (.tm _ r)) :
    Full D Γ (.J (motive T x M) z p) (specialize M y p) (.tm _ (runJ C c b r)) := by
  have w : act (up (up identity)) M = M := unchangedUp 2 M
  have it := binderType (full ht) (full hx) identityEnv
  have q := jPath (full ht) (full hx) (full hm) identityEnv (persist (full hy) identityEnv)
    (persist (full hp) identityEnv)
  have zc := jPath (full ht) (full hx) (full hm) identityEnv (persist (full hx) identityEnv)
    (persist (full (Full.refl ht hx)) identityEnv)
  simp only [w, unchanged] at it q zc
  exact .j ht hx hm hz hy hp it zc q.symm

end
namespace Stability
variable {Δ : Scope} {A : Small Γ}
private def GraphImages (D : Signature) (Γ Δ : Scope) (F : Δ.ctx ⥤ Γ.ctx)
    (l : List Expr) (u c : Nat) :=
  ∀ {i S m}, Slot Γ i S m → Full D Δ ((Expr.Var i).replace l u c)
    ((S.shift (i+1) 0).replace l u c) (m.pull F)

private def GraphWeak (D : Signature) :=
  ∀ {Γ : Scope} {T : Expr} {A : Small Γ} {e S m}, Full D Γ e S m →
    Full D (extend Γ T A) (e.shift 1 0) (S.shift 1 0) (m.pull A.proj)

private theorem underGraph {F : Δ.ctx ⥤ Γ.ctx} {l u c}
    (ρ : GraphImages D Γ Δ F l u c) (w : GraphWeak D) :
    GraphImages D (extend Γ T A) (extend Δ (T.replace l u c) (A.reindex F)) (A.lift F) l u (c+1) := by
  intro i S m h
  apply slotCases h (fun i S m => Full D (extend Δ (T.replace l u c) (A.reindex F)) ((Expr.Var i).replace l u (c+1))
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
    exact w b

/-- Bootstrap weakening with simple images. After weakening is proved,
all graph images can be lifted, even for an empty replacement list. -/
private def Assignment (D : Signature) (Γ Δ : Scope) (F : Δ.ctx ⥤ Γ.ctx)
    (l : List Expr) (u c : Nat) :=
  GraphImages D Γ Δ F l u c ∧ (Images D Γ Δ F l u c ∨ GraphWeak D)


private theorem liftAssignment {F : Δ.ctx ⥤ Γ.ctx} {l u c}
    (ρ : Assignment D Γ Δ F l u c) :
    Assignment D (extend Γ T A) (extend Δ (T.replace l u c) (A.reindex F)) (A.lift F) l u (c+1) := by
  rcases ρ.2 with h | w
  · have k : Images D (extend Γ T A) (extend Δ (T.replace l u c) (A.reindex F)) (A.lift F) l u (c+1) :=
      under (fun _ _ _ _ _ _ _ b => Interp.weaken b) h
    exact ⟨fun a => .ofDenotes (k a), Or.inl k⟩
  · exact ⟨underGraph ρ.1 w, Or.inr w⟩

private theorem stableTransfer {F : Δ.ctx ⥤ Γ.ctx} {l u c x y}
    (h : StableConv D Γ T x y) (ρ : Assignment D Γ Δ F l u c) :
    StableConv D Δ (T.replace l u c) (x.replace l u c) (y.replace l u c) := by
  intro G σ r
  let τ : Sub := ⟨_, .comp (.offset (.base l u) c) (.offset σ.ok σ.cut), 0⟩
  have eq (z : Expr) : act τ z = act σ (z.replace l u c) := by
    unfold act τ
    simp only [composite, offsetAct, Nat.zero_add]
    rfl
  rw [← eq, ← eq, ← eq]
  apply h
  intro i S m a
  rw [eq, eq]
  exact persist (full (ρ.1 a)) r

/-- Reindex the graph, using the derived rules for all three eliminators. -/
private theorem transferFull {e m} (h : Full D Γ e T m)
    {l u' c} {F : Δ.ctx ⥤ Γ.ctx} (ρ : Assignment D Γ Δ F l u' c) :
    Full D Δ (e.replace l u' c) (T.replace l u' c) (m.pull F) := by
  induction h generalizing Δ c with
  | var h => exact ρ.1 h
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
    exact .pi (a ρ) (b (liftAssignment ρ))
  | sigma _ _ a b =>
    simp only [Meaning.pull, Sigma_subst]
    exact .sigma (a ρ) (b (liftAssignment ρ))
  | lam _ _ a b =>
    simp only [Meaning.pull]
    rw [moveTm (Pi_subst ..) (lam_subst ..)]
    exact .lam (a ρ) (b (liftAssignment ρ))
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

  | cast h _ ih => exact .cast (stableTransfer h ρ) (ih ρ)
  | @change T S e G A B a h _ ih =>
    have k : StableConv D G (.Sort .zero) T S := fun r => changePath h r
    have eq := change_sound h |>.2
    subst B
    have q : move h a = a := eq_of_heq (move_coherent h a)
    rw [q]
    exact .cast (stableTransfer k ρ) (ih ρ)
  | elimEmpty v _ _ _ m e =>
    rw [single]
    exact .emptyRec v (m (liftAssignment ρ)) (e ρ)
  | elimNat _ _ _ _ _ _ _ m z s n =>
    have b := z ρ
    have t := s (liftAssignment (liftAssignment ρ))
    rw [single] at b ⊢
    have eq (M : Expr) : (stepResult M).replace l u' (c+1+1) =
        stepResult (M.replace l u' (c+1)) := stepAct (replacement l u' c) M
    rw [eq] at t
    simp only [Meaning.pull, elimNat_subst]
    exact .natRec (m (liftAssignment ρ)) b t (n ρ)
  | @j T u x M z y p G A a b r C d _ _ _ _ _ _ _ _ _ ht hx hm hz hy hp =>
    have t := hm (liftAssignment (liftAssignment ρ))
    have h := hz ρ
    have be : (jBinder T x).replace l u' (c+1) =
        jBinder (T.replace l u' c) (x.replace l u' c) := bindAct (replacement l u' c) T x
    have se (y p : Expr) : (specialize M y p).replace l u' c =
        specialize (M.replace l u' (c+1+1)) (y.replace l u' c) (p.replace l u' c) :=
      specAct (replacement l u' c) M y p
    have me : (Expr.J (motive T x M) z p).replace l u' c =
        .J (motive (T.replace l u' c) (x.replace l u' c) (M.replace l u' (c+1+1)))
          (z.replace l u' c) (p.replace l u' c) :=
      congrArg (fun m => Expr.J m (z.replace l u' c) (p.replace l u' c)) (motiveAct (replacement l u' c) T x M)
    rw [be] at t
    rw [se] at h
    rw [me,se]
    simp only [Meaning.pull]
    rw [(j_subst (T := T) (x := x) (M := M) (z := z) (p := p) (args := [])
      (A := A) (a := a) (b := b) (r := r) (C := C) (c := d) F).2]
    exact .pathRec (ht ρ) (hx ρ) t h (hy ρ) (hp ρ)

end Stability

section
variable {Δ : Scope} {A : Small Γ} {S : Expr}

theorem Full.weaken {S} (h : Full D Γ e S m) :
    Full D (extend Γ T A) (e.shift 1 0) (S.shift 1 0) (m.pull A.proj) := by
  rw [← emptyReplace, ← emptyReplace]
  apply transferFull h
  have k : Images D Γ (extend Γ T A) A.proj [] 1 0 := by
    intro i S m h
    rw [emptyReplace, emptyReplace]
    exact shiftSlot h
  exact ⟨fun a => .ofDenotes (k a), Or.inl k⟩

/-- Simultaneous substitution with arbitrary graph-valued images. -/
theorem Full.substFull (h : Full D Γ e T m) {args : List Expr} {F : Δ.ctx ⥤ Γ.ctx}
    (ρ : ∀ {i S n}, Slot Γ i S n →
      Full D Δ ((Expr.Var i).subst args) ((S.shift (i+1) 0).subst args) (n.pull F)) :
    Full D Δ (e.subst args) (T.subst args) (m.pull F) := by
  exact transferFull h ⟨ρ, Or.inr (fun b => Full.weaken b)⟩

theorem Full.subst (h : Full D Γ e T m)
    {args} {F : Δ.ctx ⥤ Γ.ctx} (ρ : Realizes D Γ Δ F args) :
    Full D Δ (e.subst args) (T.subst args) (m.pull F) :=
  h.substFull (F := F) (fun a => .ofDenotes (ρ a))

/-- For raw typing, even the images may contain arbitrary Full eliminators. -/
theorem Full.subst_hasType (h : Full D Γ e T m) {args : List Expr}
    {F : Δ.ctx ⥤ Γ.ctx}
    (ρ : ∀ {i S n}, Slot Γ i S n →
      Full D Δ ((Expr.Var i).subst args) ((S.shift (i+1) 0).subst args) (n.pull F)) :
    HasType D Δ.raw (e.subst args) (T.subst args) :=
  (full h (σ := replacement args 0 0) (fun a => persistentFull (ρ a))).raw

theorem Full.fresh_app {f} {B : GpdFam.{1,0} A.ext} {g : (A.PiTy B).Section}
    (hf : Full D Γ f (.Pi T S) (.tm _ g)) :
    Full D (extend Γ T A) (fresh f) S (.tm B (A.unlam B g)) := by
  have h := hf.weaken (T := T) (A := A)
  have eq := A.lam_subst B (A.unlam B g) A.proj
  rw [lam_eta] at eq
  simp only [Meaning.pull] at h
  rw [moveTm (Pi_subst A B A.proj) eq] at h
  have k := Full.app (T := T.shift 1 0) (S := S.shift 1 1) h (.var .here)
  rw [freshDrop, app_lam] at k
  exact k

theorem Full.beta {x u} {B : GpdFam.{1,0} A.ext} {b : B.Section} {a : A.Section}
    (ht : Full D Γ T (.Sort u) (.ty A))
    (he : Full D (extend Γ T A) e S (.tm B b)) (hx : Full D Γ x T (.tm A a)) :
    Conv D Γ.raw (S.subst [x]) (.App (.Lam T e) x) (e.subst [x]) := by
  have k := (instantiate (full he) identityEnv (persist (full hx) identityEnv)).raw
  have w (z : Expr) : act (up identity) z = z := unchangedUp 1 z
  rw [w,w,unchanged] at k
  exact .link (Full.app (.lam ht he) hx).hasType (.compute .beta) (.nil k)

/-- Instantiate an arbitrary graph, including a type or a converted term. -/
theorem Full.instantiate {x} {a : A.Section} {n : Meaning (extend Γ T A)}
    (body : Full D (extend Γ T A) e S n) (arg : Full D Γ x T (.tm A a)) :
    Full D Γ (e.subst [x]) (S.subst [x]) (n.pull (A.diag a)) := by
  apply body.substFull
  intro i R m h
  apply slotCases h (fun i R m => Full D Γ ((Expr.Var i).subst [x])
    ((R.shift (i+1) 0).subst [x]) (Meaning.pull (Γ := extend Γ T A) (A.diag a) m))
  · rw [cancelShift T x 0 0 0 (by omega), Expr.shift_zero]
    change Full D Γ (x.shift 0 0) T (.tm A a)
    rw [Expr.shift_zero]
    exact arg
  · intro j R n hn
    rw [cancelShift R x (j+1) 0 0 (by omega),
      show (Expr.Var (j+1)).subst [x] = .Var j by simp [Expr.subst, Expr.replace, Expr.mapVars]]
    have eq : Meaning.pull (Γ := extend Γ T A) (Δ := Γ) (A.diag a) (n.pull A.proj) = n :=
      by cases n <;> rfl
    rw [eq]
    exact .var hn

variable {x y z : Expr} {a b c : A.Section}

theorem StableConv.raw (h : StableConv D Γ T x y) : Conv D Γ.raw T x y := by
  have k := h identityEnv
  rwa [unchanged, unchanged, unchanged] at k

theorem StableConv.substFull (h : StableConv D Γ T x y) {args : List Expr} {F : Δ.ctx ⥤ Γ.ctx}
    (ρ : ∀ {i S n}, Slot Γ i S n →
      Full D Δ ((Expr.Var i).subst args) ((S.shift (i+1) 0).subst args) (n.pull F)) :
    StableConv D Δ (T.subst args) (x.subst args) (y.subst args) :=
  stableTransfer (F := F) h ⟨ρ, Or.inr (fun b => Full.weaken b)⟩

/-- Lift a raw zigzag without choosing interpretations for its intermediate
vertices. Each typed edge must preserve membership in the same fibre in
both directions. The final vertex supplies stable reflexivity. -/
theorem StableConv.ofConv {I : Type _} (R : Expr → I → Prop)
    (edge : ∀ {v w}, HasType D Γ.raw v T → HasType D Γ.raw w T → Edge D Γ.raw T v w →
      StableConv D Γ T v w ∧ ∀ i, R v i ↔ R w i)
    (h : Conv D Γ.raw T x y) (base : StableConv D Γ T y y) :
    StableConv D Γ T x y ∧ ∀ i, R x i ↔ R y i := by
  let P (G : Ctx) (U v w : Expr) := G = Γ.raw → U = T → StableConv D Γ T w w →
    StableConv D Γ T v w ∧ ∀ i, R v i ↔ R w i
  have step {G U v w z} (a : HasType D G v U)
      (e : Edge D G U v w ∨ Edge D G U w v) (k : Conv D G U w z)
      (ih : P G U w z) : P G U v z := by
    intro g u b
    subst G U
    obtain ⟨s,t⟩ := ih rfl rfl b
    cases e with
    | inl l =>
      obtain ⟨p,q⟩ := edge a k.left l
      exact ⟨fun r => (p r).trans (s r), fun i => (q i).trans (t i)⟩
    | inr l =>
      obtain ⟨p,q⟩ := edge k.left a l
      exact ⟨fun r => (p r).symm.trans (s r), fun i => (q i).symm.trans (t i)⟩
  suffices p : P Γ.raw T x y from p rfl rfl base
  apply Conv.rec (motive_1 := fun _ _ _ _ => True) (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun G U v w _ => P G U v w) (motive_4 := fun _ _ _ _ _ => True) (t := h)
  all_goals intros
  all_goals first | trivial | exact fun _ _ b => ⟨b, fun _ => Iff.rfl⟩ |
    apply step <;> first | assumption | left; assumption | right; assumption

namespace Dependent

/-- Stable comparisons extend the original computation graphs to Full inputs. -/
def EqualTerm (D : Signature) (Γ : Scope) (T : Expr) (A : Small Γ)
    (x : Expr) (a : A.Section) (y : Expr) (b : A.Section) :=
  StableConv D Γ T x y ∧ a = b

def EqualType (D : Signature) (Γ : Scope) (T : Expr) (A : Small Γ) (S : Expr) (B : Small Γ) :=
  StableConv D Γ (.Sort .zero) T S ∧ A = B

theorem Endpoint.stable (h : Endpoint D Γ T A x a y b) : EqualTerm D Γ T A x a y b :=
  ⟨fun r => endpoint h r, (endpoint_sound h).2⟩

theorem Change.stable {B} (h : Change D Γ T A S B) : EqualType D Γ T A S B :=
  ⟨fun r => changePath h r, (change_sound h).2⟩

theorem EqualType.convert {B} (h : EqualType D Γ T A S B) (d : Full D Γ e T (.tm A a)) :
    ∃ b : B.Section, Full D Γ e S (.tm B b) ∧ HEq b a := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨_,.cast k d, HEq.rfl⟩

theorem EqualType.symm {B} (h : EqualType D Γ T A S B) : EqualType D Γ S B T A :=
  ⟨fun r => (h.1 r).symm, h.2.symm⟩

theorem EqualType.trans {B U C} (h : EqualType D Γ T A S B) (k : EqualType D Γ S B U C) :
    EqualType D Γ T A U C := ⟨fun r => (h.1 r).trans (k.1 r), h.2.trans k.2⟩

theorem EqualType.beta {B : GpdFam.{1,0} A.ext} (t : Full D Γ T (.Sort .zero) (.ty A))
    (body : Full D (extend Γ T A) S (.Sort .zero) (.ty B)) (arg : Full D Γ x T (.tm A a)) :
    EqualType D Γ (.App (.Lam T S) x) (B.reindex (A.diag a))
      (S.subst [x]) (B.reindex (A.diag a)) := by
  refine ⟨?_,rfl⟩
  intro G σ r
  rw [subAct]
  exact .link (.direct (.app (.direct (.lam (full t r).raw (full body (liftEnv r)).raw))
    (full arg r).raw)) (.compute .beta)
    (.nil (instantiate (full body) r (persist (full arg) r)).raw)

theorem EqualType.pi {U B C} (h : EqualType D (extend Γ T A) S B U C)
    (t : Full D Γ T (.Sort .zero) (.ty A)) :
    EqualType D Γ (.Pi T S) (A.PiTy B) (.Pi T U) (A.PiTy C) := by
  refine ⟨?_, congrArg _ h.2⟩
  intro G σ r
  have k := h.1 (liftEnv r)
  have u := (full t r).raw
  change Conv D G (.Sort .zero) _ _
  rw [← Level.max_zero_zero]
  exact .link (.direct (.pi u k.left)) (.pi (.nil u) k) (.nil (.direct (.pi u k.right)))

theorem EqualType.sigma {U B C} (h : EqualType D (extend Γ T A) S B U C)
    (t : Full D Γ T (.Sort .zero) (.ty A)) :
    EqualType D Γ (.Sigma T S) (A.SigmaTy B) (.Sigma T U) (A.SigmaTy C) := by
  refine ⟨?_, congrArg _ h.2⟩
  intro G σ r
  have k := h.1 (liftEnv r)
  have u := (full t r).raw
  change Conv D G (.Sort .zero) _ _
  rw [← Level.max_zero_zero]
  exact .link (.direct (.sigma u k.left)) (.sigma (.nil u) k) (.nil (.direct (.sigma u k.right)))

/-- Both domains may change syntax. The right codomain must typecheck
under the new binder, independently of the comparison under the old one. -/
theorem EqualType.piDomain {R U B C} (d : EqualType D Γ T A R A)
    (h : EqualType D (extend Γ T A) S B U C)
    (r : Full D (extend Γ R A) U (.Sort .zero) (.ty C)) :
    EqualType D Γ (.Pi T S) (A.PiTy B) (.Pi R U) (A.PiTy C) := by
  refine ⟨?_, congrArg _ h.2⟩
  intro G σ ρ
  change Conv D G (.Sort .zero) _ _
  rw [← Level.max_zero_zero]
  exact Conv.pi (d.1 ρ) (h.1 (liftEnv ρ)) (full r (liftEnv ρ)).raw

/-- Both domains may change syntax. The right codomain must typecheck
under the new binder, independently of the comparison under the old one. -/
theorem EqualType.sigmaDomain {R U B C} (d : EqualType D Γ T A R A)
    (h : EqualType D (extend Γ T A) S B U C)
    (r : Full D (extend Γ R A) U (.Sort .zero) (.ty C)) :
    EqualType D Γ (.Sigma T S) (A.SigmaTy B) (.Sigma R U) (A.SigmaTy C) := by
  refine ⟨?_, congrArg _ h.2⟩
  intro G σ ρ
  change Conv D G (.Sort .zero) _ _
  rw [← Level.max_zero_zero]
  exact Conv.sigma (d.1 ρ) (h.1 (liftEnv ρ)) (full r (liftEnv ρ)).raw

theorem EqualTerm.same (d : Full D Γ x T (.tm A a)) : EqualTerm D Γ T A x a x a :=
  ⟨fun r => .nil (full d r).raw, rfl⟩

theorem EqualTerm.symm (h : EqualTerm D Γ T A x a y b) : EqualTerm D Γ T A y b x a :=
  ⟨fun r => (h.1 r).symm, h.2.symm⟩

theorem EqualTerm.trans (h : EqualTerm D Γ T A x a y b) (k : EqualTerm D Γ T A y b z c) :
    EqualTerm D Γ T A x a z c := ⟨fun r => (h.1 r).trans (k.1 r), h.2.trans k.2⟩

theorem EqualTerm.succ (h : EqualTerm D Γ .Nat (natTy Γ.ctx) x p y q) :
    EqualTerm D Γ .Nat (natTy Γ.ctx) (.Succ x) (succ p) (.Succ y) (succ q) :=
  ⟨fun r => .link (.direct (.succ (h.1 r).left)) (.succ (h.1 r))
    (.nil (.direct (.succ (h.1 r).right))), congrArg _ h.2⟩

theorem EqualType.id {w d} (t : Full D Γ T (.Sort .zero) (.ty A))
    (h : EqualTerm D Γ T A x a y b) (k : EqualTerm D Γ T A z c w d) :
    EqualType D Γ (.Id T x z) (pathTy A a c) (.Id T y w) (pathTy A b d) := by
  refine ⟨?_, by rw [h.2,k.2]⟩
  intro G σ r
  have u := (full t r).raw
  exact .link (.direct (.id u (h.1 r).left (k.1 r).left))
    (.id (.nil u) (h.1 r) (k.1 r)) (.nil (.direct (.id u (h.1 r).right (k.1 r).right)))

variable {B : GpdFam.{1,0} A.ext} {f g : Expr} {p q : (A.PiTy B).Section}

theorem EqualTerm.beta {u} {v : B.Section} (t : Full D Γ T (.Sort u) (.ty A))
    (body : Full D (extend Γ T A) e S (.tm B v)) (arg : Full D Γ x T (.tm A a)) :
    EqualTerm D Γ (S.subst [x]) (B.reindex (A.diag a))
      (.App (.Lam T e) x) (A.app B (A.lam B v) a) (e.subst [x]) (v.reindex (A.diag a)) :=
  ⟨fun r => .link (full (Full.app (.lam t body) arg) r).raw
    (by rw [subAct _ e]; exact .compute .beta) (.nil (full (body.instantiate arg) r).raw), app_lam ..⟩

theorem EqualTerm.app (h : EqualTerm D Γ (.Pi T S) (A.PiTy B) f p g q)
    (arg : Full D Γ x T (.tm A a)) :
    EqualTerm D Γ (S.subst [x]) (B.reindex (A.diag a)) (.App f x) (A.app B p a)
      (.App g x) (A.app B q a) := by
  refine ⟨?_, by rw [h.2]⟩
  intro G σ r
  rw [subAct]
  have u := (full arg r).raw
  exact .link (.direct (.app (h.1 r).left u)) (.app (h.1 r) (.nil u))
    (.nil (.direct (.app (h.1 r).right u)))

theorem EqualTerm.piEta (l : Full D Γ f (.Pi T S) (.tm (A.PiTy B) p))
    (r : Full D Γ g (.Pi T S) (.tm (A.PiTy B) q))
    (h : EqualTerm D (extend Γ T A) S B (fresh f) (A.unlam B p) (fresh g) (A.unlam B q)) :
    EqualTerm D Γ (.Pi T S) (A.PiTy B) f p g q := by
  refine ⟨?_, by rw [← A.lam_eta B p, h.2, A.lam_eta]⟩
  intro G σ ρ
  have eq (v : Expr) : act (up σ) (fresh v) = fresh (act σ v) := by
    change Expr.App (act (up σ) (v.shift 1 0)) (act (up σ) (.Var 0)) = _
    rw [pushAct, fixed _ _ (by simp [up])]
    rfl
  have k := h.1 (liftEnv ρ)
  rw [eq, eq] at k
  exact .link (full l ρ).raw (.piEta k) (.nil (full r ρ).raw)

variable {s t : (A.SigmaTy B).Section}

theorem EqualTerm.fst (h : EqualTerm D Γ (.Sigma T S) (A.SigmaTy B) f s g t) :
    EqualTerm D Γ T A (.Fst f) (A.fst B s) (.Fst g) (A.fst B t) :=
  ⟨fun ρ => .link (.direct (.fst (h.1 ρ).left)) (.fst (h.1 ρ))
    (.nil (.direct (.fst (h.1 ρ).right))), by rw [h.2]⟩

theorem EqualTerm.appArg (h : EqualTerm D Γ (.Pi T S) (A.PiTy B) f p g q)
    (k : EqualTerm D Γ T A x a y b)
    (u : StableConv D Γ (.Sort .zero) (S.subst [y]) (S.subst [x]))
    (r : Full D Γ g (.Pi T S) (.tm (A.PiTy B) q)) (v : Full D Γ y T (.tm A b)) :
    StableConv D Γ (S.subst [x]) (.App f x) (.App g y) ∧
      HEq (A.app B p a) (A.app B q b) := by
  refine ⟨?_, by rw [h.2,k.2]⟩
  intro G σ ρ
  have right := ((full (Full.app r v) ρ).castTy (u ρ)).raw
  rw [subAct] at right ⊢
  exact .link (.direct (.app (h.1 ρ).left (k.1 ρ).left))
    (.app (h.1 ρ) (k.1 ρ)) (.nil right)

theorem EqualTerm.snd (h : EqualTerm D Γ (.Sigma T S) (A.SigmaTy B) f s g t)
    (u : StableConv D Γ (.Sort .zero) (S.subst [.Fst g]) (S.subst [.Fst f]))
    (r : Full D Γ g (.Sigma T S) (.tm (A.SigmaTy B) t)) :
    StableConv D Γ (S.subst [.Fst f]) (.Snd f) (.Snd g) ∧ HEq (A.snd B s) (A.snd B t) := by
  refine ⟨?_, by rw [h.2]⟩
  intro G σ ρ
  have right := ((full (Full.snd r) ρ).castTy (u ρ)).raw
  rw [subAct] at right ⊢
  exact .link (.direct (.snd (h.1 ρ).left)) (.snd (h.1 ρ)) (.nil right)

theorem EqualTerm.sigmaEta (l : Full D Γ f (.Sigma T S) (.tm (A.SigmaTy B) s))
    (r : Full D Γ g (.Sigma T S) (.tm (A.SigmaTy B) t))
    (h : EqualTerm D Γ T A (.Fst f) (A.fst B s) (.Fst g) (A.fst B t))
    (k : StableConv D Γ (S.subst [.Fst f]) (.Snd f) (.Snd g))
    (e : HEq (A.snd B s) (A.snd B t)) :
    EqualTerm D Γ (.Sigma T S) (A.SigmaTy B) f s g t := by
  refine ⟨?_, ?_⟩
  · intro G σ ρ
    have u := k ρ
    rw [subAct] at u
    exact .link (full l ρ).raw (.sigmaEta (h.1 ρ) u) (.nil (full r ρ).raw)
  · have aux {a b : A.Section} {v : (B.reindex (A.diag a)).Section}
        {w : (B.reindex (A.diag b)).Section} (i : a = b) (j : HEq v w) :
        A.pack B a v = A.pack B b w := by cases i; cases j; rfl
    simpa only [pack_eta] using aux h.2 e

end Dependent

end

/-- Inversion reconstructs the slot meaning before any final type change. -/
theorem Full.recover_var {i} (ctx : Context D Γ) (h : HasType D Γ.raw (.Var i) T) :
    ∃ S m, Full D Γ (.Var i) S m ∧ TypeMatch D Γ.raw S T := by
  have slots : ∀ {i R}, Γ.raw[i]? = some R → ∃ n, Slot Γ i R n := by
    clear h
    induction ctx with
    | nil => simp [nil]
    | sort _ _ ih =>
      intro j R hj
      cases j with
      | zero => simp [bindSort] at hj; subst R; exact ⟨_, .code⟩
      | succ j => obtain ⟨_,k⟩ := ih (i := j) hj; exact ⟨_, .underSort k⟩
    | snoc _ _ ih =>
      intro j R hj
      cases j with
      | zero => simp [extend] at hj; subst R; exact ⟨_, .here⟩
      | succ j => obtain ⟨_,k⟩ := ih (i := j) hj; exact ⟨_, .there k⟩
  obtain ⟨_, d, c⟩ := h.invert
  generalize eq : Γ.raw = G at d
  cases d with
  | var k =>
    subst G
    obtain ⟨_,s⟩ := slots k
    exact ⟨_,_,.var s,c⟩

section

/-- The output of inversion, before interpreting the last comparison. -/
def Recovered (D : Signature) (Γ : Scope) (e T : Expr) :=
  ∃ U m, Full D Γ e U m ∧ TypeMatch D Γ.raw U T

/-- Index obligations only. No graph for a child is required as input. -/
def CodeAt (D : Signature) (Γ : Scope) (e : Expr) (u : Level) (P : Small Γ → Prop) :=
  ∀ {U m}, Full D Γ e U m → TypeMatch D Γ.raw U (.Sort u) →
    U = .Sort u ∧ ∃ A, m = .ty A ∧ P A

def TermAt (D : Signature) (Γ : Scope) (e T : Expr) (P : (A : Small Γ) → A.Section → Prop) :=
  ∀ {U m}, Full D Γ e U m → TypeMatch D Γ.raw U T →
    (U = T ∨ StableConv D Γ (.Sort .zero) U T) ∧ ∃ A a, m = .tm A a ∧ P A a

def InFamily (D : Signature) (Γ : Scope) (e T : Expr) (A : Small Γ) :=
  TermAt D Γ e T (fun B _ => B = A)

private theorem code {u P} (h : Recovered D Γ e (.Sort u)) (k : CodeAt D Γ e u P) :
    ∃ A, Full D Γ e (.Sort u) (.ty A) ∧ P A := by
  obtain ⟨_,_,d,c⟩ := h
  obtain ⟨rfl,A,rfl,p⟩ := k d c
  exact ⟨_,d,p⟩

private theorem term {P} (h : Recovered D Γ e T) (k : TermAt D Γ e T P) :
    ∃ A a, Full D Γ e T (.tm A a) ∧ P A a := by
  obtain ⟨_,_,d,c⟩ := h
  obtain ⟨u,A,a,rfl,p⟩ := k d c
  refine ⟨_,_,?_,p⟩
  cases u with
  | inl eq => rw [← eq]; exact d
  | inr s => exact .cast s d

private theorem sectionAt {A} (h : Recovered D Γ e T) (k : InFamily D Γ e T A) :
    ∃ a, Full D Γ e T (.tm A a) := by
  obtain ⟨_,_,d,rfl⟩ := term h k
  exact ⟨_,d⟩

end

def SumAt (D : Signature) (Γ : Scope) (p : Expr) :=
  ∀ T S, TermAt D Γ p (.Sigma T S) (fun C _ => ∃ (A : Small Γ) (B : GpdFam.{1,0} A.ext), C = A.SigmaTy B)

end Core

namespace Core
/-- A syntax tree annotated only with local compatibility obligations.
The binder form of application needs ordinary application premises.
For a pair, realign the component typings with the annotated sum. -/
inductive Ready (D : Signature) : Scope → Expr → Prop where
  | var : Context D Γ → Ready D Γ (.Var i)
  | nat : Ready D Γ .Nat
  | zero : Ready D Γ .Zero
  | lit : Ready D Γ (.NatLit n)
  | pi : Ready D Γ T → (∀ {u A}, Full D Γ T (.Sort u) (.ty A) → Ready D (extend Γ T A) S) →
      (∀ u, CodeAt D Γ T u fun A => ∀ v, CodeAt D (extend Γ T A) S v (fun _ => True)) →
      Ready D Γ (.Pi T S)
  | sigma : Ready D Γ T → (∀ {u A}, Full D Γ T (.Sort u) (.ty A) → Ready D (extend Γ T A) S) →
      (∀ u, CodeAt D Γ T u fun A => ∀ v, CodeAt D (extend Γ T A) S v (fun _ => True)) →
      Ready D Γ (.Sigma T S)
  | lam : Ready D Γ T → (∀ {u A}, Full D Γ T (.Sort u) (.ty A) → Ready D (extend Γ T A) e) →
      (∀ u, CodeAt D Γ T u fun A => ∀ S, TermAt D (extend Γ T A) e S (fun _ _ => True)) →
      Ready D Γ (.Lam T e)
  | app : Ready D Γ f → Ready D Γ x →
      (∀ T S, TermAt D Γ f (.Pi T S) fun C _ =>
        ∃ (A : Small Γ) (B : GpdFam.{1,0} A.ext), C = A.PiTy B ∧ InFamily D Γ x T A) →
      (∀ {G} {g T S : Expr}, Γ.raw = T :: G → f = g.shift 1 0 → x = .Var 0 →
        HasType D G g (.Pi T S) → HasType D Γ.raw f (.Pi (T.shift 1 0) (S.shift 1 1))) →
      Ready D Γ (.App f x)
  | pair : Ready D Γ R → Ready D Γ x → Ready D Γ y →
      (∀ {u T S}, Conv D Γ.raw (.Sort u) R (.Sigma T S) →
        HasType D Γ.raw x T → HasType D Γ.raw y (S.subst [x]) →
        ∃ P Q, R = .Sigma P Q ∧ HasType D Γ.raw x P ∧ HasType D Γ.raw y (Q.subst [x]) ∧
        CodeAt D Γ R u fun C => ∃ (A : Small Γ) (B : GpdFam.{1,0} A.ext), C = A.SigmaTy B ∧
          TermAt D Γ x P fun E a => ∃ b : A.Section, E = A ∧ HEq a b ∧
            InFamily D Γ y (Q.subst [x]) (B.reindex (A.diag b))) →
      Ready D Γ (.Pair R x y)
  | fst : Ready D Γ p → SumAt D Γ p → Ready D Γ (.Fst p)
  | snd : Ready D Γ p → SumAt D Γ p → Ready D Γ (.Snd p)
  | id : Ready D Γ T → Ready D Γ x → Ready D Γ y →
      (∀ u, CodeAt D Γ T u fun A => InFamily D Γ x T A ∧ InFamily D Γ y T A) →
      Ready D Γ (.Id T x y)
  | refl : Ready D Γ T → Ready D Γ x → (∀ u, CodeAt D Γ T u (InFamily D Γ x T)) →
      Ready D Γ (.Refl T x)


variable {D : Signature} {Γ : Scope} {e T : Expr}

theorem Full.recover (r : Ready D Γ e) (h : HasType D Γ.raw e T) :
    Recovered D Γ e T := by
  induction r generalizing T with
  | var ctx => exact recover_var ctx h
  | nat => exact ⟨_,_,.nat,nat_inv h⟩
  | zero =>
    obtain ⟨_,d,c⟩ := h.invert
    generalize eq : Scope.raw _ = H at d
    cases d
    subst H
    exact ⟨_,_,.zero,c⟩
  | lit =>
    obtain ⟨_,d,c⟩ := h.invert
    generalize eq : Scope.raw _ = H at d
    cases d
    subst H
    exact ⟨_,_,.lit,c⟩
  | pi _ _ k a b =>
    obtain ⟨_,_,l,r,c⟩ := pi_inv h
    obtain ⟨_,t,w⟩ := code (a l) (k _)
    obtain ⟨_,s,_⟩ := code (b t r) (w _)
    exact ⟨_,_,.pi t s,c⟩
  | sigma _ _ k a b =>
    obtain ⟨_,_,l,r,c⟩ := sigma_inv h
    obtain ⟨_,t,w⟩ := code (a l) (k _)
    obtain ⟨_,s,_⟩ := code (b t r) (w _)
    exact ⟨_,_,.sigma t s,c⟩
  | lam _ _ k a b =>
    obtain ⟨_,d,c⟩ := h.invert
    generalize eq : Scope.raw _ = H at d
    cases d with
    | lam l r =>
      subst H
      obtain ⟨_,t,w⟩ := code (a l) (k _)
      obtain ⟨_,_,s,_⟩ := term (b t r) (w _)
      exact ⟨_,_,.lam t s,c⟩
  | @app G f x _ _ k shift fn arg =>
    obtain ⟨U,d,c⟩ := h.invert
    have ordinary : ∃ A B, HasType D G.raw f (.Pi A B) ∧ HasType D G.raw x A ∧ U = B.subst [x] := by
      generalize eq : G.raw = H at d
      cases d with
      | app l r => subst H; exact ⟨_,_,l,r,rfl⟩
      | @freshApp H g A B l =>
        rw [← eq]
        refine ⟨_,_,shift eq rfl rfl l,?_,?_⟩
        · rw [eq]; exact .direct (.var (A := A) rfl)
        · exact (freshDrop U).symm
    obtain ⟨_,_,l,r,rfl⟩ := ordinary
    obtain ⟨_,_,t,_,_,rfl,w⟩ := term (fn l) (k _ _)
    obtain ⟨_,s⟩ := sectionAt (arg r) w
    exact ⟨_,_,.app t s,c⟩
  | pair _ _ _ k ty a b =>
    obtain ⟨_,d,c⟩ := h.invert
    generalize eq : Scope.raw _ = H at d
    cases d with
    | pair l p r s =>
      subst H
      obtain ⟨_,_,rfl,r,s,w⟩ := k p r s
      obtain ⟨_,t,_,_,rfl,v⟩ := code (ty l) w
      obtain ⟨_,_,i,_,eq,j,z⟩ := term (a r) v
      cases eq
      cases j
      obtain ⟨_,y⟩ := sectionAt (b s) z
      exact ⟨_,_,.pair t i y,c⟩
  | fst _ k a =>
    obtain ⟨_,d,c⟩ := h.invert
    generalize eq : Scope.raw _ = H at d
    cases d with
    | fst l =>
      subst H
      obtain ⟨_,_,t,_,_,rfl⟩ := term (a l) (k _ _)
      exact ⟨_,_,.fst t,c⟩
  | snd _ k a =>
    obtain ⟨_,d,c⟩ := h.invert
    generalize eq : Scope.raw _ = H at d
    cases d with
    | snd l =>
      subst H
      obtain ⟨_,_,t,_,_,rfl⟩ := term (a l) (k _ _)
      exact ⟨_,_,.snd t,c⟩
  | id _ _ _ k ty a b =>
    obtain ⟨_,l,r,s,c⟩ := id_inv h
    obtain ⟨_,t,v,w⟩ := code (ty l) (k _)
    obtain ⟨_,i⟩ := sectionAt (a r) v
    obtain ⟨_,j⟩ := sectionAt (b s) w
    exact ⟨_,_,.id t i j,c⟩
  | refl _ _ k ty a =>
    obtain ⟨_,d,c⟩ := h.invert
    generalize eq : Scope.raw _ = H at d
    cases d with
    | refl l r =>
      subst H
      obtain ⟨_,t,v⟩ := code (ty l) (k _)
      obtain ⟨_,i⟩ := sectionAt (a r) v
      exact ⟨_,_,.refl t i,c⟩

theorem Full.recoverAt {A} (r : Ready D Γ e) (h : HasType D Γ.raw e T)
    (k : InFamily D Γ e T A) : ∃ a, Full D Γ e T (.tm A a) :=
  sectionAt (recover r h) k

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
    let C := ((b.den V).reindex (a.den V).proj).reindex ((a.den V).Id v).proj
    have m : Denotes D (telescope Γ (a.raw X) x (a.den V) v)
        ((b.raw X).shift 2 0) (.Sort .zero) (.ty C) := by
      rw [← shifts _ 1 0 0 (by omega)]
      exact weaken (weaken u)
    have d := Full.pathRec (Γ := Γ) (A := a.den V) (a := v) (c := w) (C := C) (z := z) (.ofDenotes t) (.ofDenotes hv) (.ofDenotes m)
      (by rw [constantJ]; exact hw) (.ofDenotes hv) p
    rw [constantJ] at d
    exact ⟨_,d⟩
  | escape b _ ih =>
    obtain ⟨v,hv⟩ := ih h
    have t := smallFormation h b
    have k := Full.emptyRec h.valid (.ofDenotes (weaken t)) hv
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
    have d := Full.natRec (Γ := Γ) (C := (b.den V).reindex (natTy Γ.ctx).proj)
      (z := z) (s := s) (b := v) (t := w) (.ofDenotes m)
      (by rw [dropArg]; exact hv) (by rw [constantStep]; exact hw) hk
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

private def emptySig : Signature := { universes := 0, arity := fun _ => none, typeAt := fun _ _ => .Nat, bodyAt := fun _ _ => none }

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
