import K1.GpdBase
import K1.Typing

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

/-- The ambient universe also accommodates contexts with a small type variable. -/
structure Scope where
  raw : Ctx
  ctx : Groupoid.{1}

def nil : Scope := ⟨[], Univ.raiseG.{0,1} (discrete Unit)⟩
abbrev Small (Γ : Scope) := GpdFam.{1,0} Γ.ctx
abbrev sortFam (Γ : Scope) := constFam Γ.ctx Univ.U

def extend (Γ : Scope) (T : Expr) (A : Small Γ) : Scope := ⟨T :: Γ.raw, A.ext⟩
def bindSort (Γ : Scope) : Scope := ⟨.Sort .zero :: Γ.raw, (sortFam Γ).ext⟩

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

theorem typed {Γ D T} {e m} (h : Denotes D Γ e T m) : HasType D Γ.raw e T := by
  induction h with
  | var h => exact .direct (.var (lookup h))
  | sort h => exact .direct (.sort h)
  | unit h => exact .direct (.unit h)
  | empty h => exact .direct (.empty h)
  | triv h => exact .direct (.triv h)
  | nat => exact .direct .nat
  | zero => exact .direct .zero
  | lit => exact .direct .natLit
  | succ _ ih => exact .direct (.succ ih)
  | pi _ _ a b => exact .direct (.pi a b)
  | sigma _ _ a b => exact .direct (.sigma a b)
  | lam _ _ a b => exact .direct (.lam a b)
  | app _ _ f x => exact .direct (.app f x)
  | pair _ _ _ t x y => exact .direct (.pair t (.nil t) x y)
  | fst _ p => exact .direct (.fst p)
  | snd _ p => exact .direct (.snd p)
  | id _ _ _ t x y => exact .direct (.id t x y)
  | refl _ _ t x => exact .direct (.refl t x)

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
end K1.Gpd.Interp
