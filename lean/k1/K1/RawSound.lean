import K1.Raw
import K1.RawSubst

namespace K1.Raw

open Gpd.Interp.Test.Spine

def At (n : Nat) (A B x y : Expr) :=
  ∃ R, Decodes n A R ∧ Decodes n B R ∧ R [] x y

/-- Bound the types stored in the environment, independently of the
levels used to type the term. -/
inductive Fits (k : Nat) : Ctx → Env → Env → Prop where
  | nil : Fits k [] ρ σ
  | cons : Fits k G ρ σ → At k (inst ρ A) (inst σ A) a b →
      Fits k (A :: G) (push a ρ) (push b σ)

def Sound (G : Ctx) (x A : Expr) :=
  ∀ k, ∃ n, ∀ {ρ σ}, Fits k G ρ σ → At n (inst ρ A) (inst σ A) (inst ρ x) (inst σ x)

variable {G : Ctx} {A B C x y f b : Expr} {ρ σ : Env} {n k m : Nat}
  {R D : Tree} {F : Expr → Tree} {u v : Level}

theorem At.lift (t : At n A B x y) (h : n ≤ m) : At m A B x y := by
  obtain ⟨R,a,b,r⟩ := t
  exact ⟨R,liftCode a h,liftCode b h,r⟩

theorem At.symm (t : At n A B x y) : At n B A y x := by
  obtain ⟨R,a,b,r⟩ := t
  exact ⟨R,b,a,(stable a).symm r⟩

theorem At.left (t : At n A B x y) : At n A A x x := by
  obtain ⟨R,a,_,r⟩ := t
  exact ⟨R,a,a,(stable a).leftSelf r⟩

theorem Fits.left (h : Fits k G ρ σ) : Fits k G ρ ρ := by
  induction h with
  | nil => exact .nil
  | cons _ t ih => exact .cons ih t.left

theorem Fits.lift (h : Fits k G ρ σ) (l : k ≤ m) : Fits m G ρ σ := by
  induction h with
  | nil => exact .nil
  | cons _ t ih => exact .cons ih (t.lift l)

theorem Fits.lookup (h : Fits k G ρ σ) {i} (e : G[i]? = some A) :
    At k (inst ρ (A.shift (i+1) 0)) (inst σ (A.shift (i+1) 0)) (ρ i) (σ i) := by
  rw [inst_shift, inst_shift]
  induction h generalizing i with
  | nil => simp at e
  | cons _ t ih =>
    cases i with
    | zero => simp at e; subst A; exact t
    | succ i =>
      simp at e
      simpa only [Nat.add_assoc, push] using ih e

theorem Sound.var {i} (e : G[i]? = some A) : Sound G (.Var i) (A.shift (i+1) 0) := by
  intro k
  refine ⟨k, fun h => ?_⟩
  rw [inst_var, inst_var]
  exact h.lookup e

theorem At.sort (t : At n (.Sort u) (.Sort u) x y) : universeRel (rank u) x y := by
  obtain ⟨_,a,_,r⟩ := t
  cases a with
  | step s => cases s
  | sort => exact r

theorem Sound.type (t : Sound G A (.Sort u)) (h : Fits k G ρ σ) :
    universeRel (rank u) (inst ρ A) (inst σ A) := by
  obtain ⟨_,p⟩ := t k
  exact At.sort (u := u) (p h)

theorem soundType (p : ∀ {k ρ σ}, Fits k G ρ σ →
    universeRel (rank u) (inst ρ A) (inst σ A)) : Sound G A (.Sort u) :=
  fun _ => ⟨rank u + 1, fun h =>
    ⟨leaf (universeRel (rank u)), .sort (u := u) (Nat.lt_succ_self _),
      .sort (u := u) (Nat.lt_succ_self _), p h⟩⟩

theorem Sound.sort : Sound G (.Sort u) (.Sort u.succ) := by
  apply soundType
  intro k ρ σ _
  have lt : rank u < rank u.succ := by simp [rank, Level.eval_succ]
  exact universe_iff.mpr ⟨_,.sort (u := u) lt,.sort (u := u) lt⟩

/-- Read the unique interpretation pointwise. No choice of a family
of witnesses is needed, including at unrealized arguments. -/
def readTree (n : Nat) (A : Expr) : Tree :=
  fun t x y => ∃ R, Decodes n A R ∧ R t x y

theorem read_eq (a : Decodes n A R) : readTree n A = R := by
  funext t x y
  apply propext
  refine ⟨?_,fun r => ⟨_,a,r⟩⟩
  rintro ⟨_,b,r⟩
  cases unique a b
  exact r

theorem family (d : Decodes n A D)
    (p : ∀ a b, D [] a b → universeRel n (B.subst [a]) (C.subst [b])) :
    ∃ F : Expr → Tree, (∀ a, D [] a a → Decodes n (B.subst [a]) (F a)) ∧
      (∀ a, D [] a a → Decodes n (C.subst [a]) (F a)) ∧
      (∀ a b, D [] a b → F a = F b) := by
  refine ⟨fun a => readTree n (B.subst [a]), ?_, ?_, ?_⟩
  · intro a h
    obtain ⟨_,l,_⟩ := universe_iff.mp (p a a h)
    simp only [read_eq l]; exact l
  · intro a h
    obtain ⟨_,l,r⟩ := universe_iff.mp (p a a h)
    simp only [read_eq l]; exact r
  · intro a b h
    obtain ⟨_,l,r⟩ := universe_iff.mp (p a b h)
    obtain ⟨_,t,s⟩ := universe_iff.mp (p b b ((stable d).leftSelf ((stable d).symm h)))
    simp only [read_eq l, read_eq t, unique r s]

theorem Sound.binders (a : Sound G A (.Sort u)) (b : Sound (A :: G) B (.Sort v)) :
    Sound G (.Pi A B) (.Sort (u.max v)) ∧ Sound G (.Sigma A B) (.Sort (u.max v)) := by
  have e : rank (u.max v) = max (rank u) (rank v) := Level.eval_max _ _ _
  constructor <;> apply soundType <;> intro k ρ σ h <;> rw [e]
  all_goals
    obtain ⟨D,l,r⟩ := universe_iff.mp (a.type h)
    have d := liftCode l (Nat.le_max_left _ (rank v))
    have c := liftCode r (Nat.le_max_left _ (rank v))
    obtain ⟨F,p,q,t⟩ := family (B := inst ρ B 1) (C := inst σ B 1) d (by
      intro x y z
      rw [inst_body, inst_body]
      have g := h.lift (Nat.le_max_left k (rank u))
      have w := At.lift (n := rank u) ⟨D,l,r,z⟩ (Nat.le_max_right k _)
      obtain ⟨T,i,j⟩ := universe_iff.mp (b.type (.cons g w))
      exact universe_iff.mpr ⟨T,liftCode i (Nat.le_max_right _ _),liftCode j (Nat.le_max_right _ _)⟩)
  · exact universe_iff.mpr ⟨fnTree D F,.pi d p t,.pi c q t⟩
  · exact universe_iff.mpr ⟨pairTree D F,.sigma d p t,.sigma c q t⟩

theorem Sound.lam (a : Sound G A (.Sort u)) (t : Sound (A :: G) b B) :
    Sound G (.Lam A b) (.Pi A B) := by
  intro k
  obtain ⟨m,p⟩ := t (max k (rank u))
  refine ⟨max (rank u) m, fun {ρ σ} h => ?_⟩
  obtain ⟨D,l,r⟩ := universe_iff.mp (a.type h)
  have d := liftCode l (Nat.le_max_left _ m)
  have c := liftCode r (Nat.le_max_left _ m)
  have body (x y) (z : D [] x y) :
      At (max (rank u) m) ((inst ρ B 1).subst [x]) ((inst σ B 1).subst [y])
        ((inst ρ b 1).subst [x]) ((inst σ b 1).subst [y]) := by
    rw [inst_body, inst_body, inst_body, inst_body]
    exact (p (.cons (h.lift (Nat.le_max_left _ _))
      (At.lift (n := rank u) ⟨D,l,r,z⟩ (Nat.le_max_right _ _)))).lift (Nat.le_max_right _ _)
  obtain ⟨F,i,j,e⟩ := family (B := inst ρ B 1) (C := inst σ B 1) d (by
    intro x y z
    obtain ⟨T,s,w,_⟩ := body x y z
    exact universe_iff.mpr ⟨T,s,w⟩)
  refine ⟨fnTree D F,.pi d i e,.pi c j e,?_⟩
  intro x y z
  obtain ⟨T,s,_,w⟩ := body x y z
  have q := i x ((stable l).leftSelf z)
  cases unique q s
  exact ((stable q).step .beta).mpr (((stable q).right .beta).mpr w)

theorem domain {r s : Rel} {E : Tree} {H : Expr → Tree}
    (e : node r D F = node s E H) : D = E :=
  funext fun t => congrFun e (none :: t)

private theorem fiber {r s : Rel} {H : Expr → Tree}
    (e : node r D F = node s D H) (a : D [] x x) : F x = H x := by
  funext t p q
  have h := congrFun (congrFun (congrFun e (some x :: t)) p) q
  simpa only [node, a, true_and] using h

theorem At.app {C E g} (fok : At n (.Pi A B) (.Pi C E) f g) (a : At m A C x y) :
    At n (B.subst [x]) (E.subst [y]) (.App f x) (.App g y) := by
  obtain ⟨_,l,r,t⟩ := fok
  cases l with
  | step s => cases s
  | pi d i e =>
    generalize h : fnTree _ _ = T at r
    cases r with
    | step s => cases s
    | pi c j _ =>
      cases domain h
      obtain ⟨_,w,_,z⟩ := a
      cases unique d w
      have xx := (stable d).leftSelf z
      have yy := (stable d).leftSelf ((stable d).symm z)
      refine ⟨_,i x xx,?_,t x y z⟩
      rw [e x y z, fiber h yy]
      exact j y yy

theorem Sound.app (t : Sound G f (.Pi A B)) (a : Sound G x A) :
    Sound G (.App f x) (B.subst [x]) := by
  intro k
  obtain ⟨n,p⟩ := t k
  obtain ⟨_,q⟩ := a k
  refine ⟨n, fun h => ?_⟩
  rw [inst_subst, inst_subst, ← inst_body, ← inst_body]
  exact At.app (p h) (q h)

theorem Sound.fresh (t : Sound G f (.Pi A B)) : Sound (A :: G) (K1.fresh f) B := by
  intro k
  obtain ⟨n,p⟩ := t k
  refine ⟨n, fun h => ?_⟩
  cases h with
  | cons h a =>
    rw [inst_fresh, inst_fresh, ← inst_body, ← inst_body]
    exact At.app (p h) a

theorem At.projections {C E p q} (w : At n (.Sigma A B) (.Sigma C E) p q) :
    At n A C (.Fst p) (.Fst q) ∧
    At n (B.subst [.Fst p]) (E.subst [.Fst q]) (.Snd p) (.Snd q) := by
  obtain ⟨_,l,r,t⟩ := w
  cases l with
  | step s => cases s
  | sigma d i e =>
    generalize h : pairTree _ _ = T at r
    cases r with
    | step s => cases s
    | sigma c j _ =>
      cases domain h
      have xx := (stable d).leftSelf t.1
      have yy := (stable d).leftSelf ((stable d).symm t.1)
      refine ⟨⟨_,d,c,t.1⟩,_,i _ xx,?_,t.2⟩
      rw [e _ _ t.1, fiber h yy]
      exact j _ yy

theorem Sound.fst (p : Sound G x (.Sigma A B)) : Sound G (.Fst x) A := by
  intro k
  obtain ⟨n,w⟩ := p k
  exact ⟨n,fun h => (At.projections (w h)).1⟩

theorem Sound.snd (p : Sound G x (.Sigma A B)) : Sound G (.Snd x) (B.subst [.Fst x]) := by
  intro k
  obtain ⟨n,w⟩ := p k
  refine ⟨n,fun h => ?_⟩
  rw [inst_subst, inst_subst, ← inst_body, ← inst_body]
  exact (At.projections (w h)).2

/-- The only conversions used by Direct and HasType are between types. -/
def Agree (G : Ctx) (u : Level) (A B : Expr) :=
  ∀ {k ρ σ}, Fits k G ρ σ → universeRel (rank u) (inst ρ A) (inst σ B)

theorem Fits.symm (h : Fits k G ρ σ) : Fits k G σ ρ := by
  induction h with
  | nil => exact .nil
  | cons _ t ih => exact .cons ih t.symm

theorem Agree.symm (a : Agree G u A B) : Agree G u B A :=
  fun h => (stableUniverse _).symm (a h.symm)

theorem Sound.change (t : Sound G x A) (e : Agree G u A B) : Sound G x B := by
  intro k
  obtain ⟨_,p⟩ := t k
  refine ⟨rank u, fun h => ?_⟩
  obtain ⟨_,a,_,r⟩ := p h
  obtain ⟨_,b,l⟩ := universe_iff.mp (e h.left)
  obtain ⟨_,c,s⟩ := universe_iff.mp (e h)
  cases unique a b
  cases unique a c
  exact ⟨_,l,s,r⟩

theorem Sound.pair {T} (e : Agree G u T (.Sigma A B)) (a : Sound G x A)
    (t : Sound G y (B.subst [x])) : Sound G (.Pair T x y) T := by
  intro k
  obtain ⟨_,p⟩ := a k
  obtain ⟨_,q⟩ := t k
  refine ⟨rank u, fun {ρ σ} h => ?_⟩
  obtain ⟨_,l,r⟩ := universe_iff.mp (e h)
  obtain ⟨_,w,c⟩ := universe_iff.mp (e h.left)
  cases unique l w
  refine ⟨_,l,?_,?_⟩
  · obtain ⟨_,i,j⟩ := universe_iff.mp (e.symm h)
    cases unique c i
    exact j
  change Decodes (rank u) (.Sigma (inst ρ A) (inst ρ B 1)) _ at c
  cases c with
  | step s => cases s
  | sigma d i f =>
    obtain ⟨_,b,_,z⟩ := p h
    cases unique d b
    have s := q h
    rw [inst_subst, ← inst_body] at s
    obtain ⟨_,b',_,z'⟩ := s
    have g := i _ ((stable d).leftSelf z)
    cases unique g b'
    have o := stable d
    refine ⟨(o.step .fst).mpr ((o.right .fst).mpr z),?_⟩
    dsimp only
    rw [f (.Fst (inst ρ (.Pair T x y))) _ ((o.step .fst).mpr (o.leftSelf z))]
    exact ((stable g).step .snd).mpr (((stable g).right .snd).mpr z')

theorem Sound.empty {t} (p : Sound G t (.Empty u)) (h : Fits k G ρ σ) : False := by
  obtain ⟨_,q⟩ := p k
  obtain ⟨_,a,_,z⟩ := q h
  change Decodes _ (.Empty u) _ at a
  cases a with
  | step s => cases s
  | empty => exact z

theorem Sound.consistent {t} (p : Sound [] t (.Empty u)) : False :=
  p.empty (k := 0) (ρ := Expr.Var) (σ := Expr.Var) .nil

theorem Sound.identities (a : Sound G A (.Sort u)) (s : Sound G x A) (t : Sound G y A) :
    Sound G (.Id A x y) (.Sort u) ∧ Sound G (.SEq A x y) (.Sort u) := by
  constructor <;> apply soundType <;> intro k ρ σ h
  all_goals
    obtain ⟨D,l,r⟩ := universe_iff.mp (a.type h)
    obtain ⟨_,p⟩ := s k
    obtain ⟨_,q⟩ := t k
    obtain ⟨_,i,_,z⟩ := p h
    obtain ⟨_,j,_,w⟩ := q h
    cases unique l i
    cases unique l j
    have d := stable l
    have e : D [] (inst ρ x) (inst ρ y) = D [] (inst σ x) (inst σ y) :=
      propext ⟨fun b => d.trans (d.symm z) (d.trans b w),
        fun b => d.trans z (d.trans b (d.symm w))⟩
  · refine universe_iff.mpr ⟨_,.id l,?_⟩
    have o := d.based z
    unfold inst at e o
    rw [e,o]
    exact .id r
  · refine universe_iff.mpr ⟨_,.seq l,?_⟩
    unfold inst at e; rw [e]
    exact .seq r

theorem Sound.refl (s : Sound G x A) :
    Sound G (.Refl A x) (.Id A x x) ∧ Sound G (.SRefl A x) (.SEq A x x) := by
  constructor <;> intro k <;> obtain ⟨n,p⟩ := s k <;> refine ⟨n,fun {ρ σ} h => ?_⟩
  all_goals
    obtain ⟨D,l,r,z⟩ := p h
    have d := stable l
    have e : D [] (inst ρ x) (inst ρ x) = D [] (inst σ x) (inst σ x) :=
      propext ⟨fun _ => d.leftSelf (d.symm z),fun _ => d.leftSelf z⟩
  · refine ⟨_,.id l,?_,d.leftSelf z,⟨_,_,.done ?_,d.leftSelf z⟩,⟨_,_,.done ?_,z⟩⟩
    · have o := d.based z
      unfold inst at e o
      rw [e,o]; exact .id r
    all_goals intro _ t; cases t
  · refine ⟨_,.seq l,?_,d.leftSelf z⟩
    unfold inst at e; rw [e]; exact .seq r

theorem Sound.pack (s : Sound G x A) : Sound G (.MkSquash A x) (.Squash A) := by
  intro k
  obtain ⟨n,p⟩ := s k
  refine ⟨n,fun h => ?_⟩
  obtain ⟨D,l,r,z⟩ := p h
  have d := stable l
  refine ⟨_,.squash l,.squash r,⟨_,_,.done ?_,d.leftSelf z⟩,
    ⟨_,_,.done ?_,d.leftSelf (d.symm z)⟩⟩ <;> intro _ t <;> cases t

theorem Sound.unpack (s : Sound G x (.Squash (.Empty u))) (h : Fits k G ρ σ) : False := by
  obtain ⟨_,p⟩ := s k
  obtain ⟨_,l,_,z⟩ := p h
  change Decodes _ (.Squash (.Empty u)) _ at l
  cases l with
  | step t => cases t
  | squash a =>
    cases a with
    | step t => cases t
    | empty =>
      obtain ⟨_,_,_,w⟩ := z.1
      exact w

theorem Sound.succ (t : Sound G x .Nat) : Sound G (.Succ x) .Nat := by
  intro k
  obtain ⟨n,p⟩ := t k
  refine ⟨n,fun h => ?_⟩
  obtain ⟨_,l,_,z⟩ := p h
  change Decodes _ .Nat _ at l
  cases l with
  | step t => cases t
  | nat =>
    obtain ⟨i,a,b⟩ := z
    exact ⟨_,.nat,.nat,i+1,.succ a,.succ b⟩

end K1.Raw
