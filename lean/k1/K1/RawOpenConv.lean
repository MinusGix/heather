import K1.RawOpenObserve

namespace K1.RawOpen

open Gpd.Interp.Test.Spine
open Raw (Env inst push inst_body inst_fresh inst_shift inst_subst inst_var inst_step)

def Same (A x y : Expr) := ∃ n, At n A A x y

def Related (G : Ctx) (A x y : Expr) :=
  Sound G x A ∧ ∀ {k ρ}, Fits k G ρ ρ → Same (inst ρ A) (inst ρ x) (inst ρ y)

def Link (G : Ctx) (A x y : Expr) :=
  ∀ {k ρ n R}, Fits k G ρ ρ → Decodes n (inst ρ A) R →
    R [] (inst ρ x) (inst ρ x) → R [] (inst ρ y) (inst ρ y) → R [] (inst ρ x) (inst ρ y)

variable {G : Ctx} {A B C E x y z w p q f g : Expr} {ρ : Env} {n k : Nat}
  {R : Tree} {u v : Level}

theorem Same.get (s : Same A x y) (d : Decodes n A R) : R [] x y := by
  obtain ⟨_,_,a,_,t⟩ := s
  cases unique d a
  exact t

theorem Same.sort (s : Same (.Sort u) x y) : universeRel (rank u) x y := by
  obtain ⟨_,t⟩ := s
  exact t.sort

theorem Same.number (s : Same .Nat x y) : numbers x y := s.get (n := 0) .nat

theorem Related.agree (r : Related G (.Sort u) A B) : Agree G u A B :=
  fun h => (stableUniverse _).trans (r.1.type h) (Same.sort (u := u) (r.2 h.symm.left))

theorem Related.nil (t : Sound G x A) : Related G A x x := by
  refine ⟨t,fun {k ρ} h => ?_⟩
  obtain ⟨_,p⟩ := t k
  exact ⟨_,p h⟩

theorem Related.link (a : Sound G x A) (e : Link G A x y ∨ Link G A y x)
    (r : Related G A y z) : Related G A x z := by
  refine ⟨a, fun {k ρ} h => ?_⟩
  obtain ⟨_,p⟩ := a k
  obtain ⟨R,d,c,t⟩ := p h
  have s := (r.2 h).get d
  have o := stable d
  have l := o.leftSelf s
  exact ⟨_,R,d,c,o.trans (e.elim (fun i => i h d t l) (fun i => o.symm (i h d l t))) s⟩

theorem Link.ofSame (e : ∀ {k ρ}, Fits k G ρ ρ → Same (inst ρ A) (inst ρ x) (inst ρ y)) :
    Link G A x y := fun h d _ _ => (e h).get d

theorem Link.ofType (e : ∀ {k ρ}, Fits k G ρ ρ →
    universeRel (rank u) (inst ρ A) (inst ρ B)) : Link G (.Sort u) A B :=
  ofSame fun h => ⟨rank u + 1,_,.sort (u := u) (Nat.lt_succ_self _),
    .sort (u := u) (Nat.lt_succ_self _),e h⟩

theorem Related.binders (a : Related G (.Sort u) A C) (b : Related (A :: G) (.Sort v) B E) :
    ∀ {k ρ}, Fits k G ρ ρ →
      universeRel (rank (u.max v)) (inst ρ (.Pi A B)) (inst ρ (.Pi C E)) ∧
      universeRel (rank (u.max v)) (inst ρ (.Sigma A B)) (inst ρ (.Sigma C E)) := by
  intro k ρ h
  rw [show rank (u.max v) = max (rank u) (rank v) from Level.eval_max _ _ _]
  obtain ⟨D,l,r⟩ := universe_iff.mp (a.agree h)
  have d := liftCode l (Nat.le_max_left _ (rank v))
  have c := liftCode r (Nat.le_max_left _ (rank v))
  obtain ⟨F,i,j,t⟩ := family (B := inst ρ B 1) (C := inst ρ E 1) d (by
    intro x y z
    rw [inst_body, inst_body]
    have g := h.lift (Nat.le_max_left k (rank u))
    have w := At.lift (n := rank u) ⟨D,l,l,z⟩ (Nat.le_max_right k _)
    obtain ⟨T,o,s⟩ := universe_iff.mp (b.agree (.cons g w))
    exact universe_iff.mpr ⟨T,liftCode o (Nat.le_max_right _ _),liftCode s (Nat.le_max_right _ _)⟩)
  constructor
  · exact universe_iff.mpr ⟨fnTree D F,.pi d i t,.pi c j t⟩
  · exact universe_iff.mpr ⟨pairTree D F,.sigma d i t,.sigma c j t⟩

theorem Link.binders (a : Related G (.Sort u) A C) (b : Related (A :: G) (.Sort v) B E) :
    Link G (.Sort (u.max v)) (.Pi A B) (.Pi C E) ∧
    Link G (.Sort (u.max v)) (.Sigma A B) (.Sigma C E) :=
  ⟨ofType fun h => (Related.binders a b h).1, ofType fun h => (Related.binders a b h).2⟩

theorem Related.identities (a : Related G (.Sort u) A C) (s : Related G A x z)
    (t : Related G A y w) :
    ∀ {k ρ}, Fits k G ρ ρ →
      universeRel (rank u) (inst ρ (.Id A x y)) (inst ρ (.Id C z w)) ∧
      universeRel (rank u) (inst ρ (.SEq A x y)) (inst ρ (.SEq C z w)) := by
  intro k ρ h
  obtain ⟨D,l,r⟩ := universe_iff.mp (a.agree h)
  have i := (s.2 h).get l
  have j := (t.2 h).get l
  have d := stable l
  constructor
  · refine universe_iff.mpr ⟨_,.id l (d.leftSelf i) (d.leftSelf j),?_⟩
    have o := d.identEq i j
    unfold inst at o
    rw [o]; exact .id r (d.leftSelf (d.symm i)) (d.leftSelf (d.symm j))
  · exact universe_iff.mpr ⟨_,.seq l,.seq r⟩

theorem Link.identities (a : Related G (.Sort u) A C) (s : Related G A x z)
    (t : Related G A y w) : Link G (.Sort u) (.Id A x y) (.Id C z w) ∧
      Link G (.Sort u) (.SEq A x y) (.SEq C z w) :=
  ⟨ofType fun h => (Related.identities a s t h).1, ofType fun h => (Related.identities a s t h).2⟩

theorem Link.piEta (s : Related (A :: G) B (fresh f) (fresh g)) :
    Link G (.Pi A B) f g := by
  intro k ρ n R h d _ t
  change Decodes n (.Pi (inst ρ A) (inst ρ B 1)) _ at d
  cases d with
  | dark h => cases h
  | step e => cases e
  | pi a b =>
    intro x y r
    have l := (stable a).leftSelf r
    have w := s.2 (.cons (h.lift (Nat.le_max_left k n))
      (At.lift (n := n) ⟨_,a,a,l⟩ (Nat.le_max_right _ _)))
    rw [inst_fresh, inst_fresh, ← inst_body] at w
    exact (stable (b x l)).trans (w.get (b x l)) (t x y r)

theorem Link.sigmaEta (s : Related G A (.Fst p) (.Fst q))
    (t : Related G (B.subst [.Fst p]) (.Snd p) (.Snd q)) : Link G (.Sigma A B) p q := by
  intro k ρ n R h d _ _
  change Decodes n (.Sigma (inst ρ A) (inst ρ B 1)) _ at d
  cases d with
  | dark h => cases h
  | step e => cases e
  | sigma a b =>
    have l := (s.2 h).get a
    have w := t.2 h
    rw [inst_subst, ← inst_body] at w
    exact ⟨l,w.get (b _ ((stable a).leftSelf l))⟩

theorem Link.app (s : Related G (.Pi A B) f g) (t : Related G A x y) :
    Link G (B.subst [x]) (.App f x) (.App g y) := by
  apply ofSame
  intro k ρ h
  obtain ⟨_,a⟩ := s.2 h
  obtain ⟨_,b⟩ := t.2 h
  obtain ⟨_,d,_,z⟩ := At.app (B := inst ρ B 1) (E := inst ρ B 1) a b
  rw [inst_subst, ← inst_body]
  exact ⟨_,_,d,d,z⟩

theorem Link.projections (s : Related G (.Sigma A B) p q) :
    Link G A (.Fst p) (.Fst q) ∧ Link G (B.subst [.Fst p]) (.Snd p) (.Snd q) := by
  constructor <;> apply ofSame <;> intro k ρ h
  all_goals
    obtain ⟨_,a⟩ := s.2 h
    have w := At.projections (B := inst ρ B 1) (E := inst ρ B 1) a
  · exact ⟨_,w.1⟩
  · obtain ⟨_,d,_,z⟩ := w.2
    rw [inst_subst, ← inst_body]
    exact ⟨_,_,d,d,z⟩

theorem Link.nat {m m' b b' s s'} (a : Related G (.App m .Zero) b b')
    (r : Related G (natStep m) s s') (t : Related G .Nat x y) :
    Link G (.App m x) (.ElimNat m b s x) (.ElimNat m' b' s' y) := by
  apply ofSame
  intro k ρ h
  obtain ⟨_,l⟩ := a.2 h
  obtain ⟨_,d⟩ := r.2 h
  obtain ⟨_,i,j⟩ := Same.number (t.2 h)
  exact ⟨_,natComparison (m' := inst ρ m') l d i j⟩

/-- Information carried by the direct typing of the left endpoint of
an edge. A final change of type preserves the original J telescope. -/
def Origin (G : Ctx) : Expr → Prop
  | .J m _ p => ∃ C z w H v, Observed G p (.Id C z w) ∧ Sound G p (.Id C z w) ∧
      JScope G C z H ∧ Sound H (fresh (fresh m)) (.Sort v)
  | _ => True

theorem Link.j {m m' b c} (e : Observed G p (.Id A x y))
    (s : Related G (.Id A x y) p q) (t : Related G (.App (.App m x) (.Refl A x)) b c)
    (o : Origin G (.J m b p)) :
    Link G (.App (.App m y) p) (.J m b p) (.J m' c q) := by
  intro k ρ n R h d _ _
  obtain ⟨C,z,w,H,v,r,u,j,f⟩ := o
  obtain ⟨i,a⟩ := u k
  obtain ⟨_,l,_,base⟩ := a h
  change Decodes i (.Id (inst ρ C) (inst ρ z) (inst ρ w)) _ at l
  obtain ⟨_,_,g,_,bq⟩ := s.2 h
  change Decodes _ (.Id (inst ρ A) (inst ρ x) (inst ρ y)) _ at g
  cases g with
  | dark h => cases h
  | step st => cases st
  | id da xx yy =>
    rcases bq with ⟨xy,lp,lq⟩|⟨lp,lq,_⟩
    · cases l with
      | dark h => cases h
      | step st => cases st
      | id dc cc ww =>
        rcases base with ⟨zw,_,_⟩|bad
        · have transfer (a : Expr) := (e.target h da xx yy a).symm.trans (r.target h dc cc ww a)
          have st := stable dc
          have zx := st.trans zw ((transfer _).mp ((stable da).symm xy))
          have zy := st.trans zw ((transfer _).mp yy)
          have zz := st.leftSelf zw
          have left := motive (n := i) (y := inst ρ z) (z := inst ρ x)
            (p := inst ρ (.Refl C z)) (q := inst ρ (.Refl A x)) j f h
            ⟨_,.id dc zz zz,by rw [st.identEq zz zx]; exact .id dc zz (st.leftSelf (st.symm zx)),
              .inl ⟨zz,⟨_,_,.done (by intro _ s; cases s)⟩,⟨_,_,.done (by intro _ s; cases s)⟩⟩⟩
          have right := motive (n := i) (y := inst ρ z) (z := inst ρ y)
            (p := inst ρ (.Refl C z)) (q := inst ρ p) j f h
            ⟨_,.id dc zz zz,by rw [st.identEq zz zy]; exact .id dc zz (st.leftSelf (st.symm zy)),
              .inl ⟨zz,⟨_,_,.done (by intro _ s; cases s)⟩,lp⟩⟩
          obtain ⟨_,l',r'⟩ := universe_iff.mp
            ((stableUniverse _).trans ((stableUniverse _).symm left) right)
          cases unique d r'
          have a' := (t.2 h).get l'
          have sd := stable d
          exact transportJ sd lp (sd.symm (transportJ sd lq (sd.symm a')))
        · exact (bad.1.noPath lp).elim
    · exact neutral d
        (lp.frame (F := fun p => .J (inst ρ m) (inst ρ b) p) .path .j)
        (lq.frame (F := fun p => .J (inst ρ m') (inst ρ c) p) .path .j)
        (lp.noVarFrame (F := fun p => .J (inst ρ m) (inst ρ b) p) .path .j (by intros; intro eq; cases eq))
        (lq.noVarFrame (F := fun p => .J (inst ρ m') (inst ρ c) p) .path .j (by intros; intro eq; cases eq))

private theorem noVarHead {x} (h : Head x) (e : ∀ i, x ≠ .Var i) : NoVar x :=
  fun i t => e i (whnf_unique (.done h.stop) t)

private theorem elim {m E} {F : Expr → Expr → Expr} (a : Sound G x E)
    (s : Sound (E :: G) (fresh m) (.Sort v)) (d : ∀ m p, Head (F m p))
    (nv : ∀ m p i, F m p ≠ .Var i)
    (eq : ∀ ρ, inst ρ (F m x) = F (inst ρ m) (inst ρ x)) :
    Sound G (F m x) (.App m x) := by
  intro k
  obtain ⟨i,w⟩ := a k
  refine ⟨rank v,fun h => ?_⟩
  have u := s.type (.cons (h.lift (Nat.le_max_left k i)) ((w h).lift (Nat.le_max_right _ _)))
  rw [inst_fresh,inst_fresh] at u
  obtain ⟨_,l,r⟩ := universe_iff.mp u
  rw [eq,eq]
  exact ⟨_,l,r,neutral l (d _ _).neutral (d _ _).neutral
    (noVarHead (d _ _) (nv _ _)) (noVarHead (d _ _) (nv _ _))⟩

-- Conv carries the observation of its left endpoint. In the J edge
-- this and the observation saved in Origin come from smaller derivations.
set_option maxHeartbeats 3000000 in
private theorem interpretConv (t : Conv bare G A x y) :
    Related G A x y ∧ Origin G x ∧ Observed G x A := by
  apply Conv.rec
    (motive_1 := fun g e a _ => Sound g e a ∧ Origin g e ∧ Observed g e a)
    (motive_2 := fun g e a _ => Sound g e a ∧ Origin g e ∧ Observed g e a)
    (motive_3 := fun g a e b _ => Related g a e b ∧ Origin g e ∧ Observed g e a)
    (motive_4 := fun g a e b _ => Origin g e → Link g a e b) (t := t)
  · exact fun _ a => a
  · intros; rename_i a b; exact ⟨a.1.change b.1.agree,a.2.1,Observed.change a.2.2 b.1.agree⟩
  · intros; refine ⟨?_,True.intro,Observed.var (by assumption)⟩; apply Sound.var; assumption
  · intros; rename_i h; cases h.1
  · intros; refine ⟨?_,True.intro,Observed.sort (by intros; rfl)⟩; exact Sound.sort
  · intros; rename_i a b
    exact ⟨(a.1.binders b.1).1,True.intro,Observed.sort (by intros; rfl)⟩
  · intros; rename_i a b
    exact ⟨(a.1.binders b.1).2,True.intro,Observed.sort (by intros; rfl)⟩
  · intros; rename_i a b
    exact ⟨a.1.lam b.1,True.intro,Observed.lam (a.1.lam b.1) b.2.2⟩
  · intros; rename_i a
    exact ⟨a.1.fresh,True.intro,Observed.fresh a.1 a.2.2⟩
  · intros; rename_i a b
    exact ⟨a.1.app b.1,True.intro,Observed.app a.1 a.2.2 b.1⟩
  · intros; rename_i e a b
    exact ⟨Sound.pair e.1.agree a.1 b.1,True.intro,fun _ _ _ => Iff.rfl⟩
  · intros; rename_i a
    exact ⟨a.1.fst,True.intro,(Observed.projections a.1 a.2.2).1⟩
  · intros; rename_i a
    exact ⟨a.1.snd,True.intro,(Observed.projections a.1 a.2.2).2⟩
  · intros; refine ⟨?_,True.intro,Observed.sort (by intros; rfl)⟩
    exact soundType fun _ => universe_iff.mpr ⟨_,.unit,.unit⟩
  · intros; refine ⟨?_,True.intro,fun _ _ _ => Iff.rfl⟩
    exact fun _ => ⟨0,fun _ => ⟨_,.unit,.unit,True.intro⟩⟩
  · intros; refine ⟨?_,True.intro,Observed.sort (by intros; rfl)⟩
    exact soundType fun _ => universe_iff.mpr ⟨_,.empty,.empty⟩
  · intros; rename_i a b
    exact ⟨elim (F := Expr.ElimEmpty) a.1 b.1 (fun _ _ => .empty) (by intros; intro eq; cases eq) (fun _ => rfl),
      True.intro,fun _ _ _ => Iff.rfl⟩
  · intros; rename_i a b c
    exact ⟨(a.1.identities b.1 c.1).1,True.intro,Observed.sort (by intros; rfl)⟩
  · intros; rename_i a
    exact ⟨a.1.refl.1,True.intro,fun _ _ _ => Iff.rfl⟩
  · intros; rename_i j _ _ a b c
    exact ⟨a.1.j j b.1 c.1,⟨_,_,_,_,_,a.2.2,a.1,j,b.1⟩,Observed.j a.1 j b.1 a.2.2⟩
  · intros; rename_i a b c
    exact ⟨(a.1.identities b.1 c.1).2,True.intro,Observed.sort (by intros; rfl)⟩
  · intros; rename_i a
    exact ⟨a.1.refl.2,True.intro,fun _ _ _ => Iff.rfl⟩
  · intros; refine ⟨?_,True.intro,Observed.sort (by intros; rfl)⟩
    exact soundType fun _ => universe_iff.mpr ⟨_,.sempty,.sempty⟩
  · intros; rename_i a b
    exact ⟨elim (F := Expr.ElimSEmpty) a.1 b.1 (fun _ _ => .sempty) (by intros; intro eq; cases eq) (fun _ => rfl),
      True.intro,fun _ _ _ => Iff.rfl⟩
  · intros; rename_i a
    refine ⟨?_,True.intro,Observed.sort (by intros; rfl)⟩
    apply soundType
    intro k ρ σ h
    obtain ⟨_,l,r⟩ := universe_iff.mp (a.1.type h)
    exact universe_iff.mpr ⟨_,.squash l,.squash r⟩
  · intros; rename_i a
    exact ⟨a.1.pack,True.intro,fun _ _ _ => Iff.rfl⟩
  · intros; rename_i a b _
    exact ⟨a.1.squashCase b.1,True.intro,fun _ _ _ => Iff.rfl⟩
  · intros
    refine ⟨fun _ => ⟨0,fun _ => ⟨_,.empty,.empty,trivial⟩⟩,True.intro,?_⟩
    intro k ρ _ t a
    change probe (decode (.Empty _)) t a ↔ True
    rw [decode_eq (n := 0) (Code.empty (u := _))]
    exact Iff.rfl
  · intros; refine ⟨?_,True.intro,Observed.sort (by intros; rfl)⟩
    exact soundType fun _ => universe_iff.mpr ⟨_,.nat,.nat⟩
  · intros; refine ⟨?_,True.intro,fun _ _ _ => Iff.rfl⟩
    exact fun _ => ⟨0,fun _ => ⟨_,.nat,.nat,.base,.zero,.zero⟩⟩
  · intros; rename_i a
    exact ⟨a.1.succ,True.intro,fun _ _ _ => Iff.rfl⟩
  · intros; refine ⟨?_,True.intro,fun _ _ _ => Iff.rfl⟩
    exact fun _ => ⟨0,fun _ => ⟨_,.nat,.nat,_,.lit,.lit⟩⟩
  · intros; rename_i a b c d
    exact ⟨a.1.elimNat b.1 c.1 d.1,True.intro,fun _ _ _ => Iff.rfl⟩
  · intros; rename_i a; exact ⟨Related.nil a.1,a.2⟩
  · intros; rename_i a b c; exact ⟨Related.link a.1 (.inr (b c.2.1)) c.1,a.2⟩
  · intros; rename_i a b c; exact ⟨Related.link a.1 (.inl (b a.2.1)) c.1,a.2⟩
  · intros; intro _origin; rename_i e
    intro k ρ n R _ d _ r
    exact ((stable d).step (inst_step (fun _ => rfl) ρ e)).mpr r
  · intros; intro _origin; rename_i a b
    intro k ρ n R h d _ _
    obtain ⟨_,l,r⟩ := universe_iff.mp (a.1.agree h)
    cases unique d r
    exact (b.1.2 h).get l
  · intros; intro _origin k ρ n R _ d l _
    change Decodes _ (.Unit _) _ at d
    cases d with
    | dark h => cases h
    | step s => cases s
    | unit => exact l
  · intros; intro _origin k ρ n R _ d l _
    change Decodes _ (.Empty _) _ at d
    cases d with
    | dark h => cases h
    | step s => cases s
    | empty => exact l
  · intros; intro _origin k ρ n R _ d l _
    change Decodes _ (.SEmpty _) _ at d
    cases d with
    | dark h => cases h
    | step s => cases s
    | sempty => exact l
  · intros; intro _origin k ρ n R _ d l _
    change Decodes _ (.SEq _ _ _) _ at d
    cases d with
    | dark h => cases h
    | step s => cases s
    | seq => exact l
  · intros; intro _origin k ρ n R _ d l r
    change Decodes _ (.Squash _) _ at d
    cases d with
    | dark h => cases h
    | step s => cases s
    | squash => exact trivial
  · intros; intro _origin; rename_i a; exact Link.piEta a.1
  · intros; intro _origin; rename_i a b; exact Link.sigmaEta a.1 b.1
  · intros; intro _origin; exact Link.ofSame fun _ => ⟨0,_,.nat,.nat,.base,.lit,.zero⟩
  · intros; intro _origin; exact Link.ofSame fun _ => ⟨0,_,.nat,.nat,_,.lit,.succ .lit⟩
  · intros; intro _origin; rename_i a b
    intro k ρ n R h; exact (Link.binders a.1 b.1).1 h
  · intros; intro _origin; rename_i a b
    intro k ρ n R h; exact (Link.binders a.1 b.1).2 h
  · intros; intro _origin; rename_i a b c
    intro k ρ n R h; exact (Link.identities a.1 b.1 c.1).1 h
  · intros; intro _origin; rename_i a b c
    intro k ρ n R h; exact (Link.identities a.1 b.1 c.1).2 h
  · intros; intro _origin; rename_i a
    apply Link.ofType
    intro k ρ h
    obtain ⟨_,l,r⟩ := universe_iff.mp (a.1.agree h)
    exact universe_iff.mpr ⟨_,.squash l,.squash r⟩
  · intros; intro _origin; rename_i a
    apply Link.ofSame
    intro k ρ h
    obtain ⟨i,l,r⟩ := Same.number (a.1.2 h)
    exact ⟨0,_,.nat,.nat,.next i,.succ l,.succ r⟩
  · intros; intro _origin; rename_i a
    intro k ρ n R h; exact (Link.projections a.1).1 h
  · intros; intro _origin; rename_i a
    intro k ρ n R h; exact (Link.projections a.1).2 h
  · intros; intro _origin; rename_i a b
    intro k ρ n R h; exact Link.app a.1 b.1 h
  · intros; intro _origin k ρ n R _ d l r
    change Decodes _ (.Id _ _ _) _ at d
    cases d with
    | dark h => cases h
    | step s => cases s
    | id =>
      rcases l with l|l <;> rcases r with r|r
      · exact .inl ⟨l.1,l.2.1,r.2.2⟩
      · exact (r.1.noPath ⟨_,_,.done (by intro _ s; cases s)⟩).elim
      · exact (l.1.noPath ⟨_,_,.done (by intro _ s; cases s)⟩).elim
      · exact (l.1.noPath ⟨_,_,.done (by intro _ s; cases s)⟩).elim
  · intros; intro _origin k ρ n R _ d _ _
    exact neutral d Head.empty.neutral Head.empty.neutral
      (noVarHead .empty (by intros; intro eq; cases eq)) (noVarHead .empty (by intros; intro eq; cases eq))
  · intros; intro _origin k ρ n R _ d _ _
    exact neutral d Head.sempty.neutral Head.sempty.neutral
      (noVarHead .sempty (by intros; intro eq; cases eq)) (noVarHead .sempty (by intros; intro eq; cases eq))
  · intros; rename_i a b c d e f; intro o; exact Link.j e.2.2 e.1 f.1 o
  · intros; intro _origin; rename_i a b c
    intro k ρ n R h; exact Link.nat a.1 b.1 c.1 h
  · intros; exact (Bare.struct (by assumption)).elim

theorem fundamentalConv (c : Conv bare G A x y) : Related G A x y :=
  (interpretConv c).1

private theorem interpret (t : HasType bare G x A) :
    Sound G x A ∧ Origin G x ∧ Observed G x A :=
  ⟨(fundamentalConv (.nil t)).1, (interpretConv (.nil t)).2⟩

theorem fundamental (t : HasType bare G x A) : Sound G x A := (interpret t).1

end K1.RawOpen
