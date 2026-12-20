import K1.RawObserve

namespace K1.Raw

open Gpd.Interp.Test.Spine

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
  have e : D [] (inst ρ x) (inst ρ y) = D [] (inst ρ z) (inst ρ w) :=
    propext ⟨fun b => d.trans (d.symm i) (d.trans b j),
      fun b => d.trans i (d.trans b (d.symm j))⟩
  unfold inst at e
  constructor
  · refine universe_iff.mpr ⟨_,.id l,?_⟩
    have o := d.based i
    unfold inst at o
    rw [e,o]; exact .id r
  · refine universe_iff.mpr ⟨_,.seq l,?_⟩
    rw [e]; exact .seq r

theorem Link.identities (a : Related G (.Sort u) A C) (s : Related G A x z)
    (t : Related G A y w) : Link G (.Sort u) (.Id A x y) (.Id C z w) ∧
      Link G (.Sort u) (.SEq A x y) (.SEq C z w) :=
  ⟨ofType fun h => (Related.identities a s t h).1, ofType fun h => (Related.identities a s t h).2⟩

theorem Link.piEta (s : Related (A :: G) B (fresh f) (fresh g)) :
    Link G (.Pi A B) f g := by
  intro k ρ n R h d _ t
  change Decodes n (.Pi (inst ρ A) (inst ρ B 1)) _ at d
  cases d with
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

/-- For two typings of one path, both comparison endpoints lie in the
class of the original base point. Only the root relation of C is inspected. -/
def PathCoherence :=
  ∀ {G A x y p q C z w}, Conv bare G (.Id A x y) p q → Related G (.Id A x y) p q →
    HasType bare G p (.Id C z w) → Sound G p (.Id C z w) →
    ∀ {k ρ n D}, Fits k G ρ ρ → Decodes n (inst ρ C) D →
      D [] (inst ρ z) (inst ρ x) ∧ D [] (inst ρ z) (inst ρ y)

/-- A sufficient condition uses only inclusion of the two domain
relations. The two identity types need not have identical endpoints. -/
def PathDomains :=
  ∀ {G A x y p q C z w}, Conv bare G (.Id A x y) p q → Related G (.Id A x y) p q →
    HasType bare G p (.Id C z w) → Sound G p (.Id C z w) →
    ∀ {k ρ n i D E}, Fits k G ρ ρ → Decodes n (inst ρ A) D → Decodes i (inst ρ C) E →
      ∀ {a b}, D [] a b → E [] a b

theorem alignDomains {i E} (s : Related G (.Id A x y) p q) (t : Sound G p (.Id C z w))
    (h : Fits k G ρ ρ) (d : Decodes n (inst ρ A) R) (e : Decodes i (inst ρ C) E)
    (inc : ∀ {a b}, R [] a b → E [] a b) :
    E [] (inst ρ z) (inst ρ x) ∧ E [] (inst ρ z) (inst ρ y) := by
  have a := (s.2 h).get (Code.id d)
  have b := ((Related.nil t).2 h).get (Code.id e)
  have r : Based (E []) (inst ρ x) (inst ρ p) := by
    obtain ⟨_,_,l,u⟩ := a.2.1
    exact ⟨_,_,l,inc u⟩
  have o := stable e
  have zx := Based.align o b.2.1 r
  exact ⟨zx,o.trans zx (inc a.1)⟩

theorem PathDomains.coherent (dom : PathDomains) : PathCoherence := by
  intro G A x y p q C z w c s r t k ρ i E h e
  obtain ⟨_,_,d,_,_⟩ := s.2 h
  change Decodes _ (.Id (inst ρ A) (inst ρ x) (inst ρ y)) _ at d
  cases d with
  | step l => cases l
  | id a => exact alignDomains s t h a e (fun b => dom c s r t h a e b)

theorem sharedBase (s : Related G (.Id A x y) p q) (h : Fits k G ρ ρ)
    (d : Decodes n (inst ρ A) R) :
    R [] (inst ρ x) (inst ρ x) ∧ R [] (inst ρ x) (inst ρ y) := by
  have t := (s.2 h).get (Code.id d)
  exact ⟨(stable d).leftSelf t.1,t.1⟩

private theorem Based.mkAux {D : Rel} (A : Expr) (r : D z x) : Based D z (.Refl A x) :=
  ⟨_,_,.done (by intro _ st; cases st),r⟩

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
  | step st => cases st
  | id =>
    cases l with
    | step st => cases st
    | id c' =>
      obtain ⟨zx,zy⟩ := e.coherent r s.1 h c'
      have refl := Based.mkAux (A := inst ρ A) zx
      have left := (motiveJ (p := .Refl A x) (y := x) j f h
        (n := i) ⟨_,.id c',.id c',zx,refl,refl⟩).2
      have right := (motiveJ (p := p) (y := y) j f h
        (n := i) ⟨_,.id c',.id c',zy,base.2.1,base.2.1⟩).2
      obtain ⟨_,l',r'⟩ := universe_iff.mp
        ((stableUniverse _).trans ((stableUniverse _).symm left) right)
      cases unique d r'
      have a' := (t.2 h).get l'
      have st := stable d
      exact transportJ st bq.2.1.path (st.symm (transportJ st bq.2.2.path (st.symm a')))

private theorem impossibleTyping (h : ∀ {k ρ}, Fits k G ρ ρ → False) :
    Origin G x → Sound G x A ∧ Origin G x ∧ Observed G x A :=
  fun o => ⟨fun _ => ⟨0,fun g => False.elim (h g.left)⟩,o,fun g => False.elim (h g)⟩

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
  · intros; rename_i a _
    exact impossibleTyping (fun h => a.1.empty h) True.intro
  · intros; rename_i a b c
    exact ⟨(a.1.identities b.1 c.1).1,True.intro,Observed.sort (by intros; rfl)⟩
  · intros; rename_i a
    exact ⟨a.1.refl.1,True.intro,fun _ _ _ => Iff.rfl⟩
  · intros; rename_i j _ _ a b c
    exact ⟨a.1.j j b.1 c.1,⟨_,_,_,_,_,a.2.2,a.1,j,b.1⟩,Observed.j a.1 j b.1 c.2.2⟩
  · intros; rename_i a b c
    exact ⟨(a.1.identities b.1 c.1).2,True.intro,Observed.sort (by intros; rfl)⟩
  · intros; rename_i a
    exact ⟨a.1.refl.2,True.intro,fun _ _ _ => Iff.rfl⟩
  · intros; refine ⟨?_,True.intro,Observed.sort (by intros; rfl)⟩
    exact soundType fun _ => universe_iff.mpr ⟨_,.sempty,.sempty⟩
  · intros; rename_i a _
    refine impossibleTyping ?_ True.intro
    intro k ρ h
    obtain ⟨_,f⟩ := a.1 k
    obtain ⟨_,l,_,r⟩ := f h
    change Decodes _ (.SEmpty _) _ at l
    cases l with
    | step s => cases s
    | sempty => exact False.elim r
  · intros; rename_i a
    refine ⟨?_,True.intro,Observed.sort (by intros; rfl)⟩
    apply soundType
    intro k ρ σ h
    obtain ⟨_,l,r⟩ := universe_iff.mp (a.1.type h)
    exact universe_iff.mpr ⟨_,.squash l,.squash r⟩
  · intros; rename_i a
    exact ⟨a.1.pack,True.intro,fun _ _ _ => Iff.rfl⟩
  · intros; rename_i a b c
    exact ⟨a.1.squashCase b.1 c.1,True.intro,fun _ _ _ => Iff.rfl⟩
  · intros; rename_i a
    exact impossibleTyping (fun h => a.1.unpack h) True.intro
  · intros; refine ⟨?_,True.intro,Observed.sort (by intros; rfl)⟩
    exact soundType fun _ => universe_iff.mpr ⟨_,.nat,.nat⟩
  · intros; refine ⟨?_,True.intro,fun _ _ _ => Iff.rfl⟩
    exact fun _ => ⟨0,fun _ => ⟨_,.nat,.nat,0,.zero,.zero⟩⟩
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
    | step s => cases s
    | unit => exact l
  · intros; intro _origin k ρ n R _ d l _
    change Decodes _ (.Empty _) _ at d
    cases d with
    | step s => cases s
    | empty => exact l
  · intros; intro _origin k ρ n R _ d l _
    change Decodes _ (.SEmpty _) _ at d
    cases d with
    | step s => cases s
    | sempty => exact l
  · intros; intro _origin k ρ n R _ d l _
    change Decodes _ (.SEq _ _ _) _ at d
    cases d with
    | step s => cases s
    | seq => exact l
  · intros; intro _origin k ρ n R _ d l r
    change Decodes _ (.Squash _) _ at d
    cases d with
    | step s => cases s
    | squash => exact ⟨l.1,r.2⟩
  · intros; intro _origin; rename_i a; exact Link.piEta a.1
  · intros; intro _origin; rename_i a b; exact Link.sigmaEta a.1 b.1
  · intros; intro _origin; exact Link.ofSame fun _ => ⟨0,_,.nat,.nat,0,.lit,.zero⟩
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
    exact ⟨0,_,.nat,.nat,i+1,.succ l,.succ r⟩
  · intros; intro _origin; rename_i a
    intro k ρ n R h; exact (Link.projections a.1).1 h
  · intros; intro _origin; rename_i a
    intro k ρ n R h; exact (Link.projections a.1).2 h
  · intros; intro _origin; rename_i a b
    intro k ρ n R h; exact Link.app a.1 b.1 h
  · intros; intro _origin k ρ n R _ d l r
    change Decodes _ (.Id _ _ _) _ at d
    cases d with
    | step s => cases s
    | id => exact ⟨l.1,l.2.1,r.2.2⟩
  · intros; intro _origin; rename_i a; intro k ρ n R h _ _ _
    exact False.elim (a.1.1.empty h)
  · intros; intro _origin; rename_i a
    intro k ρ n R h _ _ _
    exact False.elim ((a.1.2 h).get (n := 0) .sempty)
  · intros; rename_i a b c d e f; intro o; exact Link.j e.2.2 e.1 f.1 o
  · intros; intro _origin; rename_i a b c
    intro k ρ n R h; exact Link.nat a.1 b.1 c.1 h

theorem fundamentalConv (c : Conv bare G A x y) : Related G A x y :=
  (interpretConv c).1

private theorem interpret (t : HasType bare G x A) :
    Sound G x A ∧ Origin G x ∧ Observed G x A :=
  ⟨(fundamentalConv (.nil t)).1, (interpretConv (.nil t)).2⟩

theorem fundamental (t : HasType bare G x A) : Sound G x A := (interpret t).1

theorem pathCoherence : PathCoherence := by
  intro G A x y p q C z w c s r _ k ρ n D h d
  exact Observed.coherent (interpret c.left).2.2 (interpret r).2.2 s.1 h d

/-- There is no restriction on the level annotation of Empty. -/
theorem consistent : ¬ HasType bare [] x (.Empty u) :=
  fun t => (fundamental t).consistent

theorem consistent_no_globals {D : Signature}
    (ng : ∀ i, D.arity i = none) : ¬ HasType D [] x (.Empty u) := by
  intro t
  have zero : LevelSubst D bare (fun _ => .zero) := {
    valid := fun _ => by simp [Valid, Level.Canonical, Level.zero, Level.constant]
    inst := fun i => by have e := i.1; rw [ng] at e; contradiction
    typeAt := fun i => by have e := i.1; rw [ng] at e; contradiction
    bodyAt := fun i _ => by have e := i.1; rw [ng] at e; contradiction
  }
  exact consistent (u := u.subst (fun _ => .zero)) (t.substLevel zero)

end K1.Raw
