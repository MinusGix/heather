import K1.RawOpenSound

namespace K1.RawOpen

open Gpd.Interp.Test.Spine
open Raw (Env inst push inst_body inst_fresh inst_shift inst_subst inst_var)

variable {G H : Ctx} {A B C E x y p b m s : Expr} {ρ σ : Env} {n k : Nat} {i : Num}
  {R : Tree} {u v : Level}

theorem At.cast {i : Nat} (t : At n A B x y) (l : universeRel i A C) (r : universeRel i B E) :
    At i C E x y := by
  obtain ⟨_,a,c⟩ := universe_iff.mp l
  obtain ⟨_,d,e⟩ := universe_iff.mp r
  obtain ⟨_,f,g,z⟩ := t
  cases unique f a
  cases unique g d
  exact ⟨_,c,e,z⟩

theorem transportJ (d : Stable (R [])) (w : path p) (z : R [] b y) :
    R [] (.J m b p) y := by
  obtain ⟨C,a,h⟩ := w
  generalize eq : Expr.Refl C a = t at h
  induction h with
  | done => cases eq; exact (d.step .j).mpr z
  | more s _ ih => exact (d.step (.path s)).mpr (ih eq)

private theorem identDom {D E : Tree} {z w} (e : ident D x y = ident E z w) : D = E :=
  funext fun t => congrFun e (some .Nat :: t)

theorem targetAt {z w} (t : At n (.Id A x y) (.Id C z w) p b) : At n A C y w := by
  obtain ⟨_,l,r,_⟩ := t
  cases l with
  | dark opaqueHead => cases opaqueHead
  | step e => cases e
  | id a _ yy =>
    generalize eq : ident _ _ _ = T at r
    cases r with
    | dark opaqueHead => cases opaqueHead
    | step e => cases e
    | id c _ ww =>
      cases identDom eq
      have h := congrFun eq [none]
      have u := congrFun (congrFun h (.Refl .Nat w)) .Nat
      simp only [ident,List.isEmpty,if_true,Expr.Refl.injEq,true_and,exists_eq_left] at u
      obtain ⟨_,rfl,v⟩ := u.mpr ⟨_,rfl,ww⟩
      exact ⟨_,a,c,v⟩

theorem motive {z q} (j : JScope G A x H)
    (t : Sound H (K1.fresh (K1.fresh m)) (.Sort v)) (h : Fits k G ρ σ)
    (w : At n (.Id (inst ρ A) (inst ρ x) y) (.Id (inst σ A) (inst σ x) z) p q) :
    universeRel (rank v) (.App (.App (inst ρ m) y) p) (.App (.App (inst σ m) z) q) := by
  cases j
  have e (τ : Env) (c : Expr) : inst (push c τ) (.Id (A.shift 1 0) (x.shift 1 0) (.Var 0)) =
      .Id (inst τ A) (inst τ x) c := by
    change Expr.Id (inst _ (A.shift 1 0)) (inst _ (x.shift 1 0)) (inst _ (.Var 0)) = _
    rw [inst_shift, inst_shift, inst_var]
    rfl
  have g := Fits.cons (A := A) (h.lift (Nat.le_max_left k n))
    ((targetAt w).lift (Nat.le_max_right k n))
  rw [← e,← e σ] at w
  have out := t.type (.cons g (w.lift (Nat.le_max_right _ _)))
  rwa [inst_fresh, inst_fresh, inst_fresh, inst_fresh] at out

theorem motiveJ (j : JScope G A x H)
    (t : Sound H (K1.fresh (K1.fresh m)) (.Sort v)) (h : Fits k G ρ ρ)
    (w : At n (inst ρ (.Id A x y)) (inst ρ (.Id A x y)) (inst ρ p) (inst ρ p))
    (l : path (inst ρ p)) :
    universeRel (rank v) (inst ρ (.App (.App m x) (.Refl A x))) (inst ρ (.App (.App m y) p)) := by
  obtain ⟨_,d,_,z⟩ := w
  change Decodes n (.Id (inst ρ A) (inst ρ x) (inst ρ y)) _ at d
  cases d with
  | dark opaqueHead => cases opaqueHead
  | step e => cases e
  | id a _ yy =>
    rcases z with z|z
    · have s := stable a
      have xx := s.leftSelf z.1
      apply motive (n := n) (y := inst ρ x) (z := inst ρ y) j t h
      refine ⟨_,.id a xx xx,?_,.inl ⟨xx,⟨_,_,.done (by intro _ e; cases e)⟩,l⟩⟩
      rw [s.identEq xx z.1]
      exact .id a xx yy
    · exact (z.1.noPath l).elim

theorem Sound.j (w : Sound G p (.Id A x y)) (j : JScope G A x H)
    (t : Sound H (K1.fresh (K1.fresh m)) (.Sort v))
    (a : Sound G b (.App (.App m x) (.Refl A x))) :
    Sound G (.J m b p) (.App (.App m y) p) := by
  intro k
  obtain ⟨n,q⟩ := w k
  obtain ⟨_,r⟩ := a k
  refine ⟨rank v,fun {ρ σ} h => ?_⟩
  obtain ⟨_,d,_,z⟩ := q h
  change Decodes n (.Id (inst ρ A) (inst ρ x) (inst ρ y)) _ at d
  cases d with
  | dark opaqueHead => cases opaqueHead
  | step e => cases e
  | id =>
    rcases z with ⟨_,l,u⟩|⟨l,u,_⟩
    · have c := motiveJ j t h.left (q h.left) l
      have e := motiveJ j t h.symm.left (q h.symm.left) u
      obtain ⟨R,i,o,z⟩ := (r h).cast c e
      exact ⟨R,i,o,transportJ (stable i) l
        ((stable i).symm (transportJ (stable i) u ((stable i).symm z)))⟩
    · obtain ⟨_,i,o⟩ := universe_iff.mp
        (motive (y := inst ρ y) (z := inst σ y) j t h (q h))
      exact ⟨_,i,o,neutral i
        (l.frame (F := fun p => .J (inst ρ m) (inst ρ b) p) .path .j)
        (u.frame (F := fun p => .J (inst σ m) (inst σ b) p) .path .j)
        (l.noVarFrame (F := fun p => .J (inst ρ m) (inst ρ b) p) .path .j (by intros; intro eq; cases eq))
        (u.noVarFrame (F := fun p => .J (inst σ m) (inst σ b) p) .path .j (by intros; intro eq; cases eq))⟩

theorem Sound.squashCase (w : Sound G p (.Squash A))
    (t : Sound (.Squash A :: G) (K1.fresh m) (.Sort v))  :
    Sound G (.ElimSquash m b p) (.Squash (.App m p)) := by
  intro k
  obtain ⟨j,q⟩ := w k
  refine ⟨rank v,fun h => ?_⟩
  have e := t.type (.cons (h.lift (Nat.le_max_left k j)) ((q h).lift (Nat.le_max_right k j)))
  rw [inst_fresh, inst_fresh] at e
  obtain ⟨_,l,o⟩ := universe_iff.mp e
  exact ⟨_,.squash l,.squash o,trivial⟩

private inductive Red : Expr → Expr → Prop where
  | done : Red a a
  | more : Step bare a b' → Red b' c → Red a c

private theorem redLeft (r : Red x y) (d : Stable (R [])) (t : R [] y b) : R [] x b := by
  induction r with
  | done => exact t
  | more e _ ih => exact (d.step e).mpr (ih t)

private theorem zeroRed (z : Number x .base) : Red (.ElimNat m b s x) b := by
  generalize e : Num.base = j at z
  induction z with
  | zero => exact .more .zero .done
  | @lit n => cases n <;> cases e; exact .more .litZero .done
  | dark => cases e
  | succ => cases e
  | step t _ ih => exact .more (.target t) (ih e)

private theorem succRed (z : Number x (.next i)) :
    ∃ a, Number a i ∧ Red (.ElimNat m b s x) (.App (.App s a) (.ElimNat m b s a)) := by
  generalize e : Num.next i = j at z
  induction z with
  | zero => cases e
  | @lit n => cases n <;> cases e; exact ⟨_,.lit,.more .litSucc .done⟩
  | dark => cases e
  | succ h => cases e; exact ⟨_,h,.more .succ .done⟩
  | step t _ ih =>
    obtain ⟨_,a,r⟩ := ih e
    exact ⟨_,a,.more (.target t) r⟩

private theorem unknown (z : Number x .unknown) : Neutral x := by
  generalize e : Num.unknown = j at z
  induction z with
  | zero | succ => cases e
  | @lit n => cases n <;> cases e
  | dark h => exact h.neutral
  | step t _ ih => exact (Neutral.after t).mpr (ih e)

theorem natBranch {s'} (t : At n (inst ρ (natStep m)) (inst σ (natStep m))
    (inst ρ s) (inst σ s')) (a : Number x i) (c : Number y i)
    (r : At k (.App (inst ρ m) x) (.App (inst σ m) y) A B) :
    At n (.App (inst ρ m) (.Succ x)) (.App (inst σ m) (.Succ y))
      (.App (.App (inst ρ s) x) A) (.App (.App (inst σ s') y) B) := by
  let P := Expr.Pi (fresh m) (.App (m.shift 2 0) (.Succ (.Var 1)))
  have w := At.app (B := inst ρ P 1) (E := inst σ P 1) t
    (show At 0 .Nat .Nat x y from ⟨_,.nat,.nat,i,a,c⟩)
  rw [inst_body,inst_body] at w
  let Q := Expr.App (m.shift 2 0) (.Succ (.Var 1))
  have eq (τ : Env) (z : Expr) : inst (push z τ) P =
      .Pi (.App (inst τ m) z) (inst (push z τ) Q 1) := by
    rw [← inst_fresh]; rfl
  rw [eq,eq] at w
  have o := w.app r
  have e (τ : Env) (z f : Expr) :
      (inst (push z τ) Q 1).subst [f] = .App (inst τ m) (.Succ z) := by
    rw [inst_body]
    change Expr.App (inst _ (m.shift 2 0)) (.Succ (inst _ (.Var 1))) = _
    rw [inst_shift,inst_var]
    rfl
  rwa [e,e] at o

private theorem natMotive (h : Fits k G ρ ρ) (t : Sound (.Nat :: G) (fresh m) (.Sort v))
    (a : Number x i) (c : Number y i) :
    universeRel (rank v) (.App (inst ρ m) x) (.App (inst ρ m) y) := by
  have e := t.type (k := k) (ρ := push x ρ) (σ := push y ρ)
    (.cons h ⟨_,.nat,.nat,i,a,c⟩)
  rwa [inst_fresh, inst_fresh] at e

private theorem expand (t : At n A B x y) {a c} (l : Red a x) (r : Red c y) : At n A B a c := by
  obtain ⟨_,d,e,z⟩ := t
  have o := stable d
  exact ⟨_,d,e,redLeft l o (o.symm (redLeft r o (o.symm z)))⟩

theorem Sound.elimNat (t : Sound (.Nat :: G) (K1.fresh m) (.Sort v))
    (a : Sound G b (.App m .Zero)) (r : Sound G s (natStep m)) (w : Sound G p .Nat) :
    Sound G (.ElimNat m b s p) (.App m p) := by
  intro k
  obtain ⟨_,q⟩ := w k
  obtain ⟨_,f⟩ := a k
  obtain ⟨_,g⟩ := r k
  refine ⟨rank v,fun {ρ σ} h => ?_⟩
  have go (i : Num) (x y : Expr) (l : Number x i) (o : Number y i) :
      At (rank v) (.App (inst ρ m) x) (.App (inst σ m) y)
        (.ElimNat (inst ρ m) (inst ρ b) (inst ρ s) x)
        (.ElimNat (inst σ m) (inst σ b) (inst σ s) y) := by
    induction i generalizing x y with
    | unknown =>
      have eq := t.type (Fits.cons (A := .Nat) (a := x) (b := y) h ⟨_,.nat,.nat,_,l,o⟩)
      rw [inst_fresh,inst_fresh] at eq
      obtain ⟨_,d,e⟩ := universe_iff.mp eq
      exact ⟨_,d,e,neutral d
        ((unknown l).frame (F := fun p => .ElimNat (inst ρ m) (inst ρ b) (inst ρ s) p) .target .nat)
        ((unknown o).frame (F := fun p => .ElimNat (inst σ m) (inst σ b) (inst σ s) p) .target .nat)
        ((unknown l).noVarFrame (F := fun p => .ElimNat (inst ρ m) (inst ρ b) (inst ρ s) p) .target .nat (by intros; intro eq; cases eq))
        ((unknown o).noVarFrame (F := fun p => .ElimNat (inst σ m) (inst σ b) (inst σ s) p) .target .nat (by intros; intro eq; cases eq))⟩
    | base =>
      exact expand ((f h).cast (natMotive h.left t .zero l) (natMotive h.symm.left t .zero o))
        (zeroRed l) (zeroRed o)
    | next i ih =>
      obtain ⟨x',u,c⟩ := succRed (m := inst ρ m) (b := inst ρ b) (s := inst ρ s) l
      obtain ⟨y',j,d⟩ := succRed (m := inst σ m) (b := inst σ b) (s := inst σ s) o
      have e := natBranch (s' := s) (g h) u j (ih x' y' u j)
      exact expand (e.cast (natMotive h.left t (.succ u) l)
        (natMotive h.symm.left t (.succ j) o)) c d
  obtain ⟨_,d,_,z⟩ := q h
  change Decodes _ .Nat _ at d
  cases d with
  | dark opaqueHead => cases opaqueHead
  | step e => cases e
  | nat =>
    obtain ⟨_,l,o⟩ := z
    exact go _ _ _ l o


/-- The step type itself makes the motive respect equal numbers.
This works even when the edge gives no formation premise for m. -/
private theorem stepMotive (t : At n (inst ρ (natStep m)) (inst ρ (natStep m)) s s)
    (a : Number x i) (c : Number y i) :
    universeRel n (.App (inst ρ m) x) (.App (inst ρ m) y) := by
  let P := Expr.Pi (fresh m) (.App (m.shift 2 0) (.Succ (.Var 1)))
  have w := At.app (B := inst ρ P 1) (E := inst ρ P 1) t
    (show At 0 .Nat .Nat x y from ⟨_,.nat,.nat,i,a,c⟩)
  rw [inst_body,inst_body] at w
  obtain ⟨_,l,r,_⟩ := w
  have eq (z : Expr) : inst (push z ρ) P =
      .Pi (.App (inst ρ m) z) (inst (push z ρ) (.App (m.shift 2 0) (.Succ (.Var 1))) 1) := by
    rw [← inst_fresh]; rfl
  rw [eq] at l r
  cases l with
  | dark opaqueHead => cases opaqueHead
  | step e => cases e
  | pi d =>
    generalize h : fnTree _ _ = T at r
    cases r with
    | dark opaqueHead => cases opaqueHead
    | step e => cases e
    | pi d' =>
      cases domain h
      exact universe_iff.mpr ⟨_,d,d'⟩

theorem natComparison {b' s' m' j} (a : At j (.App (inst ρ m) .Zero)
    (.App (inst ρ m) .Zero) b b')
    (r : At n (inst ρ (natStep m)) (inst ρ (natStep m)) (inst ρ s) (inst ρ s'))
    (l : Number x i) (o : Number y i) :
    At n (.App (inst ρ m) x) (.App (inst ρ m) x)
      (.ElimNat (inst ρ m) b (inst ρ s) x) (.ElimNat m' b' (inst ρ s') y) := by
  have go (i : Num) (x y : Expr) (l : Number x i) (o : Number y i) :
      At n (.App (inst ρ m) x) (.App (inst ρ m) y)
        (.ElimNat (inst ρ m) b (inst ρ s) x) (.ElimNat m' b' (inst ρ s') y) := by
    induction i generalizing x y with
    | unknown =>
      obtain ⟨_,d,e⟩ := universe_iff.mp (stepMotive r.left l o)
      exact ⟨_,d,e,neutral d
        ((unknown l).frame (F := fun p => .ElimNat (inst ρ m) b (inst ρ s) p) .target .nat)
        ((unknown o).frame (F := fun p => .ElimNat m' b' (inst ρ s') p) .target .nat)
        ((unknown l).noVarFrame (F := fun p => .ElimNat (inst ρ m) b (inst ρ s) p) .target .nat (by intros; intro eq; cases eq))
        ((unknown o).noVarFrame (F := fun p => .ElimNat m' b' (inst ρ s') p) .target .nat (by intros; intro eq; cases eq))⟩
    | base =>
      exact expand (a.cast (stepMotive r.left .zero l) (stepMotive r.left .zero o))
        (zeroRed l) (zeroRed o)
    | next i ih =>
      obtain ⟨x',u,c⟩ := succRed (m := inst ρ m) (b := b) (s := inst ρ s) l
      obtain ⟨y',j,d⟩ := succRed (m := m') (b := b') (s := inst ρ s') o
      have e := natBranch r u j (ih x' y' u j)
      exact expand (e.cast (stepMotive r.left (.succ u) l)
        (stepMotive r.left (.succ j) o)) c d
  exact (go i x y l o).cast (stepMotive r.left l l) (stepMotive r.left o l)

end K1.RawOpen
