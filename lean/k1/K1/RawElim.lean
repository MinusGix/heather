import K1.RawSound

namespace K1.Raw

open Gpd.Interp.Test.Spine

variable {G H : Ctx} {A B C E x y p b m s : Expr} {ρ σ : Env} {n k i : Nat}
  {R : Tree} {u v : Level}

theorem At.cast (t : At n A B x y) (l : universeRel i A C) (r : universeRel i B E) :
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

theorem motiveJ (j : JScope G A x H)
    (t : Sound H (K1.fresh (K1.fresh m)) (.Sort v)) (h : Fits k G ρ ρ)
    (w : At n (inst ρ (.Id A x y)) (inst ρ (.Id A x y)) (inst ρ p) (inst ρ p)) :
    path (inst ρ p) ∧ universeRel (rank v)
      (inst ρ (.App (.App m x) (.Refl A x))) (inst ρ (.App (.App m y) p)) := by
  cases j
  obtain ⟨_,l,_,z⟩ := w
  change Decodes n (.Id (inst ρ A) (inst ρ x) (inst ρ y)) _ at l
  cases l with
  | step e => cases e
  | id a =>
    refine ⟨z.2.1.path,?_⟩
    have g := h.lift (Nat.le_max_left k n)
    have q := Fits.cons (A := A) g
      (At.lift (n := n) ⟨_,a,a,z.1⟩ (Nat.le_max_right k n))
    have r : At n
        (inst (push (inst ρ x) ρ) (.Id (A.shift 1 0) (x.shift 1 0) (.Var 0)))
        (inst (push (inst ρ y) ρ) (.Id (A.shift 1 0) (x.shift 1 0) (.Var 0)))
        (inst ρ (.Refl A x)) (inst ρ p) := by
      have eq (c : Expr) : inst (push c ρ) (.Id (A.shift 1 0) (x.shift 1 0) (.Var 0)) =
          .Id (inst ρ A) (inst ρ x) c := by
        change Expr.Id (inst _ (A.shift 1 0)) (inst _ (x.shift 1 0)) (inst _ (.Var 0)) = _
        rw [inst_shift, inst_shift, inst_var]
        rfl
      rw [eq, eq]
      have e := (stable a).leftSelf z.1
      have f := propext (Iff.intro (fun _ => z.1) (fun _ => e))
      refine ⟨_,.id a,?_,e,⟨_,_,.done ?_,e⟩,z.2.1⟩
      · rw [f]; exact .id a
      · intro _ s; cases s
    have out := t.type (.cons q (r.lift (Nat.le_max_right _ _)))
    rw [inst_fresh, inst_fresh, inst_fresh, inst_fresh] at out
    exact out

theorem Sound.j (w : Sound G p (.Id A x y)) (j : JScope G A x H)
    (t : Sound H (K1.fresh (K1.fresh m)) (.Sort v))
    (a : Sound G b (.App (.App m x) (.Refl A x))) :
    Sound G (.J m b p) (.App (.App m y) p) := by
  intro k
  obtain ⟨_,q⟩ := w k
  obtain ⟨_,r⟩ := a k
  refine ⟨rank v,fun {ρ σ} h => ?_⟩
  obtain ⟨l,c⟩ := motiveJ j t h.left (q h.left)
  obtain ⟨d,e⟩ := motiveJ j t h.symm.left (q h.symm.left)
  obtain ⟨R,i,o,z⟩ := (r h).cast c e
  exact ⟨R,i,o,transportJ (stable i) l
    ((stable i).symm (transportJ (stable i) d ((stable i).symm z)))⟩

private theorem transportPack {a} (d : Stable (R [])) (w : Whnf bare p (.MkSquash C a))
    (z : R [] (.App b a) y) : R [] (.ElimSquash m b p) y := by
  generalize eq : Expr.MkSquash C a = t at w
  induction w with
  | done => cases eq; exact (d.step .squash).mpr z
  | more s _ ih => exact (d.step (.packed s)).mpr (ih eq)

private theorem squashSide (h : Fits k G ρ ρ) (w : Sound G p (.Squash A))
    (t : Sound (.Squash A :: G) (fresh m) (.Sort v)) (r : Sound G b (squashBranch A m))
    (d : Decodes (rank v) (inst ρ (.App m p)) R) :
    packed (R []) (inst ρ (.ElimSquash m b p)) := by
  obtain ⟨j,q⟩ := w k
  obtain ⟨_,f⟩ := r k
  obtain ⟨_,l,_,z⟩ := q h
  change Decodes j (.Squash (inst ρ A)) _ at l
  cases l with
  | step s => cases s
  | squash a =>
    obtain ⟨C,x,c,e⟩ := z.1
    have arg : At j (inst ρ A) (inst ρ A) x x := ⟨_,a,a,e⟩
    have g := h.lift (Nat.le_max_left k j)
    have u : At j (inst ρ (.Squash A)) (inst ρ (.Squash A))
        (.MkSquash (inst ρ A) x) (inst ρ p) :=
      ⟨_,.squash a,.squash a,⟨_,_,.done (by intro _ s; cases s),e⟩,z.1⟩
    have eq := t.type (.cons g (u.lift (Nat.le_max_right _ _)))
    rw [inst_fresh, inst_fresh] at eq
    obtain ⟨_,i,o⟩ := universe_iff.mp eq
    cases unique d o
    let B := Expr.Squash (.App (m.shift 1 0) (.MkSquash (A.shift 1 0) (.Var 0)))
    have app := At.app (B := inst ρ B 1) (E := inst ρ B 1) (f h) arg
    rw [inst_body] at app
    have body : inst (push x ρ) B = .Squash (.App (inst ρ m) (.MkSquash (inst ρ A) x)) := by
      change Expr.Squash (.App (inst _ (m.shift 1 0)) (.MkSquash
        (inst _ (A.shift 1 0)) (inst _ (.Var 0)))) = _
      rw [inst_shift, inst_shift, inst_var]
      rfl
    rw [body] at app
    obtain ⟨_,l',_,z'⟩ := app
    have s := Code.squash i
    cases unique s l'
    exact (transportPack (stable s) (m := inst ρ m) c z').1

theorem Sound.squashCase (w : Sound G p (.Squash A))
    (t : Sound (.Squash A :: G) (K1.fresh m) (.Sort v)) (r : Sound G b (squashBranch A m)) :
    Sound G (.ElimSquash m b p) (.Squash (.App m p)) := by
  intro k
  obtain ⟨j,q⟩ := w k
  refine ⟨rank v,fun h => ?_⟩
  have e := t.type (.cons (h.lift (Nat.le_max_left k j)) ((q h).lift (Nat.le_max_right k j)))
  rw [inst_fresh, inst_fresh] at e
  obtain ⟨_,l,o⟩ := universe_iff.mp e
  exact ⟨_,.squash l,.squash o,squashSide h.left w t r l,squashSide h.symm.left w t r o⟩

private inductive Red : Expr → Expr → Prop where
  | done : Red a a
  | more : Step bare a b' → Red b' c → Red a c

private theorem redLeft (r : Red x y) (d : Stable (R [])) (t : R [] y b) : R [] x b := by
  induction r with
  | done => exact t
  | more e _ ih => exact (d.step e).mpr (ih t)

private theorem zeroRed (z : Number x 0) : Red (.ElimNat m b s x) b := by
  generalize e : 0 = j at z
  induction z with
  | zero => exact .more .zero .done
  | lit => cases e; exact .more .litZero .done
  | succ => cases e
  | step t _ ih => exact .more (.target t) (ih e)

private theorem succRed (z : Number x (i+1)) :
    ∃ a, Number a i ∧ Red (.ElimNat m b s x) (.App (.App s a) (.ElimNat m b s a)) := by
  generalize e : i+1 = j at z
  induction z with
  | zero => cases e
  | lit => cases e; exact ⟨_,.lit,.more .litSucc .done⟩
  | succ h => cases e; exact ⟨_,h,.more .succ .done⟩
  | step t _ ih =>
    obtain ⟨_,a,r⟩ := ih e
    exact ⟨_,a,.more (.target t) r⟩

/-- Relational induction for two independently reducing numerals. The
step sees the actual predecessor representatives on both sides. -/
theorem Number.elimRelated {P : Nat → Rel} (d : ∀ j, Stable (P j))
    {m' b' s' : Expr} (base : P 0 b b')
    (step : ∀ j a c r t, Number a j → Number c j → P j r t →
      P (j+1) (.App (.App s a) r) (.App (.App s' c) t))
    (l : Number x i) (r : Number y i) :
    P i (.ElimNat m b s x) (.ElimNat m' b' s' y) := by
  have both {j a c u w} (h : P j u w) (e : Red a u) (f : Red c w) : P j a c :=
    redLeft (R := leaf (P j)) e (d j) ((d j).symm
      (redLeft (R := leaf (P j)) f (d j) ((d j).symm h)))
  induction i generalizing x y with
  | zero => exact both base (zeroRed l) (zeroRed r)
  | succ j ih =>
    obtain ⟨a,ha,ea⟩ := succRed (m := m) (b := b) (s := s) l
    obtain ⟨c,hc,ec⟩ := succRed (m := m') (b := b') (s := s') r
    exact both (step j a c _ _ ha hc (ih ha hc)) ea ec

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
  have go (i : Nat) (x y : Expr) (l : Number x i) (o : Number y i) :
      At (rank v) (.App (inst ρ m) x) (.App (inst σ m) y)
        (.ElimNat (inst ρ m) (inst ρ b) (inst ρ s) x)
        (.ElimNat (inst σ m) (inst σ b) (inst σ s) y) := by
    induction i generalizing x y with
    | zero =>
      exact expand ((f h).cast (natMotive h.left t .zero l) (natMotive h.symm.left t .zero o))
        (zeroRed l) (zeroRed o)
    | succ i ih =>
      obtain ⟨x',u,c⟩ := succRed (m := inst ρ m) (b := inst ρ b) (s := inst ρ s) l
      obtain ⟨y',j,d⟩ := succRed (m := inst σ m) (b := inst σ b) (s := inst σ s) o
      have e := natBranch (s' := s) (g h) u j (ih x' y' u j)
      exact expand (e.cast (natMotive h.left t (.succ u) l)
        (natMotive h.symm.left t (.succ j) o)) c d
  obtain ⟨_,d,_,z⟩ := q h
  change Decodes _ .Nat _ at d
  cases d with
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
  | step e => cases e
  | pi d =>
    generalize h : fnTree _ _ = T at r
    cases r with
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
  have go (i : Nat) (x y : Expr) (l : Number x i) (o : Number y i) :
      At n (.App (inst ρ m) x) (.App (inst ρ m) y)
        (.ElimNat (inst ρ m) b (inst ρ s) x) (.ElimNat m' b' (inst ρ s') y) := by
    induction i generalizing x y with
    | zero =>
      exact expand (a.cast (stepMotive r.left .zero l) (stepMotive r.left .zero o))
        (zeroRed l) (zeroRed o)
    | succ i ih =>
      obtain ⟨x',u,c⟩ := succRed (m := inst ρ m) (b := b) (s := inst ρ s) l
      obtain ⟨y',j,d⟩ := succRed (m := m') (b := b') (s := inst ρ s') o
      have e := natBranch r u j (ih x' y' u j)
      exact expand (e.cast (stepMotive r.left (.succ u) l)
        (stepMotive r.left (.succ j) o)) c d
  exact (go i x y l o).cast (stepMotive r.left l l) (stepMotive r.left o l)

end K1.Raw
