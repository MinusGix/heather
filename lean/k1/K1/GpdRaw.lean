import K1.RawTrace

namespace K1.GpdRaw

open Raw Gpd Gpd.Interp.Test.Spine

/-! A groupoid equipped with one computational PER per object. Realization
is invariant along isomorphisms, but different objects of a discrete
identity fibre need not have disjoint sets of raw representatives. -/

universe u v

structure Space where
  carrier : Groupoid.{u}
  rel : carrier.Obj → Rel
  per : ∀ a, Stable (rel a)
  along : ∀ {a b}, carrier.Id a b → rel a = rel b

namespace Space

variable (A : Space.{u})

structure Point where
  obj : A.carrier.Obj
  raw : Expr
  valid : A.rel obj raw raw

/-- Retain the arrow, even when the two raw representatives coincide. -/
def realized : Groupoid where
  Obj := A.Point
  Id x y := {p : A.carrier.Id x.obj y.obj // A.rel x.obj x.raw y.raw}
  refl x := ⟨A.carrier.refl _, x.valid⟩
  symm := fun {x y} p => ⟨A.carrier.symm p.val, by
    rw [← A.along p.val]
    exact (A.per _).symm p.property⟩
  trans := fun {x y z} p q => ⟨A.carrier.trans p.val q.val, by
    apply (A.per _).trans p.property
    rw [A.along p.val]
    exact q.property⟩
  left p := Subtype.ext (A.carrier.left p.val)
  right p := Subtype.ext (A.carrier.right p.val)
  assoc p q r := Subtype.ext (A.carrier.assoc p.val q.val r.val)
  cancel p := Subtype.ext (A.carrier.cancel p.val)
  cancel' p := Subtype.ext (A.carrier.cancel' p.val)

def forget : A.realized ⥤ A.carrier where
  obj a := a.obj
  map p := p.val
  map_id _ := rfl
  map_comp _ _ := rfl

theorem head {x y : Expr} (s : Step bare x y) (a : A.carrier.Obj) :
    A.rel a x x ↔ A.rel a y y :=
  ((A.per a).step s).trans ((A.per a).right s)

/-- A displayed PER on a dependent groupoid, constant on arrows of
the Grothendieck construction (including vertical arrows). -/
structure Display (G : Groupoid.{u}) where
  fam : GpdFam.{u,v} G
  rel : ∀ a, (fam.fibre a).Obj → Rel
  per : ∀ a b, Stable (rel a b)
  along : ∀ {a b} {x : (fam.fibre a).Obj} {y : (fam.fibre b).Obj}
    (p : G.Id a b), fam.PathOver p x y → rel a x = rel b y

variable (B : Display.{u,v} A.carrier)

def pi : Space where
  carrier := B.fam.pi
  rel s f g := ∀ a x y, A.rel a x y → B.rel a (s.val a) (.App f x) (.App g y)
  per s := {
    symm := fun h a x y r => (B.per _ _).symm (h a y x ((A.per _).symm r))
    trans := fun h k a x y r =>
      (B.per _ _).trans (h a x x ((A.per a).leftSelf r)) (k a x y r)
    step := fun e => by
      constructor <;> intro h a x y r
      · exact ((B.per _ _).step (.appFn e)).mp (h a x y r)
      · exact ((B.per _ _).step (.appFn e)).mpr (h a x y r) }
  along := by
    intro s t h
    funext f g
    apply propext
    refine forall_congr' fun a => ?_
    rw [B.along (A.carrier.refl a) (B.fam.vert (h.val a)).2]

def sigma : Space where
  carrier := B.fam.ext
  rel s p q := A.rel s.1 (.Fst p) (.Fst q) ∧ B.rel s.1 s.2 (.Snd p) (.Snd q)
  per s := {
    symm := fun h => ⟨(A.per _).symm h.1,(B.per _ _).symm h.2⟩
    trans := fun h k => ⟨(A.per _).trans h.1 k.1,(B.per _ _).trans h.2 k.2⟩
    step := fun e => and_congr ((A.per _).step (.fstArg e)) ((B.per _ _).step (.sndArg e)) }
  along := by
    intro s t h
    rw [A.along h.1, B.along h.1 h.2]

theorem beta {s : B.fam.Section} {T f g : Expr} :
    (A.pi B).rel s (.Lam T f) (.Lam T g) ↔
      ∀ a x y, A.rel a x y → B.rel a (s.val a) (f.subst [x]) (g.subst [y]) := by
  constructor <;> intro h a x y r
  · exact ((B.per _ _).right .beta).mp (((B.per _ _).step .beta).mp (h a x y r))
  · exact ((B.per _ _).right .beta).mpr (((B.per _ _).step .beta).mpr (h a x y r))

theorem pi_eta {s : B.fam.Section} {f g : Expr}
    (hf : (A.pi B).rel s f f) :
    (A.pi B).rel s f g ↔
      ∀ a x, A.rel a x x → B.rel a (s.val a) (.App f x) (.App g x) :=
  ⟨fun h a x r => h a x x r, fun h a x y r =>
    (B.per _ _).trans (hf a x y r) (h a y ((A.per _).leftSelf ((A.per _).symm r)))⟩

theorem sigma_eta {s : B.fam.ext.Obj} {T p q : Expr} :
    (A.sigma B).rel s (.Pair T (.Fst p) (.Snd p)) q ↔ (A.sigma B).rel s p q :=
  and_congr ((A.per _).step .fst) ((B.per _ _).step .snd)


private theorem whnf_step {t t' v : Expr} (e : Step bare t t') :
    Whnf bare t v ↔ Whnf bare t' v := by
  refine ⟨?_, .more e⟩
  intro w
  cases w with
  | done h => exact False.elim (h _ e)
  | more f w => cases step_unique e f; exact w

/-- A discrete groupoid at an arbitrary Lean universe. -/
def disc (X : Type u) : Groupoid.{u} where
  Obj := X
  Id x y := ULift.{u} (PLift (x = y))
  refl _ := ⟨⟨rfl⟩⟩
  symm p := ⟨⟨p.down.down.symm⟩⟩
  trans p q := ⟨⟨p.down.down.trans q.down.down⟩⟩
  left _ := Subsingleton.elim _ _
  right _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _
  cancel _ := Subsingleton.elim _ _
  cancel' _ := Subsingleton.elim _ _

def flat (X : Type u) (P : X → Expr → Prop)
    (step : ∀ a {x y}, Step bare x y → (P a x ↔ P a y)) : Space.{u} where
  carrier := disc X
  rel a x y := P a x ∧ P a y
  per a := ⟨fun h => h.symm,fun h k => ⟨h.1,k.2⟩,fun e => and_congr_left' (step a e)⟩
  along := fun h => congrArg (fun a x y => P a x ∧ P a y) h.down.down

def ident (x y : A.Point) : Space.{u} :=
  flat (A.realized.Id x y) (fun _ => Based (A.rel x.obj) x.raw)
    (fun _ {_ _} e => by simp only [Based,whnf_step e])

def refl (x : A.Point) (T : Expr) : (A.ident x x).Point :=
  ⟨A.realized.refl x,.Refl T x.raw,by
    have h : Based (A.rel x.obj) x.raw (.Refl T x.raw) :=
      ⟨_,_,.done (by intro _ s; cases s),x.valid⟩
    exact ⟨h,h⟩⟩

theorem parallel {x y : A.Point} {p q : (A.ident x y).Point}
    (r : ((A.ident x y).ident p q).Point) : p.obj = q.obj :=
  r.obj.val.down.down

section
variable {X : Space.{0}} {x y : X.Point}
  (M : Display.{0,v} (based (G := X.realized) x))
  (c : (M.fam.fibre (base (G := X.realized) x)).Obj)

/-- The raw branch computes by head reduction. The semantic branch
travels along the actual arrow, not an equality of its endpoints. -/
theorem j {m b b' : Expr} (p : (X.ident x y).Point)
    (h : M.rel (base (G := X.realized) x) c b b') :
    M.rel ⟨y,p.obj⟩ ((M.fam.J c).val ⟨y,p.obj⟩) (.J m b p.raw) b' := by
  let t : (based (G := X.realized) x).Obj := ⟨y,p.obj⟩
  have w : Based (X.rel x.obj) x.raw p.raw := p.valid.1
  have r := M.along (radial t)
    ((M.fam.fibre t).refl ((M.fam.transport (radial t)).obj c))
  rw [r] at h
  exact transportJ (R := leaf (M.rel t ((M.fam.J c).val t))) (M.per _ _) w.path h

theorem j_beta (T : Expr) {m b : Expr} (h : M.rel (base (G := X.realized) x) c b b) :
    (M.fam.J c).val (base (G := X.realized) x) = c ∧
    M.rel (base (G := X.realized) x) c (.J m b (X.refl x T).raw) b :=
  ⟨GpdFam.J_refl _ _, ((M.per _ _).step .j).mpr h⟩
end

def nat : Space.{0} := flat Nat (fun n t => Number t n) (fun _ {_ _} s => Number.after s)

def unit : Space.{0} := flat Unit (fun _ _ => True) (fun _ {_ _} _ => Iff.rfl)
def empty : Space.{0} := flat Empty (fun _ _ => False) (fun _ {_ _} _ => Iff.rfl)

def strict (x y : A.Point) : Space.{0} :=
  flat (PLift (Nonempty (A.realized.Id x y))) (fun _ _ => True) (fun _ {_ _} _ => Iff.rfl)

def squash : Space.{0} :=
  flat (PLift (Nonempty A.Point)) (fun _ t => ∃ C a, Whnf bare t (.MkSquash C a) ∧
    ∃ b, A.rel b a a) (fun _ {_ _} e => by simp only [whnf_step e])

theorem irrelevant {X : Space} [Subsingleton X.carrier.Obj] (x y : X.Point)
    (h : X.rel x.obj x.raw y.raw) : Nonempty (X.realized.Id x y) :=
  ⟨⟨GpdFam.ofEq (Subsingleton.elim _ _),h⟩⟩

/-- A universe code retains the raw decoding tree and a semantic
decoration. Its rank check is exactly Raw.Decodes. -/
def universeAt (n : Nat) : Space.{u+1} :=
  flat (Tree × Space.{u}) (fun c T => Decodes n T c.1)
    (fun _ {_ _} e => Code.after e)

theorem cumulative {n m : Nat} (le : n ≤ m) (c : (universeAt.{u} n).Point) :
    (universeAt.{u} m).rel c.obj c.raw c.raw :=
  ⟨liftCode c.valid.1 le,liftCode c.valid.2 le⟩

def sortCode {n : Nat} (l : Level) (h : rank l < n) : (universeAt.{u+1} n).Point :=
  ⟨⟨leaf (universeRel (rank l)),universeAt.{u} (rank l)⟩,.Sort l, .sort h,.sort h⟩


theorem squash_irrel (x y : A.squash.Point) :
    Nonempty (A.squash.realized.Id x y) :=
  ⟨⟨⟨⟨Subsingleton.elim (α := PLift (Nonempty A.Point)) _ _⟩⟩,x.valid.1,y.valid.2⟩⟩

theorem strict_irrel (a b : A.Point) (x y : (A.strict a b).Point) :
    Nonempty ((A.strict a b).realized.Id x y) :=
  ⟨⟨⟨⟨Subsingleton.elim (α := PLift (Nonempty (A.realized.Id a b))) _ _⟩⟩,trivial,trivial⟩⟩

theorem empty_elim (x : empty.Point) : False := Empty.elim x.obj

def pack (T : Expr) (x : A.Point) : A.squash.Point :=
  ⟨⟨⟨x⟩⟩,.MkSquash T x.raw,by
    constructor <;> exact ⟨_,_,.done (by intro _ s; cases s),_,x.valid⟩⟩

theorem squash_elim (p : A.squash.Point) {m b : Expr} {R : Rel} (d : Stable R)
    (h : ∀ x : A.Point, R (.App b x.raw) (.App b x.raw)) :
    R (.ElimSquash m b p.raw) (.ElimSquash m b p.raw) := by
  obtain ⟨T,a,w,i,r⟩ := p.valid.1
  have go {x y} (s : Step bare x y) (t : R y y) : R x x :=
    (d.step s).mpr ((d.right s).mpr t)
  generalize p.raw = v at w ⊢
  generalize e : Expr.MkSquash T a = t at w
  induction w with
  | done => cases e; exact go .squash (h ⟨i,a,r⟩)
  | more s _ ih => exact go (.packed s) (ih e)

/-- The step may depend on the actual predecessor representative. -/
theorem nat_elim {R : Nat → Rel} (d : ∀ n, Stable (R n)) {m b s : Expr}
    (z : R 0 b b)
    (k : ∀ n a r, Number a n → R n r r → R (n+1) (.App (.App s a) r) (.App (.App s a) r))
    {x n} (w : Number x n) :
    R n (.ElimNat m b s x) (.ElimNat m b s x) := by
  have go {i x y} (e : Step bare x y) (h : R i y y) : R i x x :=
    ((d i).step e).mpr (((d i).right e).mpr h)
  induction w with
  | zero => exact go .zero z
  | lit =>
    rename_i n
    induction n with
    | zero => exact go .litZero z
    | succ n ih => exact go .litSucc (k _ _ _ .lit ih)
  | succ w ih => exact go .succ (k _ _ _ w ih)
  | step e _ ih => exact go (.target e) ih

/-- Realize the generic code and point by a raw unit type and its
introduction. The group of automorphisms is retained by the decoration. -/
def circle : Space.{0} where
  carrier := BZ2.B
  rel _ _ _ := True
  per _ := ⟨fun _ => trivial,fun _ _ => trivial,fun _ => Iff.rfl⟩
  along _ := rfl

def circleCode (n : Nat) : (universeAt.{0} n).Point :=
  ⟨⟨leaf (fun _ _ => True),circle⟩,.Unit .zero,.unit,.unit⟩

def pt : circle.Point := ⟨BZ2.b,.Triv .zero,trivial⟩

abbrev loops := circle.ident pt pt

def twist : loops.Point :=
  ⟨⟨BZ2.loop,trivial⟩,(circle.refl pt (.Unit .zero)).raw,(circle.refl pt (.Unit .zero)).valid⟩

def stay := circle.refl pt (.Unit .zero)

theorem same_raw : twist.raw = stay.raw := rfl

theorem separate (r : (loops.ident twist stay).Point) : False :=
  BZ2.loop_ne_refl (congrArg Subtype.val (circle.parallel r))

/-- A concrete motive whose semantic transport detects the arrow.
Its realization PER only inspects the raw reflexivity witness. -/
def pathMotive : Display.{0,0} (based (G := circle.realized) pt) where
  fam := (weaken (paths (G := circle.realized) pt) (paths pt)).toGpd
  rel _ _ := loops.rel stay.obj
  per _ _ := loops.per stay.obj
  along _ _ := rfl

theorem j_twist (m : Expr) :
    (pathMotive.fam.J stay.obj).val ⟨pt,twist.obj⟩ = twist.obj ∧
    loops.rel twist.obj (.J m stay.raw twist.raw) stay.raw ∧
    (pathMotive.fam.J stay.obj).val ⟨pt,twist.obj⟩ ≠ stay.obj := by
  refine ⟨circle.realized.left twist.obj, j pathMotive stay.obj twist stay.valid, ?_⟩
  intro e
  exact BZ2.loop_ne_refl (congrArg Subtype.val ((circle.realized.left twist.obj).symm.trans e))

/-- Projecting a semantic path forgets precisely the raw relation.
This characterization does not require a choice of representatives. -/
theorem arrow_iff (x y : A.Point) : Nonempty (A.realized.Id x y) ↔
    Nonempty (A.carrier.Id x.obj y.obj) ∧ A.rel x.obj x.raw y.raw :=
  ⟨fun ⟨p⟩ => ⟨⟨p.val⟩,p.property⟩,fun ⟨⟨p⟩,h⟩ => ⟨⟨p,h⟩⟩⟩

end Space
end K1.GpdRaw
