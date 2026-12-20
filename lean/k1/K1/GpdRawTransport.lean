import K1.GpdRawUnivConv

namespace K1.GpdRaw

open Gpd Raw Gpd.Interp.Test.Spine

namespace Space

variable {A : Space.{0}} {x y : A.Point} {T : Expr} {n : Nat} {R : Tree}

/-- The actual identity tree at the moving endpoint. Its root can be
empty when the two representatives are unrelated. -/
def pathTree (R : Tree) (x y : A.Point) : Tree :=
  leaf fun p q => R [] x.raw y.raw ∧ Based (R []) x.raw p ∧ Based (R []) x.raw q

private theorem pathStable (d : Decodes n T R) (r : ∀ i, R [] = A.rel i)
    (x : A.Point) {y z : A.Point} (p : A.realized.Id y z) :
    pathTree R x y = pathTree R x z := by
  have h : R [] y.raw z.raw := by rw [r y.obj]; exact p.property
  have s := stable d
  have e : R [] x.raw y.raw = R [] x.raw z.raw :=
    propext ⟨fun b => s.trans b h,fun b => s.trans b (s.symm h)⟩
  unfold pathTree
  rw [e]

def pathDisplay (d : Decodes n T R) (r : ∀ i, R [] = A.rel i)
    (x : A.Point) : Display A.realized where
  fam := (Gpd.paths (G := A.realized) x).toGpd
  rel y _ := pathTree R x y []
  per y _ := stable (Code.id (x := x.raw) (y := y.raw) d)
  along p _ := congrFun (pathStable d r x p) []

/-- Classify paths using the raw identity expression itself. -/
def pathCode (d : Decodes n T R) (r : ∀ i, R [] = A.rel i) (x : A.Point) :
    A.realized ⥤ (universeIso.{0} n).realized :=
  realizeCodes ((pathDisplay d r x).classify (pathTree R x) (fun p => pathStable d r x p))
    (fun y => .Id T x.raw y.raw) (fun _ => .id d)

theorem pathCode_transport (d : Decodes n T R) (r : ∀ i, R [] = A.rel i)
    (p : A.realized.Id x y) :
    ((pathCode d r x).map p).val.val.hom.obj (A.realized.refl x) = p :=
  A.realized.left p

theorem pathCode_faithful (d : Decodes n T R) (r : ∀ i, R [] = A.rel i)
    {p q : A.realized.Id x y} (h : (pathCode d r x).map p = (pathCode d r x).map q) :
    p = q := by
  calc
    p = _ := (pathCode_transport d r p).symm
    _ = q := by rw [h]; exact pathCode_transport d r q

end Space

/-- Test the action of arbitrary realized code families at a free
type. The rank is that of the assigned code. -/
def TransportSound : Prop :=
  ∀ {G σ i a b p q f n} {c : (Space.universeAt.{0} n).Point}
    {x y : c.obj.2.Point} {u v : (c.obj.2.ident x y).Point},
    K1.Context bare G → Assigned G σ → σ[i]? = some (.code n c) →
    Value σ a c.obj.2 x → Value σ b c.obj.2 y →
    Value σ p (c.obj.2.ident x y) u → Value σ q (c.obj.2.ident x y) v →
    Direct bare G f (.Id (.Id (.Var i) a b) p q) → Elimination f →
    ∀ C : c.obj.2.realized ⥤ (Space.universeIso.{0} n).realized, C.map u.obj = C.map v.obj

theorem parallel_iff_transport : ParallelSound ↔ TransportSound := by
  constructor
  · intro h G σ i a b p q f n c x y u v wf ctx e l r s t g z C
    exact congrArg C.map (Subtype.ext (h wf ctx (.var e) l r s t g z))
  · intro h G σ i a b p q f A x y u v wf ctx d l r s t g z
    cases d with
    | @var _ n c e =>
      have rel : ∀ i, c.obj.1 [] = c.obj.2.rel i := code_rel ctx e
      exact congrArg Subtype.val (Space.pathCode_faithful c.valid.1 rel
        (h wf ctx e l r s t g z (Space.pathCode c.valid.1 rel x)))

end K1.GpdRaw
