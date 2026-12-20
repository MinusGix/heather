import K1.GpdRawUnivSound
import K1.GpdRawSound

namespace K1.GpdRaw

open Gpd Raw Space Gpd.Interp.Test.Spine

universe u v w

/-- Raw environments varying over a semantic context. Bounds may depend
on the arrow. No global bound on ranks or choice of a decoding is needed. -/
structure Frame (Γ : Ctx) (G : Groupoid.{u}) where
  env : G.Obj → Env
  fits : ∀ {x y}, G.Id x y → ∃ k, Fits k Γ (env x) (env y)

namespace Frame

variable {Γ : Ctx} {G : Groupoid.{u}} {H : Groupoid.{w}} {T U f g : Expr}
  {l : Level} (ρ : Frame Γ G)

def empty (G : Groupoid.{u}) : Frame [] G :=
  ⟨fun _ => Expr.Var,fun _ => ⟨0,.nil⟩⟩

def subst (F : H ⥤ G) : Frame Γ H :=
  ⟨fun x => ρ.env (F.obj x),fun p => ρ.fits (F.map p)⟩

def tree (T : Expr) (x : G.Obj) := decode (inst (ρ.env x) T)

theorem agree (c : Conv bare Γ (.Sort l) T U) {x y} (p : G.Id x y) :
    ρ.tree T x = ρ.tree U y := by
  obtain ⟨_,h⟩ := ρ.fits p
  obtain ⟨_,a,b⟩ := universe_iff.mp ((fundamentalConv c).agree h)
  exact (decode_eq a).trans (decode_eq b).symm

theorem decodes (t : HasType bare Γ T (.Sort l)) (x : G.Obj) :
    Decodes (rank l) (inst (ρ.env x) T) (ρ.tree T x) := by
  obtain ⟨_,h⟩ := ρ.fits (G.refl x)
  obtain ⟨_,a,_⟩ := universe_iff.mp ((fundamental t).type h)
  unfold tree
  rw [decode_eq a]
  exact a

/-- Give every object the computational PER of the raw type. The
semantic family supplies the objects and all actions on paths. -/
def decorate (t : HasType bare Γ T (.Sort l)) (A : GpdFam.{u,v} G) : Display G where
  fam := A
  rel x _ := ρ.tree T x []
  per x _ := stable (ρ.decodes t x)
  along p _ := congrFun (ρ.agree (.nil t) p) []

def code (t : HasType bare Γ T (.Sort l)) (A : GpdFam.{u,v} G) :
    G ⥤ (universeIso.{v} (rank l)).realized :=
  realizeCodes ((ρ.decorate t A).classify (ρ.tree T) (fun p => ρ.agree (.nil t) p))
    (fun x => inst (ρ.env x) T) (ρ.decodes t)

theorem decode_code (t : HasType bare Γ T (.Sort l)) (A : GpdFam.{u,v} G) :
    display ((ρ.code t A).comp (universeIso _).forget) = ρ.decorate t A := rfl

private theorem sameMap {o : H.Obj → G.Obj}
    {a b : ∀ {x y}, H.Id x y → G.Id (o x) (o y)} {i j k m}
    (h : ∀ {x y} (p : H.Id x y), a p = b p) :
    (Gpd.Functor.mk o a i j : H ⥤ G) = Gpd.Functor.mk o b k m := by
  have e : @a = @b := by funext x y p; exact h p
  cases e
  rfl

theorem code_subst (t : HasType bare Γ T (.Sort l)) (A : GpdFam.{u,v} G) (F : H ⥤ G) :
    (ρ.subst F).code t (A.reindex F) = F.comp (ρ.code t A) := by
  apply sameMap
  intro x y p
  exact Subtype.ext (Subtype.ext (Univ.Iso.ext rfl))

theorem convert (t : HasType bare Γ T (.Sort l)) (s : HasType bare Γ U (.Sort l))
    (c : Conv bare Γ (.Sort l) T U) (A : GpdFam.{u,v} G) :
    ρ.decorate t A = ρ.decorate s A := by
  have e : ρ.tree T = ρ.tree U := funext fun x => ρ.agree c (G.refl x)
  unfold decorate
  congr 1
  exact congrArg (fun R : G.Obj → Tree => fun x (_ : (A.fibre x).Obj) => R x []) e

/-- Conversion relates representatives even across different environments. -/
theorem related (c : Conv bare Γ T f g) {x y} (p : G.Id x y) :
    ρ.tree T x [] (inst (ρ.env x) f) (inst (ρ.env y) g) := by
  obtain ⟨k,h⟩ := ρ.fits p
  have r := fundamentalConv c
  obtain ⟨_,a⟩ := r.1 k
  obtain ⟨_,d,e,z⟩ := a h
  unfold tree
  rw [decode_eq d]
  exact (stable d).trans z ((r.2 h.symm.left).get e)

def term (t : HasType bare Γ T (.Sort l)) (A : GpdFam.{u,v} G)
    (h : HasType bare Γ f T) (s : A.Section) : (ρ.decorate t A).Term where
  sec := s
  raw x := inst (ρ.env x) f
  resp p := ρ.related (.nil h) p

def extend (t : HasType bare Γ T (.Sort l)) {A : GpdFam.{u,v} G}
    (s : (ρ.decorate t A).Term) : Frame (T :: Γ) G where
  env x := push (s.raw x) (ρ.env x)
  fits := by
    intro x y p
    obtain ⟨k,h⟩ := ρ.fits p
    have r : At (rank l) (inst (ρ.env x) T) (inst (ρ.env y) T) (s.raw x) (s.raw y) :=
      ⟨_,ρ.decodes t x,by rw [ρ.agree (.nil t) p]; exact ρ.decodes t y,s.resp p⟩
    exact ⟨max k (rank l),.cons (h.lift (Nat.le_max_left _ _)) (r.lift (Nat.le_max_right _ _))⟩

end Frame
end K1.GpdRaw
