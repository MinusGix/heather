import K1.GpdRawTransport

namespace K1.GpdRaw

open Raw Gpd.Interp.Test.Spine

/-! Collapse a test telescope into a computational substitution. A free
type is Unit even if its assigned code was a function or a universe.
In particular no slot can expose a lambda, pair, numeral or package. -/

inductive Sample : Expr → Prop where
  | unit : Sample (.Unit .zero)
  | point : Sample (.Triv .zero)
  | path : Sample (.Refl T a)

structure Collapse (G : Ctx) (σ : List Cell) (ρ : Env) : Prop where
  fits : ∃ k, Fits k G ρ ρ
  code : ∀ {i n c}, σ[i]? = some (.code n c) → ρ i = .Unit .zero
  slot : ∀ i, Sample (ρ i) ∨ ρ i = .Var (i - G.length)

variable {G : Ctx} {σ : List Cell} {ρ : Env} {T a b f : Expr}

private theorem Collapse.extend (e : Collapse G σ ρ) {x : Expr} {z : Cell}
    (s : Sample x) (c : ∀ {n d}, z = .code n d → x = .Unit .zero)
    {n} (t : At n (inst ρ T) (inst ρ T) x x) :
    Collapse (T :: G) (z :: σ) (push x ρ) := by
  obtain ⟨k,h⟩ := e.fits
  refine ⟨⟨max k n,.cons (h.lift (Nat.le_max_left _ _)) (t.lift (Nat.le_max_right _ _))⟩,?_,?_⟩
  · intro i m d r
    cases i with
    | zero => exact c (Option.some.inj r)
    | succ i => exact e.code (by simpa using r : σ[i]? = some (.code m d))
  · intro i
    cases i with
    | zero => exact .inl s
    | succ i => simpa only [push,List.length_cons,Nat.succ_sub_succ_eq_sub] using e.slot i

private theorem Collapse.ends (e : Collapse G σ ρ)
    (h : HasType bare G (.Id T a b) (.Sort v)) (d : Domain σ T A) :
    ∃ n R, Decodes n (inst ρ T) R ∧ R [] (inst ρ a) (inst ρ b) := by
  cases d with
  | var w =>
    rw [inst_var,e.code w]
    exact ⟨0,_,.unit,trivial⟩
  | id =>
    obtain ⟨_,t,l,r,_⟩ := id_inv h
    obtain ⟨_,g⟩ := e.fits
    obtain ⟨R,u,_⟩ := universe_iff.mp ((fundamental t).type g)
    have p := ((Related.nil (fundamental l)).2 g).get u
    have q := ((Related.nil (fundamental r)).2 g).get u
    refine ⟨_,_,u,?_⟩
    change Decodes _ (.Id _ _ _) _ at u
    cases u with
    | step s => cases s
    | id => exact ⟨p.1,p.2.1,q.2.2⟩

theorem Assigned.collapse (ctx : Assigned G σ) (wf : K1.Context bare G) :
    ∃ ρ, Collapse G σ ρ := by
  induction ctx with
  | nil => exact ⟨Expr.Var,⟨0,.nil⟩,by intros; contradiction,fun _ => .inr rfl⟩
  | @code G σ u c _ _ ih =>
    cases wf with
    | extend g _ =>
      obtain ⟨ρ,e⟩ := ih g
      exact ⟨_,e.extend .unit (by intros; rfl)
        (n := rank u + 1) ⟨_,.sort (Nat.lt_succ_self _),.sort (Nat.lt_succ_self _),
          universe_iff.mpr ⟨_,.unit,.unit⟩⟩⟩
  | @term G σ T A _ d x ih =>
    cases wf with
    | extend g t =>
      obtain ⟨ρ,e⟩ := ih g
      cases d with
      | var w =>
        refine ⟨_,e.extend .point (by intros; contradiction) (n := 0) ?_⟩
        rw [inst_var,e.code w]
        exact ⟨_,.unit,.unit,trivial⟩
      | @id T A a x b y d l r =>
        obtain ⟨n,R,h,z⟩ := e.ends t d
        have w : Based (R []) (inst ρ a) (.Refl .Nat (inst ρ a)) :=
          ⟨_,_,.done (by intro _ s; cases s),(stable h).leftSelf z⟩
        exact ⟨_,e.extend .path (by intros; contradiction) ⟨_,.id h,.id h,z,w,w⟩⟩

/-- Extract an actual finite reduction even for a term ending in change. -/
theorem Collapse.normalize (e : Collapse G σ ρ)
    (h : HasType bare G f (.Id T a b)) : Raw.path (inst ρ f) := by
  obtain ⟨_,g⟩ := e.fits
  obtain ⟨_,_,d,_,r⟩ := (Related.nil (fundamental h)).2 g
  change Decodes _ (.Id _ _ _) _ at d
  cases d with
  | step s => cases s
  | id => exact r.2.1.path

end K1.GpdRaw
