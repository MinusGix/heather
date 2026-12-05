import CoreKernel.Expr
import CoreKernel.Subst
import CoreKernel.Reduce
import CoreKernel.Check
import CoreKernel.Spec.Reduction
import CoreKernel.Spec.NatLitConservativity

/-!
Declarative specification (`HasType` and `DefEq`) for `K0`, plus full
typing-and-conversion conservativity of `Expr.natLit` (`desugar_hasType`,
`desugar_defEq`).

This is the small, human-auditable `Spec` layer separating implementation
soundness (proved in `CoreKernel.Spec.Soundness`) from metatheory.
Zero `sorry`, zero extra axioms.
-/

namespace CoreKernel.Spec

mutual

/-- Declarative typing judgment `env; ctx ⊢ e : ty` for `K0`. -/
inductive HasType (env : Env) : Ctx → Expr → Expr → Prop where
  | var {ctx : Ctx} {i : UInt32} {ty : Expr} :
      ctx.lookup i = some ty →
      HasType env ctx (.var i) ty
  | const {ctx : Ctx} {id : UInt32} {d : Decl} :
      env.get id = some d →
      HasType env ctx (.const id) d.ty
  | sort {ctx : Ctx} {l : Level} :
      l ≠ UInt64.size.toUInt64 - 1 →
      HasType env ctx (.sort l) (.sort (l + 1))

  -- Dependent functions
  | pi {ctx : Ctx} {dom cod : Expr} {l1 l2 : Level} :
      HasType env ctx dom (.sort l1) →
      HasType env (ctx.push dom) cod (.sort l2) →
      HasType env ctx (.pi dom cod) (.sort (max l1 l2))
  | lam {ctx : Ctx} {dom body cod : Expr} {l1 : Level} :
      HasType env ctx dom (.sort l1) →
      HasType env (ctx.push dom) body cod →
      HasType env ctx (.lam dom body) (.pi dom cod)
  | app {ctx : Ctx} {fun_ arg dom cod : Expr} :
      HasType env ctx fun_ (.pi dom cod) →
      HasType env ctx arg dom →
      HasType env ctx (.app fun_ arg) (subst cod arg)

  -- Dependent pairs
  | sigma {ctx : Ctx} {a b : Expr} {l1 l2 : Level} :
      HasType env ctx a (.sort l1) →
      HasType env (ctx.push a) b (.sort l2) →
      HasType env ctx (.sigma a b) (.sort (max l1 l2))
  | pair {ctx : Ctx} {aT bT a b : Expr} {l1 l2 : Level} :
      HasType env ctx aT (.sort l1) →
      HasType env (ctx.push aT) bT (.sort l2) →
      HasType env ctx a aT →
      HasType env ctx b (subst bT a) →
      HasType env ctx (.pair aT bT a b) (.sigma aT bT)
  | fst {ctx : Ctx} {p aT bT : Expr} :
      HasType env ctx p (.sigma aT bT) →
      HasType env ctx (.fst p) aT
  | snd {ctx : Ctx} {p aT bT : Expr} :
      HasType env ctx p (.sigma aT bT) →
      HasType env ctx (.snd p) (subst bT (.fst p))

  -- Unit and Empty
  | unit {ctx : Ctx} {l : Level} :
      HasType env ctx (.unit l) (.sort l)
  | triv {ctx : Ctx} {l : Level} :
      HasType env ctx (.triv l) (.unit l)
  | empty {ctx : Ctx} {l : Level} :
      HasType env ctx (.empty l) (.sort l)
  | elimEmpty {ctx : Ctx} {m s : Expr} {ls lm : Level} :
      HasType env ctx s (.empty ls) →
      HasType env (ctx.push (.empty ls)) m (.sort lm) →
      HasType env ctx (.elimEmpty m s) (subst m s)

  -- Binary sums
  | sum {ctx : Ctx} {a b : Expr} {l1 l2 : Level} :
      HasType env ctx a (.sort l1) →
      HasType env ctx b (.sort l2) →
      HasType env ctx (.sum a b) (.sort (max l1 l2))
  | inl {ctx : Ctx} {a b x : Expr} {l1 l2 : Level} :
      HasType env ctx a (.sort l1) →
      HasType env ctx b (.sort l2) →
      HasType env ctx x a →
      HasType env ctx (.inl a b x) (.sum a b)
  | inr {ctx : Ctx} {a b y : Expr} {l1 l2 : Level} :
      HasType env ctx a (.sort l1) →
      HasType env ctx b (.sort l2) →
      HasType env ctx y b →
      HasType env ctx (.inr a b y) (.sum a b)
  | case {ctx : Ctx} {m cl cr s lTy rTy : Expr} {lm : Level} :
      HasType env ctx s (.sum lTy rTy) →
      HasType env (ctx.push (.sum lTy rTy)) m (.sort lm) →
      HasType env (ctx.push lTy) cl (subst (lift m 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) →
      HasType env (ctx.push rTy) cr (subst (lift m 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) →
      HasType env ctx (.case m cl cr s) (subst m s)

  -- Natural numbers
  | nat {ctx : Ctx} :
      HasType env ctx .nat (.sort 0)
  | zero {ctx : Ctx} :
      HasType env ctx .zero .nat
  | natLit {ctx : Ctx} {n : UInt64} :
      HasType env ctx (.natLit n) .nat
  | succ {ctx : Ctx} {n : Expr} :
      HasType env ctx n .nat →
      HasType env ctx (.succ n) .nat
  | elimNat {ctx : Ctx} {m b st s : Expr} {lm : Level} :
      HasType env (ctx.push .nat) m (.sort lm) →
      HasType env ctx b (subst m .zero) →
      HasType env ((ctx.push .nat).push m) st (subst (lift m 2 1) (.succ (.var 1))) →
      HasType env ctx s .nat →
      HasType env ctx (.elimNat m b st s) (subst m s)

  -- Proof-relevant identity (Paulin-Mohring J, no K)
  | id {ctx : Ctx} {ty lhs rhs : Expr} {l : Level} :
      HasType env ctx ty (.sort l) →
      HasType env ctx lhs ty →
      HasType env ctx rhs ty →
      HasType env ctx (.id ty lhs rhs) (.sort l)
  | refl {ctx : Ctx} {ty a : Expr} {l : Level} :
      HasType env ctx ty (.sort l) →
      HasType env ctx a ty →
      HasType env ctx (.refl ty a) (.id ty a a)
  | j {ctx : Ctx} {m b eq aTy lhs rhs : Expr} {lm : Level} :
      HasType env ctx eq (.id aTy lhs rhs) →
      HasType env ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) m (.sort lm) →
      HasType env ctx b (subst2 m lhs (.refl aTy lhs)) →
      HasType env ctx (.j m b eq) (subst2 m rhs eq)

  -- Irrelevant / strict formers
  | sEq {ctx : Ctx} {ty lhs rhs : Expr} {l : Level} :
      HasType env ctx ty (.sort l) →
      HasType env ctx lhs ty →
      HasType env ctx rhs ty →
      HasType env ctx (.sEq ty lhs rhs) (.sort l)
  | sRefl {ctx : Ctx} {ty a : Expr} {l : Level} :
      HasType env ctx ty (.sort l) →
      HasType env ctx a ty →
      HasType env ctx (.sRefl ty a) (.sEq ty a a)
  | sEmpty {ctx : Ctx} {l : Level} :
      HasType env ctx (.sEmpty l) (.sort l)
  | elimSEmpty {ctx : Ctx} {m s : Expr} {ls lm : Level} :
      HasType env ctx s (.sEmpty ls) →
      HasType env (ctx.push (.sEmpty ls)) m (.sort lm) →
      HasType env ctx (.elimSEmpty m s) (subst m s)
  | squash {ctx : Ctx} {ty : Expr} {l : Level} :
      HasType env ctx ty (.sort l) →
      HasType env ctx (.squash ty) (.sort l)
  | mkSquash {ctx : Ctx} {ty a : Expr} {l : Level} :
      HasType env ctx ty (.sort l) →
      HasType env ctx a ty →
      HasType env ctx (.mkSquash ty a) (.squash ty)
  | elimSquash {ctx : Ctx} {m c s srcTy : Expr} {lm : Level} :
      HasType env ctx s (.squash srcTy) →
      HasType env (ctx.push (.squash srcTy)) m (.sort lm) →
      HasType env (ctx.push srcTy) c
        (.squash (subst (lift m 1 1) (.mkSquash (lift srcTy 1 0) (.var 0)))) →
      HasType env ctx (.elimSquash m c s) (.squash (subst m s))
  | unsquashEmpty {ctx : Ctx} {s : Expr} {l : Level} :
      HasType env ctx s (.squash (.empty l)) →
      HasType env ctx (.unsquashEmpty s) (.empty l)

  -- Well-founded trees (W) and finitary branching trees (Wf)
  | w {ctx : Ctx} {shape pos : Expr} {l1 l2 : Level} :
      HasType env ctx shape (.sort l1) →
      HasType env (ctx.push shape) pos (.sort l2) →
      HasType env ctx (.w shape pos) (.sort (max l1 l2))
  | sup {ctx : Ctx} {shape pos a f : Expr} {l1 l2 : Level} :
      HasType env ctx shape (.sort l1) →
      HasType env (ctx.push shape) pos (.sort l2) →
      HasType env ctx a shape →
      HasType env ctx f (.pi (subst pos a) (lift (.w shape pos) 1 0)) →
      HasType env ctx (.sup shape pos a f) (.w shape pos)
  | elimW {ctx : Ctx} {m st s shape pos : Expr} {lm : Level} :
      HasType env ctx s (.w shape pos) →
      HasType env (ctx.push (.w shape pos)) m (.sort lm) →
      HasType env
        (((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
          (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))))
        st (subst (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) →
      HasType env ctx (.elimW m st s) (subst m s)
  | wf {ctx : Ctx} {l : Level} {shape arity : Expr} :
      l ≠ UInt64.size.toUInt64 - 1 →
      HasType env ctx shape (.sort l) →
      HasType env (ctx.push shape) arity .nat →
      HasType env ctx (.wf l shape arity) (.sort l)
  | supf {ctx : Ctx} {l : Level} {shape arity a cs : Expr} :
      l ≠ UInt64.size.toUInt64 - 1 →
      HasType env ctx shape (.sort l) →
      HasType env (ctx.push shape) arity .nat →
      HasType env ctx a shape →
      HasType env ctx cs (mkVec l (.wf l shape arity) (subst arity a)) →
      HasType env ctx (.supf l shape arity a cs) (.wf l shape arity)
  | elimWf {ctx : Ctx} {l : Level} {m st s shape arity : Expr} {lm : Level} :
      HasType env ctx s (.wf l shape arity) →
      HasType env (ctx.push (.wf l shape arity)) m (.sort lm) →
      HasType env
        (((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
          (.pi (mkFin (lift arity 1 0))
            (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))))
        st (subst (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) →
      HasType env ctx (.elimWf m st s) (subst m s)

  -- Conversion rule
  | conv {ctx : Ctx} {e t1 t2 : Expr} :
      HasType env ctx e t1 →
      DefEq env ctx t1 t2 →
      HasType env ctx e t2

/-- Declarative definitional equality `env; ctx ⊢ a ≡ b` for `K0`:
    equivalence + `Step` + `natLit` equations + congruences + typed η/irrelevance. -/
inductive DefEq (env : Env) : Ctx → Expr → Expr → Prop where
  | refl {ctx : Ctx} (a : Expr) : DefEq env ctx a a
  | symm {ctx : Ctx} {a b : Expr} : DefEq env ctx a b → DefEq env ctx b a
  | trans {ctx : Ctx} {a b c : Expr} : DefEq env ctx a b → DefEq env ctx b c → DefEq env ctx a c
  | step {ctx : Ctx} {a b : Expr} : Step env a b → DefEq env ctx a b
  | natLitZero {ctx : Ctx} : DefEq env ctx (.natLit 0) .zero
  | natLitSucc {ctx : Ctx} {n : UInt64} (hn : n ≠ 0) :
      DefEq env ctx (.natLit n) (.succ (if n == 1 then .zero else .natLit (n - 1)))

  -- Typed η and proof-irrelevance rules
  | unitEta {ctx : Ctx} {a b : Expr} {l : Level} :
      HasType env ctx a (.unit l) → HasType env ctx b (.unit l) → DefEq env ctx a b
  | sEqIrr {ctx : Ctx} {a b ty x y : Expr} :
      HasType env ctx a (.sEq ty x y) → HasType env ctx b (.sEq ty x y) → DefEq env ctx a b
  | sEmptyIrr {ctx : Ctx} {a b : Expr} {l : Level} :
      HasType env ctx a (.sEmpty l) → HasType env ctx b (.sEmpty l) → DefEq env ctx a b
  | squashIrr {ctx : Ctx} {a b ty : Expr} :
      HasType env ctx a (.squash ty) → HasType env ctx b (.squash ty) → DefEq env ctx a b
  | piEta {ctx : Ctx} {f g dom cod : Expr} :
      HasType env ctx f (.pi dom cod) →
      HasType env ctx g (.pi dom cod) →
      DefEq env (ctx.push dom) (.app (lift f 1 0) (.var 0)) (.app (lift g 1 0) (.var 0)) →
      DefEq env ctx f g
  | sigmaEta {ctx : Ctx} {p q fstTy sndTy : Expr} :
      HasType env ctx p (.sigma fstTy sndTy) →
      HasType env ctx q (.sigma fstTy sndTy) →
      DefEq env ctx (.fst p) (.fst q) →
      DefEq env ctx (.snd p) (.snd q) →
      DefEq env ctx p q

  -- Structural congruences
  | congPi {ctx : Ctx} {d1 d2 c1 c2 : Expr} :
      DefEq env ctx d1 d2 → DefEq env (ctx.push d1) c1 c2 → DefEq env ctx (.pi d1 c1) (.pi d2 c2)
  | congLam {ctx : Ctx} {d1 d2 b1 b2 : Expr} :
      DefEq env ctx d1 d2 → DefEq env (ctx.push d1) b1 b2 → DefEq env ctx (.lam d1 b1) (.lam d2 b2)
  | congSigma {ctx : Ctx} {d1 d2 c1 c2 : Expr} :
      DefEq env ctx d1 d2 → DefEq env (ctx.push d1) c1 c2 → DefEq env ctx (.sigma d1 c1) (.sigma d2 c2)
  | congW {ctx : Ctx} {d1 d2 c1 c2 : Expr} :
      DefEq env ctx d1 d2 → DefEq env (ctx.push d1) c1 c2 → DefEq env ctx (.w d1 c1) (.w d2 c2)
  | congSum {ctx : Ctx} {a1 a2 b1 b2 : Expr} :
      DefEq env ctx a1 a2 → DefEq env ctx b1 b2 → DefEq env ctx (.sum a1 b1) (.sum a2 b2)
  | congId {ctx : Ctx} {t1 t2 l1 l2 r1 r2 : Expr} :
      DefEq env ctx t1 t2 → DefEq env ctx l1 l2 → DefEq env ctx r1 r2 →
      DefEq env ctx (.id t1 l1 r1) (.id t2 l2 r2)
  | congSEq {ctx : Ctx} {t1 t2 l1 l2 r1 r2 : Expr} :
      DefEq env ctx t1 t2 → DefEq env ctx l1 l2 → DefEq env ctx r1 r2 →
      DefEq env ctx (.sEq t1 l1 r1) (.sEq t2 l2 r2)
  | congSquash {ctx : Ctx} {t1 t2 : Expr} :
      DefEq env ctx t1 t2 → DefEq env ctx (.squash t1) (.squash t2)
  | congWf {ctx : Ctx} {l : Level} {s1 s2 n1 n2 : Expr} :
      DefEq env ctx s1 s2 → DefEq env (ctx.push s1) n1 n2 →
      DefEq env ctx (.wf l s1 n1) (.wf l s2 n2)
  | congApp {ctx : Ctx} {f1 f2 a1 a2 : Expr} :
      DefEq env ctx f1 f2 → DefEq env ctx a1 a2 → DefEq env ctx (.app f1 a1) (.app f2 a2)
  | congFst {ctx : Ctx} {p1 p2 : Expr} :
      DefEq env ctx p1 p2 → DefEq env ctx (.fst p1) (.fst p2)
  | congSnd {ctx : Ctx} {p1 p2 : Expr} :
      DefEq env ctx p1 p2 → DefEq env ctx (.snd p1) (.snd p2)
  | congSucc {ctx : Ctx} {x y : Expr} :
      DefEq env ctx x y → DefEq env ctx (.succ x) (.succ y)
  | congInl {ctx : Ctx} {lTy rTy a1 b1 x1 a2 b2 x2 : Expr} :
      DefEq env ctx x1 x2 →
      HasType env ctx (.inl a1 b1 x1) (.sum lTy rTy) →
      HasType env ctx (.inl a2 b2 x2) (.sum lTy rTy) →
      DefEq env ctx (.inl a1 b1 x1) (.inl a2 b2 x2)
  | congInr {ctx : Ctx} {lTy rTy a1 b1 y1 a2 b2 y2 : Expr} :
      DefEq env ctx y1 y2 →
      HasType env ctx (.inr a1 b1 y1) (.sum lTy rTy) →
      HasType env ctx (.inr a2 b2 y2) (.sum lTy rTy) →
      DefEq env ctx (.inr a1 b1 y1) (.inr a2 b2 y2)
  | congRefl {ctx : Ctx} {elemTy lhs rhs t1 x1 t2 x2 : Expr} :
      DefEq env ctx x1 x2 →
      HasType env ctx (.refl t1 x1) (.id elemTy lhs rhs) →
      HasType env ctx (.refl t2 x2) (.id elemTy lhs rhs) →
      DefEq env ctx (.refl t1 x1) (.refl t2 x2)
  | congSup {ctx : Ctx} {shape pos s1 p1 a1 f1 s2 p2 a2 f2 : Expr} :
      DefEq env ctx a1 a2 → DefEq env ctx f1 f2 →
      HasType env ctx (.sup s1 p1 a1 f1) (.w shape pos) →
      HasType env ctx (.sup s2 p2 a2 f2) (.w shape pos) →
      DefEq env ctx (.sup s1 p1 a1 f1) (.sup s2 p2 a2 f2)
  | congSupf {ctx : Ctx} {l : Level} {shape arity s1 n1 a1 cs1 s2 n2 a2 cs2 : Expr} :
      DefEq env ctx a1 a2 → DefEq env ctx cs1 cs2 →
      HasType env ctx (.supf l s1 n1 a1 cs1) (.wf l shape arity) →
      HasType env ctx (.supf l s2 n2 a2 cs2) (.wf l shape arity) →
      DefEq env ctx (.supf l s1 n1 a1 cs1) (.supf l s2 n2 a2 cs2)
  | congElimEmpty {ctx : Ctx} {m1 m2 s1 s2 : Expr} {l : Level} :
      DefEq env ctx s1 s2 → DefEq env (ctx.push (.empty l)) m1 m2 →
      DefEq env ctx (.elimEmpty m1 s1) (.elimEmpty m2 s2)
  | congElimSEmpty {ctx : Ctx} {m1 m2 s1 s2 : Expr} {l : Level} :
      HasType env ctx s1 (.sEmpty l) → HasType env ctx s2 (.sEmpty l) →
      DefEq env (ctx.push (.sEmpty l)) m1 m2 →
      DefEq env ctx (.elimSEmpty m1 s1) (.elimSEmpty m2 s2)
  | congElimSquash {ctx : Ctx} {m1 c1 s1 m2 c2 s2 a1 a2 : Expr} :
      HasType env ctx s1 (.squash a1) → HasType env ctx s2 (.squash a2) →
      DefEq env ctx a1 a2 →
      DefEq env (ctx.push (.squash a1)) m1 m2 →
      DefEq env ctx (.elimSquash m1 c1 s1) (.elimSquash m2 c2 s2)
  | congUnsquashEmpty {ctx : Ctx} {s1 s2 : Expr} {l : Level} :
      HasType env ctx s1 (.squash (.empty l)) →
      HasType env ctx s2 (.squash (.empty l)) →
      DefEq env ctx (.unsquashEmpty s1) (.unsquashEmpty s2)
  | congCase {ctx : Ctx} {m1 cl1 cr1 s1 m2 cl2 cr2 s2 lTy rTy : Expr} :
      DefEq env ctx s1 s2 →
      DefEq env (ctx.push (.sum lTy rTy)) m1 m2 →
      DefEq env (ctx.push lTy) cl1 cl2 →
      DefEq env (ctx.push rTy) cr1 cr2 →
      DefEq env ctx (.case m1 cl1 cr1 s1) (.case m2 cl2 cr2 s2)
  | congElimNat {ctx : Ctx} {m1 b1 st1 s1 m2 b2 st2 s2 : Expr} :
      DefEq env ctx s1 s2 →
      DefEq env (ctx.push .nat) m1 m2 →
      DefEq env ctx b1 b2 →
      DefEq env ((ctx.push .nat).push m1) st1 st2 →
      DefEq env ctx (.elimNat m1 b1 st1 s1) (.elimNat m2 b2 st2 s2)
  | congJ {ctx : Ctx} {m1 c1 eq1 m2 c2 eq2 aTy lhs : Expr} :
      DefEq env ctx eq1 eq2 →
      DefEq env ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0))) m1 m2 →
      DefEq env ctx c1 c2 →
      DefEq env ctx (.j m1 c1 eq1) (.j m2 c2 eq2)
  | congElimW {ctx : Ctx} {m1 st1 s1 m2 st2 s2 shape pos : Expr} :
      DefEq env ctx s1 s2 →
      DefEq env (ctx.push (.w shape pos)) m1 m2 →
      DefEq env
        (((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
          (.pi (lift pos 1 0) (subst (lift m1 3 1) (.app (.var 1) (.var 0)))))
        st1 st2 →
      DefEq env ctx (.elimW m1 st1 s1) (.elimW m2 st2 s2)
  | congElimWf {ctx : Ctx} {l : Level} {m1 st1 s1 m2 st2 s2 shape arity : Expr} :
      DefEq env ctx s1 s2 →
      DefEq env (ctx.push (.wf l shape arity)) m1 m2 →
      DefEq env
        (((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
          (.pi (mkFin (lift arity 1 0))
            (subst (lift m1 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))))
        st1 st2 →
      DefEq env ctx (.elimWf m1 st1 s1) (.elimWf m2 st2 s2)

end

/-- Every multi-step reduction `Reduces env a b` is a valid `DefEq`. -/
theorem reduces_to_defEq {env : Env} {ctx : Ctx} {a b : Expr} (h : Reduces env a b) :
    DefEq env ctx a b := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .trans (.step hs) ih

-- ---- Full typing & conversion conservativity of `Expr.natLit` ----

def desugarCtx (ctx : Ctx) : Ctx :=
  ctx.map desugar

theorem desugarCtx_push (ctx : Ctx) (ty : Expr) :
    desugarCtx (ctx.push ty) = (desugarCtx ctx).push (desugar ty) := by
  simp [desugarCtx, Array.map_push]

theorem desugarCtx_lookup (ctx : Ctx) (i : UInt32) (ty : Expr) :
    ctx.lookup i = some ty → (desugarCtx ctx).lookup i = some (desugar ty) := by
  intro h
  simp only [Ctx.lookup, desugarCtx, Array.size_map] at h ⊢
  split at h
  · rename_i hlt
    simp only [hlt, ↓reduceDIte]
    cases h
    rw [Array.getElem_map, desugar_lift]
  · cases h

theorem desugarEnv_get (env : Env) (id : UInt32) (d : Decl) :
    env.get id = some d → (desugarEnv env).get id = some (desugarDecl d) := by
  intro h
  simp only [Env.get, desugarEnv, Array.size_map, Array.getElem_map] at h ⊢
  split at h
  · rename_i hlt
    simp only [hlt, ↓reduceDIte]
    simp [h]
  · cases h

theorem hasType_unaryNat (env : Env) (ctx : Ctx) :
    ∀ n : Nat, HasType env ctx (unaryNat n) .nat
  | 0 => .zero
  | n + 1 => .succ (hasType_unaryNat env ctx n)

private theorem desugar_natLit_eq_succ {n : UInt64} (hn : n ≠ 0) :
    desugar (.natLit n) = .succ (desugar (if n == 1 then .zero else .natLit (n - 1))) := by
  have hn_pos : 0 < n.toNat := by
    cases h0 : n.toNat with
    | zero => exfalso; exact hn (UInt64.toNat_inj.mp (by simpa using h0))
    | succ _ => omega
  by_cases h1 : n = 1
  · subst h1; simp [desugar, unaryNat]
  · have hbeq : (n == 1) = false := beq_false_of_ne h1
    have hsub : (n - 1).toNat = n.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le]
      · simp
      · exact UInt64.le_iff_toNat_le.mpr (by simp; omega)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, desugar, hsub]
    cases hk : n.toNat with
    | zero => omega
    | succ m => simp [unaryNat]

mutual

/-- Full typing & conversion conservativity of `Expr.natLit`:
    every typing derivation in `K0` translates into a `NatLit`-free derivation
    after desugaring `NatLit n ↦ succ^n zero`. -/
theorem desugar_hasType {env : Env} {ctx : Ctx} {e ty : Expr}
    (h : HasType env ctx e ty) :
    HasType (desugarEnv env) (desugarCtx ctx) (desugar e) (desugar ty) :=
  match h with
  | .var hl => .var (desugarCtx_lookup _ _ _ hl)
  | .const hg => .const (desugarEnv_get _ _ _ hg)
  | .sort hne => .sort hne
  | .pi h1 h2 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    rw [desugarCtx_push] at ih2; exact .pi ih1 ih2
  | .lam h1 h2 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    rw [desugarCtx_push] at ih2; exact .lam ih1 ih2
  | .app h1 h2 => by
    rw [desugar_subst]; exact .app (desugar_hasType h1) (desugar_hasType h2)
  | .sigma h1 h2 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    rw [desugarCtx_push] at ih2; exact .sigma ih1 ih2
  | .pair h1 h2 h3 h4 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    have ih4 := desugar_hasType h4
    rw [desugarCtx_push] at ih2; rw [desugar_subst] at ih4
    exact .pair ih1 ih2 ih3 ih4
  | .fst h1 => .fst (desugar_hasType h1)
  | .snd h1 => by rw [desugar_subst]; exact .snd (desugar_hasType h1)
  | .unit => .unit
  | .triv => .triv
  | .empty => .empty
  | .elimEmpty h1 h2 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    rw [desugarCtx_push] at ih2; rw [desugar_subst]
    exact .elimEmpty ih1 ih2
  | .sum h1 h2 => .sum (desugar_hasType h1) (desugar_hasType h2)
  | .inl h1 h2 h3 => .inl (desugar_hasType h1) (desugar_hasType h2) (desugar_hasType h3)
  | .inr h1 h2 h3 => .inr (desugar_hasType h1) (desugar_hasType h2) (desugar_hasType h3)
  | .case h1 h2 h3 h4 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    have ih4 := desugar_hasType h4
    simp only [desugarCtx_push, desugar, desugar_subst, desugar_lift] at ih2 ih3 ih4 ⊢
    exact .case ih1 ih2 ih3 ih4
  | .nat => .nat
  | .zero => .zero
  | .natLit => hasType_unaryNat _ _ _
  | .succ h1 => .succ (desugar_hasType h1)
  | .elimNat h1 h2 h3 h4 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    have ih4 := desugar_hasType h4
    simp only [desugarCtx_push, desugar, desugar_subst, desugar_lift] at ih1 ih2 ih3 ⊢
    exact .elimNat ih1 ih2 ih3 ih4
  | .id h1 h2 h3 => .id (desugar_hasType h1) (desugar_hasType h2) (desugar_hasType h3)
  | .refl h1 h2 => .refl (desugar_hasType h1) (desugar_hasType h2)
  | .j h1 h2 h3 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    simp only [desugarCtx_push, desugar, desugar_subst2, desugar_lift] at ih2 ih3 ⊢
    exact .j ih1 ih2 ih3
  | .sEq h1 h2 h3 => .sEq (desugar_hasType h1) (desugar_hasType h2) (desugar_hasType h3)
  | .sRefl h1 h2 => .sRefl (desugar_hasType h1) (desugar_hasType h2)
  | .sEmpty => .sEmpty
  | .elimSEmpty h1 h2 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    rw [desugarCtx_push] at ih2; rw [desugar_subst]
    exact .elimSEmpty ih1 ih2
  | .squash h1 => .squash (desugar_hasType h1)
  | .mkSquash h1 h2 => .mkSquash (desugar_hasType h1) (desugar_hasType h2)
  | .elimSquash h1 h2 h3 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    simp only [desugarCtx_push, desugar, desugar_subst, desugar_lift] at ih2 ih3 ⊢
    exact .elimSquash ih1 ih2 ih3
  | .unsquashEmpty h1 => .unsquashEmpty (desugar_hasType h1)
  | .w h1 h2 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    rw [desugarCtx_push] at ih2; exact .w ih1 ih2
  | .sup h1 h2 h3 h4 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    have ih4 := desugar_hasType h4
    simp only [desugarCtx_push, desugar, desugar_subst, desugar_lift] at ih2 ih4 ⊢
    exact .sup ih1 ih2 ih3 ih4
  | .elimW h1 h2 h3 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    simp only [desugarCtx_push, desugar, desugar_subst, desugar_lift] at ih2 ih3 ⊢
    exact .elimW ih1 ih2 ih3
  | .wf hl h1 h2 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    rw [desugarCtx_push] at ih2; exact .wf hl ih1 ih2
  | .supf hl h1 h2 h3 h4 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    have ih4 := desugar_hasType h4
    simp only [desugarCtx_push, desugar, desugar_mkVec, desugar_subst] at ih2 ih4 ⊢
    exact .supf hl ih1 ih2 ih3 ih4
  | .elimWf h1 h2 h3 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    simp only [desugarCtx_push, desugar, desugar_mkVec, desugar_mkFin, desugar_mkNth,
      desugar_subst, desugar_lift] at ih2 ih3 ⊢
    exact .elimWf ih1 ih2 ih3
  | .conv h1 h2 => .conv (desugar_hasType h1) (desugar_defEq h2)

theorem desugar_defEq {env : Env} {ctx : Ctx} {a b : Expr}
    (h : DefEq env ctx a b) :
    DefEq (desugarEnv env) (desugarCtx ctx) (desugar a) (desugar b) :=
  match h with
  | .refl _ => .refl _
  | .symm h1 => .symm (desugar_defEq h1)
  | .trans h1 h2 => .trans (desugar_defEq h1) (desugar_defEq h2)
  | .step hs => .step (desugar_step hs)
  | .natLitZero => .refl .zero
  | .natLitSucc hn => by rw [desugar_natLit_eq_succ hn]; exact .refl _
  | .unitEta h1 h2 => .unitEta (desugar_hasType h1) (desugar_hasType h2)
  | .sEqIrr h1 h2 => .sEqIrr (desugar_hasType h1) (desugar_hasType h2)
  | .sEmptyIrr h1 h2 => .sEmptyIrr (desugar_hasType h1) (desugar_hasType h2)
  | .squashIrr h1 h2 => .squashIrr (desugar_hasType h1) (desugar_hasType h2)
  | .piEta h1 h2 h3 => by
    have ih3 := desugar_defEq h3
    simp only [desugarCtx_push, desugar, desugar_lift] at ih3
    exact .piEta (desugar_hasType h1) (desugar_hasType h2) ih3
  | .sigmaEta h1 h2 h3 h4 =>
    .sigmaEta (desugar_hasType h1) (desugar_hasType h2) (desugar_defEq h3) (desugar_defEq h4)
  | .congPi h1 h2 => by
    have ih2 := desugar_defEq h2; rw [desugarCtx_push] at ih2
    exact .congPi (desugar_defEq h1) ih2
  | .congLam h1 h2 => by
    have ih2 := desugar_defEq h2; rw [desugarCtx_push] at ih2
    exact .congLam (desugar_defEq h1) ih2
  | .congSigma h1 h2 => by
    have ih2 := desugar_defEq h2; rw [desugarCtx_push] at ih2
    exact .congSigma (desugar_defEq h1) ih2
  | .congW h1 h2 => by
    have ih2 := desugar_defEq h2; rw [desugarCtx_push] at ih2
    exact .congW (desugar_defEq h1) ih2
  | .congSum h1 h2 => .congSum (desugar_defEq h1) (desugar_defEq h2)
  | .congId h1 h2 h3 => .congId (desugar_defEq h1) (desugar_defEq h2) (desugar_defEq h3)
  | .congSEq h1 h2 h3 => .congSEq (desugar_defEq h1) (desugar_defEq h2) (desugar_defEq h3)
  | .congSquash h1 => .congSquash (desugar_defEq h1)
  | .congWf h1 h2 => by
    have ih2 := desugar_defEq h2; rw [desugarCtx_push] at ih2
    exact .congWf (desugar_defEq h1) ih2
  | .congApp h1 h2 => .congApp (desugar_defEq h1) (desugar_defEq h2)
  | .congFst h1 => .congFst (desugar_defEq h1)
  | .congSnd h1 => .congSnd (desugar_defEq h1)
  | .congSucc h1 => .congSucc (desugar_defEq h1)
  | .congInl h1 h2 h3 => .congInl (desugar_defEq h1) (desugar_hasType h2) (desugar_hasType h3)
  | .congInr h1 h2 h3 => .congInr (desugar_defEq h1) (desugar_hasType h2) (desugar_hasType h3)
  | .congRefl h1 h2 h3 => .congRefl (desugar_defEq h1) (desugar_hasType h2) (desugar_hasType h3)
  | .congSup h1 h2 h3 h4 =>
    .congSup (desugar_defEq h1) (desugar_defEq h2) (desugar_hasType h3) (desugar_hasType h4)
  | .congSupf h1 h2 h3 h4 =>
    .congSupf (desugar_defEq h1) (desugar_defEq h2) (desugar_hasType h3) (desugar_hasType h4)
  | .congElimEmpty h1 h2 => by
    have ih2 := desugar_defEq h2; rw [desugarCtx_push] at ih2
    exact .congElimEmpty (desugar_defEq h1) ih2
  | .congElimSEmpty h1 h2 h3 => by
    have ih3 := desugar_defEq h3; rw [desugarCtx_push] at ih3
    exact .congElimSEmpty (desugar_hasType h1) (desugar_hasType h2) ih3
  | .congElimSquash h1 h2 h3 h4 => by
    have ih4 := desugar_defEq h4; rw [desugarCtx_push] at ih4
    exact .congElimSquash (desugar_hasType h1) (desugar_hasType h2) (desugar_defEq h3) ih4
  | .congUnsquashEmpty h1 h2 =>
    .congUnsquashEmpty (desugar_hasType h1) (desugar_hasType h2)
  | .congCase h1 h2 h3 h4 => by
    have ih2 := desugar_defEq h2
    have ih3 := desugar_defEq h3
    have ih4 := desugar_defEq h4
    simp only [desugarCtx_push, desugar] at ih2 ih3 ih4
    exact .congCase (desugar_defEq h1) ih2 ih3 ih4
  | .congElimNat h1 h2 h3 h4 => by
    have ih2 := desugar_defEq h2
    have ih4 := desugar_defEq h4
    simp only [desugarCtx_push, desugar] at ih2 ih4
    exact .congElimNat (desugar_defEq h1) ih2 (desugar_defEq h3) ih4
  | .congJ h1 h2 h3 => by
    have ih2 := desugar_defEq h2
    simp only [desugarCtx_push, desugar, desugar_lift] at ih2
    exact .congJ (desugar_defEq h1) ih2 (desugar_defEq h3)
  | .congElimW h1 h2 h3 => by
    have ih2 := desugar_defEq h2
    have ih3 := desugar_defEq h3
    simp only [desugarCtx_push, desugar, desugar_subst, desugar_lift] at ih2 ih3
    exact .congElimW (desugar_defEq h1) ih2 ih3
  | .congElimWf h1 h2 h3 => by
    have ih2 := desugar_defEq h2
    have ih3 := desugar_defEq h3
    simp only [desugarCtx_push, desugar, desugar_mkVec, desugar_mkFin, desugar_mkNth,
      desugar_subst, desugar_lift] at ih2 ih3
    exact .congElimWf (desugar_defEq h1) ih2 ih3

end

/-- Corollary: `NatLit` adds zero logical strength (any proof of `Empty^l` in
    `K0` desugars to a `NatLit`-free proof of `Empty^l`). -/
theorem natLit_empty_conservative {env : Env} {e : Expr} {l : Level}
    (h : HasType env #[] e (.empty l)) :
    HasType (desugarEnv env) #[] (desugar e) (.empty l) ∧ NatLitFree (desugar e) := by
  have h1 := desugar_hasType h
  simp only [desugarCtx, Array.map_empty, desugar] at h1
  exact ⟨h1, desugar_natLitFree e⟩

end CoreKernel.Spec
