import CoreKernel.Expr
import CoreKernel.Subst
import CoreKernel.Reduce
import CoreKernel.Check
import CoreKernel.Spec.Reduction
import CoreKernel.Spec.NatLitConservativity

/-!
Typed declarative specification (`CtxWF`, `HasType`, `DefEqTy`, `DefEq`) for `K0`,
plus full typing-and-conversion conservativity of `Expr.natLit` (`desugar_hasType`,
`desugar_defEqTy`, `desugar_defEq`, `natLit_empty_conservative`).

Every conversion rule is **typed** (`DefEq env ctx ty a b` for terms and
`DefEqTy env ctx A B` for types, mirroring `CoreKernel.Check.isDefEq` and
`CoreKernel.Check.isDefEqTy`). Typing conversion is essential for soundness in
the presence of `unitEta`, `piEta`, and proof irrelevance (`sEqIrr`, `sEmptyIrr`,
`squashIrr`): untyped conversion collapses `Sort 0 ≡ Sort 1` via
`(λx:Unit. x) ≡ (λx:Unit. triv)` applied to arbitrary expressions.

Zero `sorry`, zero extra axioms.
-/

namespace CoreKernel.Spec

mutual

/-- Declarative context well-formedness `env ⊢ ctx wf`. -/
inductive CtxWF (env : Env) : Ctx → Prop where
  | nil : CtxWF env #[]
  | cons {ctx : Ctx} {a : Expr} {l : Level} :
      CtxWF env ctx →
      HasType env ctx a (.sort l) →
      CtxWF env (ctx.push a)

/-- Declarative typing judgment `env; ctx ⊢ e : ty` for `K0`. -/
inductive HasType (env : Env) : Ctx → Expr → Expr → Prop where
  | var {ctx : Ctx} {i : Nat} {ty : Expr} :
      CtxWF env ctx →
      ctx.lookup i = some ty →
      HasType env ctx (.var i) ty
  | const {ctx : Ctx} {id : UInt32} {d : Decl} :
      CtxWF env ctx →
      env.get id = some d →
      HasType env ctx (.const id) d.ty
  | sort {ctx : Ctx} {l : Level} :
      CtxWF env ctx →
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
      CtxWF env ctx →
      HasType env ctx (.unit l) (.sort l)
  | triv {ctx : Ctx} {l : Level} :
      CtxWF env ctx →
      HasType env ctx (.triv l) (.unit l)
  | empty {ctx : Ctx} {l : Level} :
      CtxWF env ctx →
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
      CtxWF env ctx →
      HasType env ctx .nat (.sort 0)
  | zero {ctx : Ctx} :
      CtxWF env ctx →
      HasType env ctx .zero .nat
  | natLit {ctx : Ctx} {n : UInt64} :
      CtxWF env ctx →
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
      CtxWF env ctx →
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

  -- Typed conversion rule
  | conv {ctx : Ctx} {e t1 t2 : Expr} :
      HasType env ctx e t1 →
      DefEqTy env ctx t1 t2 →
      HasType env ctx e t2

/-- Declarative typed type-conversion `env; ctx ⊢ A ≡ B type` for `K0`.
    Covers all small types (`A ≡ B : sort l`), the top universe `sort maxLevel`,
    and top-universe dependent function types `Π(x : A). B` arising from `lam`. -/
inductive DefEqTy (env : Env) : Ctx → Expr → Expr → Prop where
  | ofSort {ctx : Ctx} {l : Level} {a b : Expr} :
      DefEq env ctx (.sort l) a b →
      DefEqTy env ctx a b
  | topSort {ctx : Ctx} :
      CtxWF env ctx →
      DefEqTy env ctx (.sort (UInt64.size.toUInt64 - 1)) (.sort (UInt64.size.toUInt64 - 1))
  | topPi {ctx : Ctx} {l1 : Level} {d1 d2 c1 c2 : Expr} :
      DefEq env ctx (.sort l1) d1 d2 →
      DefEqTy env (ctx.push d1) c1 c2 →
      DefEqTy env (ctx.push d2) c2 c2 →
      DefEqTy env ctx (.pi d1 c1) (.pi d2 c2)
  | symm {ctx : Ctx} {a b : Expr} :
      DefEqTy env ctx a b → DefEqTy env ctx b a
  | trans {ctx : Ctx} {a b c : Expr} :
      DefEqTy env ctx a b → DefEqTy env ctx b c → DefEqTy env ctx a c

/-- Declarative typed term-conversion `env; ctx ⊢ a ≡ b : ty` for `K0`:
    equivalence + type conversion + typed δ/β/ι/`natLit` + typed η/irrelevance
    + typed structural congruences. -/
inductive DefEq (env : Env) : Ctx → Expr → Expr → Expr → Prop where
  -- Equivalence and type conversion
  | refl {ctx : Ctx} {a ty : Expr} :
      HasType env ctx a ty → DefEq env ctx ty a a
  | symm {ctx : Ctx} {ty a b : Expr} :
      DefEq env ctx ty a b → DefEq env ctx ty b a
  | trans {ctx : Ctx} {ty a b c : Expr} :
      DefEq env ctx ty a b → DefEq env ctx ty b c → DefEq env ctx ty a c
  | conv {ctx : Ctx} {t1 t2 a b : Expr} :
      DefEq env ctx t1 a b → DefEqTy env ctx t1 t2 → DefEq env ctx t2 a b

  -- Typed δ, β, ι, and `natLit` computation rules
  | delta {ctx : Ctx} {id : UInt32} {d : Decl} {body : Expr} :
      CtxWF env ctx →
      env.get id = some d →
      d.body = some body →
      HasType env #[] body d.ty →
      DefEq env ctx d.ty (.const id) body
  | betaApp {ctx : Ctx} {dom body arg cod : Expr} {l1 : Level} :
      HasType env ctx dom (.sort l1) →
      HasType env (ctx.push dom) body cod →
      HasType env ctx arg dom →
      DefEq env ctx (subst cod arg) (.app (.lam dom body) arg) (subst body arg)
  | betaFst {ctx : Ctx} {aT bT a b : Expr} {l1 l2 : Level} :
      HasType env ctx aT (.sort l1) →
      HasType env (ctx.push aT) bT (.sort l2) →
      HasType env ctx a aT →
      HasType env ctx b (subst bT a) →
      DefEq env ctx aT (.fst (.pair aT bT a b)) a
  | betaSnd {ctx : Ctx} {aT bT a b : Expr} {l1 l2 : Level} :
      HasType env ctx aT (.sort l1) →
      HasType env (ctx.push aT) bT (.sort l2) →
      HasType env ctx a aT →
      HasType env ctx b (subst bT a) →
      DefEq env ctx (subst bT a) (.snd (.pair aT bT a b)) b
  | natLitZero {ctx : Ctx} :
      CtxWF env ctx →
      DefEq env ctx .nat (.natLit 0) .zero
  | natLitSucc {ctx : Ctx} {n : UInt64} (hn : n ≠ 0) :
      CtxWF env ctx →
      DefEq env ctx .nat (.natLit n) (.succ (if n == 1 then .zero else .natLit (n - 1)))
  | iotaNatZero {ctx : Ctx} {m b st : Expr} {lm : Level} :
      HasType env (ctx.push .nat) m (.sort lm) →
      HasType env ctx b (subst m .zero) →
      HasType env ((ctx.push .nat).push m) st (subst (lift m 2 1) (.succ (.var 1))) →
      DefEq env ctx (subst m .zero) (.elimNat m b st .zero) b
  | iotaNatLitZero {ctx : Ctx} {m b st : Expr} {lm : Level} :
      HasType env (ctx.push .nat) m (.sort lm) →
      HasType env ctx b (subst m .zero) →
      HasType env ((ctx.push .nat).push m) st (subst (lift m 2 1) (.succ (.var 1))) →
      DefEq env ctx (subst m (.natLit 0)) (.elimNat m b st (.natLit 0)) b
  | iotaNatLitSucc {ctx : Ctx} {m b st : Expr} {lm : Level} {n : UInt64} (hn : n ≠ 0) :
      HasType env (ctx.push .nat) m (.sort lm) →
      HasType env ctx b (subst m .zero) →
      HasType env ((ctx.push .nat).push m) st (subst (lift m 2 1) (.succ (.var 1))) →
      DefEq env ctx (subst m (.natLit n))
        (.elimNat m b st (.natLit n))
        (let k := if n == 1 then .zero else .natLit (n - 1)
         subst2 st k (.elimNat m b st k))
  | iotaNatSucc {ctx : Ctx} {m b st k : Expr} {lm : Level} :
      HasType env (ctx.push .nat) m (.sort lm) →
      HasType env ctx b (subst m .zero) →
      HasType env ((ctx.push .nat).push m) st (subst (lift m 2 1) (.succ (.var 1))) →
      HasType env ctx k .nat →
      DefEq env ctx (subst m (.succ k))
        (.elimNat m b st (.succ k))
        (subst2 st k (.elimNat m b st k))
  | iotaCaseInl {ctx : Ctx} {m cl cr lTy rTy a : Expr} {l1 l2 lm : Level} :
      HasType env ctx lTy (.sort l1) →
      HasType env ctx rTy (.sort l2) →
      HasType env ctx a lTy →
      HasType env (ctx.push (.sum lTy rTy)) m (.sort lm) →
      HasType env (ctx.push lTy) cl (subst (lift m 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) →
      HasType env (ctx.push rTy) cr (subst (lift m 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) →
      DefEq env ctx (subst m (.inl lTy rTy a)) (.case m cl cr (.inl lTy rTy a)) (subst cl a)
  | iotaCaseInr {ctx : Ctx} {m cl cr lTy rTy b : Expr} {l1 l2 lm : Level} :
      HasType env ctx lTy (.sort l1) →
      HasType env ctx rTy (.sort l2) →
      HasType env ctx b rTy →
      HasType env (ctx.push (.sum lTy rTy)) m (.sort lm) →
      HasType env (ctx.push lTy) cl (subst (lift m 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) →
      HasType env (ctx.push rTy) cr (subst (lift m 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) →
      DefEq env ctx (subst m (.inr lTy rTy b)) (.case m cl cr (.inr lTy rTy b)) (subst cr b)
  | iotaJ {ctx : Ctx} {m b aTy a : Expr} {l lm : Level} :
      HasType env ctx aTy (.sort l) →
      HasType env ctx a aTy →
      HasType env ((ctx.push aTy).push (.id (lift aTy 1 0) (lift a 1 0) (.var 0))) m (.sort lm) →
      HasType env ctx b (subst2 m a (.refl aTy a)) →
      DefEq env ctx (subst2 m a (.refl aTy a)) (.j m b (.refl aTy a)) b
  | iotaUnsquashEmpty {ctx : Ctx} {a : Expr} {l : Level} :
      HasType env ctx a (.empty l) →
      DefEq env ctx (.empty l) (.unsquashEmpty (.mkSquash (.empty l) a)) a
  | iotaW {ctx : Ctx} {m st shape pos a f : Expr} {l1 l2 lm : Level} :
      HasType env ctx shape (.sort l1) →
      HasType env (ctx.push shape) pos (.sort l2) →
      HasType env ctx a shape →
      HasType env ctx f (.pi (subst pos a) (lift (.w shape pos) 1 0)) →
      HasType env (ctx.push (.w shape pos)) m (.sort lm) →
      HasType env
        (((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
          (.pi (lift pos 1 0) (subst (lift m 3 1) (.app (.var 1) (.var 0)))))
        st (subst (lift m 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1))) →
      DefEq env ctx (subst m (.sup shape pos a f))
        (.elimW m st (.sup shape pos a f))
        (let dom := subst pos a
         let ih := .lam dom (.elimW (lift m 1 1) (lift st 1 3) (.app (lift f 1 0) (.var 0)))
         subst3 st a f ih)
  | iotaWf {ctx : Ctx} {l : Level} {m st shape arity a cs : Expr} {lm : Level} :
      l ≠ UInt64.size.toUInt64 - 1 →
      HasType env ctx shape (.sort l) →
      HasType env (ctx.push shape) arity .nat →
      HasType env ctx a shape →
      HasType env ctx cs (mkVec l (.wf l shape arity) (subst arity a)) →
      HasType env (ctx.push (.wf l shape arity)) m (.sort lm) →
      HasType env
        (((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
          (.pi (mkFin (lift arity 1 0))
            (subst (lift m 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))))
        st (subst (lift m 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1))) →
      DefEq env ctx (subst m (.supf l shape arity a cs))
        (.elimWf m st (.supf l shape arity a cs))
        (let wfTy := .wf l shape arity
         let nA := subst arity a
         let child := mkNth l (lift wfTy 1 0) (lift nA 1 0) (lift cs 1 0) (.var 0)
         let ih := .lam (mkFin nA) (.elimWf (lift m 1 1) (lift st 1 3) child)
         subst3 st a cs ih)

  -- Typed η and proof-irrelevance rules
  | unitEta {ctx : Ctx} {a b : Expr} {l : Level} :
      HasType env ctx a (.unit l) → HasType env ctx b (.unit l) →
      DefEq env ctx (.unit l) a b
  | sEqIrr {ctx : Ctx} {a b ty x y : Expr} :
      HasType env ctx a (.sEq ty x y) → HasType env ctx b (.sEq ty x y) →
      DefEq env ctx (.sEq ty x y) a b
  | sEmptyIrr {ctx : Ctx} {a b : Expr} {l : Level} :
      HasType env ctx a (.sEmpty l) → HasType env ctx b (.sEmpty l) →
      DefEq env ctx (.sEmpty l) a b
  | squashIrr {ctx : Ctx} {a b ty : Expr} :
      HasType env ctx a (.squash ty) → HasType env ctx b (.squash ty) →
      DefEq env ctx (.squash ty) a b
  | piEta {ctx : Ctx} {f g dom cod : Expr} {l1 : Level} :
      HasType env ctx dom (.sort l1) →
      HasType env ctx f (.pi dom cod) →
      HasType env ctx g (.pi dom cod) →
      DefEq env (ctx.push dom) cod (.app (lift f 1 0) (.var 0)) (.app (lift g 1 0) (.var 0)) →
      DefEq env ctx (.pi dom cod) f g
  | sigmaEta {ctx : Ctx} {p q fstTy sndTy : Expr} {l1 l2 : Level} :
      HasType env ctx fstTy (.sort l1) →
      HasType env (ctx.push fstTy) sndTy (.sort l2) →
      HasType env ctx p (.sigma fstTy sndTy) →
      HasType env ctx q (.sigma fstTy sndTy) →
      DefEq env ctx fstTy (.fst p) (.fst q) →
      DefEq env ctx (subst sndTy (.fst p)) (.snd p) (.snd q) →
      DefEq env ctx (.sigma fstTy sndTy) p q

  -- Typed structural congruences (type formers)
  | congPi {ctx : Ctx} {d1 d2 c1 c2 : Expr} {l1 l2 : Level} :
      DefEq env ctx (.sort l1) d1 d2 →
      DefEq env (ctx.push d1) (.sort l2) c1 c2 →
      HasType env (ctx.push d2) c2 (.sort l2) →
      DefEq env ctx (.sort (max l1 l2)) (.pi d1 c1) (.pi d2 c2)
  | congSigma {ctx : Ctx} {d1 d2 c1 c2 : Expr} {l1 l2 : Level} :
      DefEq env ctx (.sort l1) d1 d2 →
      DefEq env (ctx.push d1) (.sort l2) c1 c2 →
      HasType env (ctx.push d2) c2 (.sort l2) →
      DefEq env ctx (.sort (max l1 l2)) (.sigma d1 c1) (.sigma d2 c2)
  | congW {ctx : Ctx} {d1 d2 c1 c2 : Expr} {l1 l2 : Level} :
      DefEq env ctx (.sort l1) d1 d2 →
      DefEq env (ctx.push d1) (.sort l2) c1 c2 →
      HasType env (ctx.push d2) c2 (.sort l2) →
      DefEq env ctx (.sort (max l1 l2)) (.w d1 c1) (.w d2 c2)
  | congSum {ctx : Ctx} {a1 a2 b1 b2 : Expr} {l1 l2 : Level} :
      DefEq env ctx (.sort l1) a1 a2 →
      DefEq env ctx (.sort l2) b1 b2 →
      DefEq env ctx (.sort (max l1 l2)) (.sum a1 b1) (.sum a2 b2)
  | congId {ctx : Ctx} {t1 t2 l1 l2 r1 r2 : Expr} {lv : Level} :
      DefEq env ctx (.sort lv) t1 t2 →
      DefEq env ctx t1 l1 l2 →
      DefEq env ctx t1 r1 r2 →
      DefEq env ctx (.sort lv) (.id t1 l1 r1) (.id t2 l2 r2)
  | congSEq {ctx : Ctx} {t1 t2 l1 l2 r1 r2 : Expr} {lv : Level} :
      DefEq env ctx (.sort lv) t1 t2 →
      DefEq env ctx t1 l1 l2 →
      DefEq env ctx t1 r1 r2 →
      DefEq env ctx (.sort lv) (.sEq t1 l1 r1) (.sEq t2 l2 r2)
  | congSquash {ctx : Ctx} {t1 t2 : Expr} {lv : Level} :
      DefEq env ctx (.sort lv) t1 t2 →
      DefEq env ctx (.sort lv) (.squash t1) (.squash t2)
  | congWf {ctx : Ctx} {l : Level} {s1 s2 n1 n2 : Expr} :
      l ≠ UInt64.size.toUInt64 - 1 →
      DefEq env ctx (.sort l) s1 s2 →
      DefEq env (ctx.push s1) .nat n1 n2 →
      HasType env (ctx.push s2) n2 .nat →
      DefEq env ctx (.sort l) (.wf l s1 n1) (.wf l s2 n2)

  -- Typed structural congruences (terms & eliminators)
  | congApp {ctx : Ctx} {f1 f2 a1 a2 dom cod : Expr} :
      DefEq env ctx (.pi dom cod) f1 f2 →
      DefEq env ctx dom a1 a2 →
      DefEqTy env ctx (subst cod a2) (subst cod a1) →
      DefEq env ctx (subst cod a1) (.app f1 a1) (.app f2 a2)
  | congFst {ctx : Ctx} {p1 p2 aT bT : Expr} :
      DefEq env ctx (.sigma aT bT) p1 p2 →
      DefEq env ctx aT (.fst p1) (.fst p2)
  | congSnd {ctx : Ctx} {p1 p2 aT bT : Expr} :
      DefEq env ctx (.sigma aT bT) p1 p2 →
      DefEqTy env ctx (subst bT (.fst p2)) (subst bT (.fst p1)) →
      DefEq env ctx (subst bT (.fst p1)) (.snd p1) (.snd p2)
  | congSucc {ctx : Ctx} {x y : Expr} :
      DefEq env ctx .nat x y →
      DefEq env ctx .nat (.succ x) (.succ y)
  | congInl {ctx : Ctx} {lTy rTy a1 b1 x1 a2 b2 x2 : Expr} :
      DefEq env ctx lTy x1 x2 →
      HasType env ctx (.inl a1 b1 x1) (.sum lTy rTy) →
      HasType env ctx (.inl a2 b2 x2) (.sum lTy rTy) →
      DefEq env ctx (.sum lTy rTy) (.inl a1 b1 x1) (.inl a2 b2 x2)
  | congInr {ctx : Ctx} {lTy rTy a1 b1 y1 a2 b2 y2 : Expr} :
      DefEq env ctx rTy y1 y2 →
      HasType env ctx (.inr a1 b1 y1) (.sum lTy rTy) →
      HasType env ctx (.inr a2 b2 y2) (.sum lTy rTy) →
      DefEq env ctx (.sum lTy rTy) (.inr a1 b1 y1) (.inr a2 b2 y2)
  | congRefl {ctx : Ctx} {elemTy lhs rhs t1 x1 t2 x2 : Expr} :
      DefEq env ctx elemTy x1 x2 →
      HasType env ctx (.refl t1 x1) (.id elemTy lhs rhs) →
      HasType env ctx (.refl t2 x2) (.id elemTy lhs rhs) →
      DefEq env ctx (.id elemTy lhs rhs) (.refl t1 x1) (.refl t2 x2)
  | congSup {ctx : Ctx} {shape pos s1 p1 a1 f1 s2 p2 a2 f2 : Expr} :
      DefEq env ctx shape a1 a2 →
      DefEq env ctx (.pi (subst pos a1) (lift (.w shape pos) 1 0)) f1 f2 →
      HasType env ctx (.sup s1 p1 a1 f1) (.w shape pos) →
      HasType env ctx (.sup s2 p2 a2 f2) (.w shape pos) →
      DefEq env ctx (.w shape pos) (.sup s1 p1 a1 f1) (.sup s2 p2 a2 f2)
  | congSupf {ctx : Ctx} {l : Level} {shape arity s1 n1 a1 cs1 s2 n2 a2 cs2 : Expr} :
      DefEq env ctx shape a1 a2 →
      DefEq env ctx (mkVec l (.wf l shape arity) (subst arity a1)) cs1 cs2 →
      HasType env ctx (.supf l s1 n1 a1 cs1) (.wf l shape arity) →
      HasType env ctx (.supf l s2 n2 a2 cs2) (.wf l shape arity) →
      DefEq env ctx (.wf l shape arity) (.supf l s1 n1 a1 cs1) (.supf l s2 n2 a2 cs2)
  | congElimEmpty {ctx : Ctx} {m1 m2 s1 s2 : Expr} {ls lm : Level} :
      DefEq env ctx (.empty ls) s1 s2 →
      DefEq env (ctx.push (.empty ls)) (.sort lm) m1 m2 →
      DefEqTy env ctx (subst m2 s2) (subst m1 s1) →
      DefEq env ctx (subst m1 s1) (.elimEmpty m1 s1) (.elimEmpty m2 s2)
  | congElimSEmpty {ctx : Ctx} {m1 m2 s1 s2 : Expr} {ls lm : Level} :
      HasType env ctx s1 (.sEmpty ls) →
      HasType env ctx s2 (.sEmpty ls) →
      DefEq env (ctx.push (.sEmpty ls)) (.sort lm) m1 m2 →
      DefEqTy env ctx (subst m2 s2) (subst m1 s1) →
      DefEq env ctx (subst m1 s1) (.elimSEmpty m1 s1) (.elimSEmpty m2 s2)
  | congUnsquashEmpty {ctx : Ctx} {s1 s2 : Expr} {l : Level} :
      HasType env ctx s1 (.squash (.empty l)) →
      HasType env ctx s2 (.squash (.empty l)) →
      DefEq env ctx (.empty l) (.unsquashEmpty s1) (.unsquashEmpty s2)
  | congCase {ctx : Ctx} {m1 cl1 cr1 s1 m2 cl2 cr2 s2 lTy rTy : Expr} {l1 l2 lm : Level} :
      HasType env ctx lTy (.sort l1) →
      HasType env ctx rTy (.sort l2) →
      DefEq env ctx (.sum lTy rTy) s1 s2 →
      DefEq env (ctx.push (.sum lTy rTy)) (.sort lm) m1 m2 →
      DefEq env (ctx.push lTy)
        (subst (lift m1 1 1) (.inl (lift lTy 1 0) (lift rTy 1 0) (.var 0))) cl1 cl2 →
      DefEq env (ctx.push rTy)
        (subst (lift m1 1 1) (.inr (lift lTy 1 0) (lift rTy 1 0) (.var 0))) cr1 cr2 →
      HasType env ctx (.case m2 cl2 cr2 s2) (subst m1 s1) →
      DefEq env ctx (subst m1 s1) (.case m1 cl1 cr1 s1) (.case m2 cl2 cr2 s2)
  | congElimNat {ctx : Ctx} {m1 b1 st1 s1 m2 b2 st2 s2 : Expr} {lm : Level} :
      DefEq env ctx .nat s1 s2 →
      DefEq env (ctx.push .nat) (.sort lm) m1 m2 →
      DefEq env ctx (subst m1 .zero) b1 b2 →
      DefEq env ((ctx.push .nat).push m1) (subst (lift m1 2 1) (.succ (.var 1))) st1 st2 →
      HasType env ctx (.elimNat m2 b2 st2 s2) (subst m1 s1) →
      DefEq env ctx (subst m1 s1) (.elimNat m1 b1 st1 s1) (.elimNat m2 b2 st2 s2)
  | congJ {ctx : Ctx} {m1 c1 eq1 m2 c2 eq2 aTy lhs rhs : Expr} {la lm : Level} :
      HasType env ctx aTy (.sort la) →
      HasType env ctx lhs aTy →
      DefEq env ctx (.id aTy lhs rhs) eq1 eq2 →
      DefEq env ((ctx.push aTy).push (.id (lift aTy 1 0) (lift lhs 1 0) (.var 0)))
        (.sort lm) m1 m2 →
      DefEq env ctx (subst2 m1 lhs (.refl aTy lhs)) c1 c2 →
      HasType env ctx (.j m2 c2 eq2) (subst2 m1 rhs eq1) →
      DefEq env ctx (subst2 m1 rhs eq1) (.j m1 c1 eq1) (.j m2 c2 eq2)
  | congElimW {ctx : Ctx} {m1 st1 s1 m2 st2 s2 shape pos : Expr} {l1 l2 lm : Level} :
      HasType env ctx shape (.sort l1) →
      HasType env (ctx.push shape) pos (.sort l2) →
      DefEq env ctx (.w shape pos) s1 s2 →
      DefEq env (ctx.push (.w shape pos)) (.sort lm) m1 m2 →
      DefEq env
        (((ctx.push shape).push (.pi pos (lift (.w shape pos) 2 0))).push
          (.pi (lift pos 1 0) (subst (lift m1 3 1) (.app (.var 1) (.var 0)))))
        (subst (lift m1 3 1) (.sup (lift shape 3 0) (lift pos 3 1) (.var 2) (.var 1)))
        st1 st2 →
      HasType env ctx (.elimW m2 st2 s2) (subst m1 s1) →
      DefEq env ctx (subst m1 s1) (.elimW m1 st1 s1) (.elimW m2 st2 s2)
  | congElimWf {ctx : Ctx} {l : Level} {m1 st1 s1 m2 st2 s2 shape arity : Expr} {lm : Level} :
      l ≠ UInt64.size.toUInt64 - 1 →
      HasType env ctx shape (.sort l) →
      HasType env (ctx.push shape) arity .nat →
      DefEq env ctx (.wf l shape arity) s1 s2 →
      DefEq env (ctx.push (.wf l shape arity)) (.sort lm) m1 m2 →
      DefEq env
        (((ctx.push shape).push (mkVec l (lift (.wf l shape arity) 1 0) arity)).push
          (.pi (mkFin (lift arity 1 0))
            (subst (lift m1 3 1) (mkNth l (lift (.wf l shape arity) 3 0) (lift arity 2 0) (.var 1) (.var 0)))))
        (subst (lift m1 3 1) (.supf l (lift shape 3 0) (lift arity 3 1) (.var 2) (.var 1)))
        st1 st2 →
      HasType env ctx (.elimWf m2 st2 s2) (subst m1 s1) →
      DefEq env ctx (subst m1 s1) (.elimWf m1 st1 s1) (.elimWf m2 st2 s2)

end

/-- `IsType env ctx a`: `a` is a valid declarative type (`env; ctx ⊢ a ≡ a type`). -/
abbrev IsType (env : Env) (ctx : Ctx) (a : Expr) : Prop :=
  DefEqTy env ctx a a

theorem HasType.isType {env : Env} {ctx : Ctx} {a : Expr} {l : Level}
    (h : HasType env ctx a (.sort l)) : IsType env ctx a :=
  .ofSort (.refl h)

theorem isType_sort {env : Env} {ctx : Ctx} (hwf : CtxWF env ctx) (l : Level) :
    IsType env ctx (.sort l) := by
  by_cases hmax : l = UInt64.size.toUInt64 - 1
  · subst hmax; exact .topSort hwf
  · exact .ofSort (.refl (.sort hwf hmax))

theorem DefEqTy.isType_left {env : Env} {ctx : Ctx} {a b : Expr}
    (h : DefEqTy env ctx a b) : IsType env ctx a :=
  .trans h (.symm h)

theorem DefEqTy.isType_right {env : Env} {ctx : Ctx} {a b : Expr}
    (h : DefEqTy env ctx a b) : IsType env ctx b :=
  .trans (.symm h) h

/-- Unconditional context well-formedness presupposition for `HasType`. -/
theorem hasType_ctxWF {env : Env} {ctx : Ctx} {e ty : Expr}
    (h : HasType env ctx e ty) : CtxWF env ctx :=
  match h with
  | .var hwf _ | .const hwf _ | .sort hwf _ | .unit hwf | .triv hwf
  | .empty hwf | .nat hwf | .zero hwf | .natLit hwf | .sEmpty hwf => hwf
  | .pi h1 _ | .lam h1 _ | .app h1 _ | .sigma h1 _ | .pair h1 _ _ _
  | .fst h1 | .snd h1 | .elimEmpty h1 _ | .sum h1 _ | .inl h1 _ _ | .inr h1 _ _
  | .case h1 _ _ _ | .succ h1 | .elimNat _ h1 _ _ | .id h1 _ _ | .refl h1 _
  | .j h1 _ _ | .sEq h1 _ _ | .sRefl h1 _ | .elimSEmpty h1 _ | .squash h1
  | .mkSquash h1 _ | .elimSquash h1 _ _ | .unsquashEmpty h1 | .w h1 _
  | .sup h1 _ _ _ | .elimW h1 _ _ | .wf _ h1 _ | .supf _ h1 _ _ _ | .elimWf h1 _ _
  | .conv h1 _ => hasType_ctxWF h1

mutual

theorem defEqTy_ctxWF {env : Env} {ctx : Ctx} {a b : Expr}
    (h : DefEqTy env ctx a b) : CtxWF env ctx :=
  match h with
  | .ofSort h1 => defEq_ctxWF h1
  | .topSort hwf => hwf
  | .topPi h1 _ _ => defEq_ctxWF h1
  | .symm h1 | .trans h1 _ => defEqTy_ctxWF h1

theorem defEq_ctxWF {env : Env} {ctx : Ctx} {ty a b : Expr}
    (h : DefEq env ctx ty a b) : CtxWF env ctx :=
  match h with
  | .refl h1 => hasType_ctxWF h1
  | .symm h1 | .trans h1 _ | .conv h1 _ => defEq_ctxWF h1
  | .delta hwf _ _ _ | .natLitZero hwf | .natLitSucc _ hwf => hwf
  | .betaApp h1 _ _ | .betaFst h1 _ _ _ | .betaSnd h1 _ _ _
  | .iotaNatZero _ h1 _ | .iotaNatLitZero _ h1 _ | .iotaNatLitSucc _ _ h1 _
  | .iotaNatSucc _ h1 _ _ | .iotaCaseInl h1 _ _ _ _ _ | .iotaCaseInr h1 _ _ _ _ _
  | .iotaJ h1 _ _ _ | .iotaUnsquashEmpty h1 | .iotaW h1 _ _ _ _ _ | .iotaWf _ h1 _ _ _ _ _
  | .unitEta h1 _ | .sEqIrr h1 _ | .sEmptyIrr h1 _ | .squashIrr h1 _
  | .piEta h1 _ _ _ | .sigmaEta h1 _ _ _ _ _
  | .congElimSEmpty h1 _ _ _ | .congUnsquashEmpty h1 _
  | .congCase h1 _ _ _ _ _ _ | .congJ h1 _ _ _ _ _
  | .congElimW h1 _ _ _ _ _ | .congElimWf _ h1 _ _ _ _ _ => hasType_ctxWF h1
  | .congPi h1 _ _ | .congSigma h1 _ _ | .congW h1 _ _ | .congSum h1 _
  | .congId h1 _ _ | .congSEq h1 _ _ | .congSquash h1 | .congWf _ h1 _ _
  | .congApp h1 _ _ | .congFst h1 | .congSnd h1 _ | .congSucc h1
  | .congInl h1 _ _ | .congInr h1 _ _ | .congRefl h1 _ _
  | .congSup h1 _ _ _ | .congSupf h1 _ _ _ | .congElimEmpty h1 _ _
  | .congElimNat h1 _ _ _ _ => defEq_ctxWF h1

end

-- ---- Full typing & conversion conservativity of `Expr.natLit` ----

def desugarCtx (ctx : Ctx) : Ctx :=
  ctx.map desugar

theorem desugarCtx_push (ctx : Ctx) (ty : Expr) :
    desugarCtx (ctx.push ty) = (desugarCtx ctx).push (desugar ty) := by
  simp [desugarCtx, Array.map_push]

theorem desugarCtx_lookup (ctx : Ctx) (i : Nat) (ty : Expr) :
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

theorem hasType_unaryNat (env : Env) {ctx : Ctx} (hwf : CtxWF env ctx) :
    ∀ n : Nat, HasType env ctx (unaryNat n) .nat
  | 0 => .zero hwf
  | n + 1 => .succ (hasType_unaryNat env hwf n)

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

theorem desugar_ctxWF {env : Env} {ctx : Ctx} (h : CtxWF env ctx) :
    CtxWF (desugarEnv env) (desugarCtx ctx) :=
  match h with
  | .nil => by simpa [desugarCtx] using CtxWF.nil
  | .cons h1 h2 => by
    rw [desugarCtx_push]
    exact .cons (desugar_ctxWF h1) (desugar_hasType h2)

/-- Full typing & conversion conservativity of `Expr.natLit`:
    every typing derivation in `K0` translates into a `NatLit`-free derivation
    after desugaring `NatLit n ↦ succ^n zero`. -/
theorem desugar_hasType {env : Env} {ctx : Ctx} {e ty : Expr}
    (h : HasType env ctx e ty) :
    HasType (desugarEnv env) (desugarCtx ctx) (desugar e) (desugar ty) :=
  match h with
  | .var hwf hl => .var (desugar_ctxWF hwf) (desugarCtx_lookup _ _ _ hl)
  | .const hwf hg => .const (desugar_ctxWF hwf) (desugarEnv_get _ _ _ hg)
  | .sort hwf hne => .sort (desugar_ctxWF hwf) hne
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
  | .unit hwf => .unit (desugar_ctxWF hwf)
  | .triv hwf => .triv (desugar_ctxWF hwf)
  | .empty hwf => .empty (desugar_ctxWF hwf)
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
  | .nat hwf => .nat (desugar_ctxWF hwf)
  | .zero hwf => .zero (desugar_ctxWF hwf)
  | .natLit hwf => hasType_unaryNat _ (desugar_ctxWF hwf) _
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
  | .sEmpty hwf => .sEmpty (desugar_ctxWF hwf)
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
  | .conv h1 h2 => .conv (desugar_hasType h1) (desugar_defEqTy h2)

theorem desugar_defEqTy {env : Env} {ctx : Ctx} {a b : Expr}
    (h : DefEqTy env ctx a b) :
    DefEqTy (desugarEnv env) (desugarCtx ctx) (desugar a) (desugar b) :=
  match h with
  | .ofSort h1 => .ofSort (desugar_defEq h1)
  | .topSort hwf => .topSort (desugar_ctxWF hwf)
  | .topPi h1 h2 h3 => by
    have ih2 := desugar_defEqTy h2; rw [desugarCtx_push] at ih2
    have ih3 := desugar_defEqTy h3; rw [desugarCtx_push] at ih3
    exact .topPi (desugar_defEq h1) ih2 ih3
  | .symm h1 => .symm (desugar_defEqTy h1)
  | .trans h1 h2 => .trans (desugar_defEqTy h1) (desugar_defEqTy h2)

theorem desugar_defEq {env : Env} {ctx : Ctx} {ty a b : Expr}
    (h : DefEq env ctx ty a b) :
    DefEq (desugarEnv env) (desugarCtx ctx) (desugar ty) (desugar a) (desugar b) :=
  match h with
  | .refl h1 => .refl (desugar_hasType h1)
  | .symm h1 => .symm (desugar_defEq h1)
  | .trans h1 h2 => .trans (desugar_defEq h1) (desugar_defEq h2)
  | .conv h1 h2 => .conv (desugar_defEq h1) (desugar_defEqTy h2)
  | @DefEq.delta _ _ id d body hwf hg hb hty => by
    have hg' := desugarEnv_get _ _ _ hg
    have hb' : (desugarDecl d).body = some (desugar body) := by simp [desugarDecl, hb]
    have hty' : HasType (desugarEnv env) #[] (desugar body) (desugarDecl d).ty := by
      simpa [desugarCtx, desugarDecl] using desugar_hasType hty
    exact .delta (desugar_ctxWF hwf) hg' hb' hty'
  | .betaApp h1 h2 h3 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    rw [desugarCtx_push] at ih2
    simp only [desugar, desugar_subst]
    exact .betaApp ih1 ih2 ih3
  | .betaFst h1 h2 h3 h4 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    have ih4 := desugar_hasType h4
    rw [desugarCtx_push] at ih2; rw [desugar_subst] at ih4
    exact .betaFst ih1 ih2 ih3 ih4
  | .betaSnd h1 h2 h3 h4 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    have ih4 := desugar_hasType h4
    rw [desugarCtx_push] at ih2; rw [desugar_subst] at ih4
    rw [desugar_subst]
    exact .betaSnd ih1 ih2 ih3 ih4
  | .natLitZero hwf => .refl (.zero (desugar_ctxWF hwf))
  | @DefEq.natLitSucc _ _ n hn hwf => by
    rw [desugar_natLit_eq_succ hn]
    have hwf' := desugar_ctxWF hwf
    have hk : HasType (desugarEnv env) (desugarCtx ctx)
        (desugar (if n == 1 then .zero else .natLit (n - 1))) .nat := by
      split
      · exact .zero hwf'
      · exact hasType_unaryNat _ hwf' _
    simpa [desugar] using DefEq.refl (.succ hk)
  | .iotaNatZero h1 h2 h3 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    simp only [desugarCtx_push, desugar, desugar_subst, desugar_lift] at ih1 ih2 ih3 ⊢
    exact .iotaNatZero ih1 ih2 ih3
  | .iotaNatLitZero h1 h2 h3 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    simp only [desugarCtx_push, desugar, desugar_subst, desugar_lift] at ih1 ih2 ih3 ⊢
    exact .iotaNatZero ih1 ih2 ih3
  | @DefEq.iotaNatLitSucc _ _ m b st lm n hn h1 h2 h3 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    have hwf' : CtxWF (desugarEnv env) (desugarCtx ctx) := hasType_ctxWF ih2
    have hk : HasType (desugarEnv env) (desugarCtx ctx)
        (desugar (if n == 1 then .zero else .natLit (n - 1))) .nat := by
      split
      · exact .zero hwf'
      · exact hasType_unaryNat _ hwf' _
    have hns : unaryNat n.toNat = .succ (desugar (if n == 1 then .zero else .natLit (n - 1))) :=
      desugar_natLit_eq_succ hn
    simp only [desugarCtx_push, desugar, desugar_subst, desugar_lift] at ih1 ih2 ih3 ⊢
    rw [desugar_subst2, hns]
    simpa only [desugar] using DefEq.iotaNatSucc ih1 ih2 ih3 hk
  | .iotaNatSucc h1 h2 h3 h4 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    have ih4 := desugar_hasType h4
    simp only [desugarCtx_push, desugar, desugar_subst, desugar_subst2, desugar_lift] at ih1 ih2 ih3 ⊢
    exact .iotaNatSucc ih1 ih2 ih3 ih4
  | .iotaCaseInl h1 h2 h3 h4 h5 h6 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    have ih4 := desugar_hasType h4
    have ih5 := desugar_hasType h5
    have ih6 := desugar_hasType h6
    simp only [desugarCtx_push, desugar, desugar_subst, desugar_lift] at ih4 ih5 ih6 ⊢
    exact .iotaCaseInl ih1 ih2 ih3 ih4 ih5 ih6
  | .iotaCaseInr h1 h2 h3 h4 h5 h6 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    have ih4 := desugar_hasType h4
    have ih5 := desugar_hasType h5
    have ih6 := desugar_hasType h6
    simp only [desugarCtx_push, desugar, desugar_subst, desugar_lift] at ih4 ih5 ih6 ⊢
    exact .iotaCaseInr ih1 ih2 ih3 ih4 ih5 ih6
  | .iotaJ h1 h2 h3 h4 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    have ih4 := desugar_hasType h4
    simp only [desugarCtx_push, desugar, desugar_subst2, desugar_lift] at ih3 ih4 ⊢
    exact .iotaJ ih1 ih2 ih3 ih4
  | .iotaUnsquashEmpty h1 => .iotaUnsquashEmpty (desugar_hasType h1)
  | .iotaW h1 h2 h3 h4 h5 h6 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    have ih4 := desugar_hasType h4
    have ih5 := desugar_hasType h5
    have ih6 := desugar_hasType h6
    simp only [desugarCtx_push, desugar, desugar_subst, desugar_subst3, desugar_lift] at ih2 ih4 ih5 ih6 ⊢
    exact .iotaW ih1 ih2 ih3 ih4 ih5 ih6
  | .iotaWf hl h1 h2 h3 h4 h5 h6 => by
    have ih1 := desugar_hasType h1
    have ih2 := desugar_hasType h2
    have ih3 := desugar_hasType h3
    have ih4 := desugar_hasType h4
    have ih5 := desugar_hasType h5
    have ih6 := desugar_hasType h6
    simp only [desugarCtx_push, desugar, desugar_mkVec, desugar_mkFin, desugar_mkNth,
      desugar_subst, desugar_subst3, desugar_lift] at ih2 ih4 ih5 ih6 ⊢
    exact .iotaWf hl ih1 ih2 ih3 ih4 ih5 ih6
  | .unitEta h1 h2 => .unitEta (desugar_hasType h1) (desugar_hasType h2)
  | .sEqIrr h1 h2 => .sEqIrr (desugar_hasType h1) (desugar_hasType h2)
  | .sEmptyIrr h1 h2 => .sEmptyIrr (desugar_hasType h1) (desugar_hasType h2)
  | .squashIrr h1 h2 => .squashIrr (desugar_hasType h1) (desugar_hasType h2)
  | .piEta h1 h2 h3 h4 => by
    have ih4 := desugar_defEq h4
    simp only [desugarCtx_push, desugar, desugar_lift] at ih4
    exact .piEta (desugar_hasType h1) (desugar_hasType h2) (desugar_hasType h3) ih4
  | .sigmaEta h1 h2 h3 h4 h5 h6 => by
    have ih2 := desugar_hasType h2; rw [desugarCtx_push] at ih2
    have ih6 := desugar_defEq h6; simp only [desugar_subst, desugar] at ih6
    exact .sigmaEta (desugar_hasType h1) ih2 (desugar_hasType h3) (desugar_hasType h4)
      (desugar_defEq h5) ih6
  | .congPi h1 h2 h3 => by
    have ih2 := desugar_defEq h2; rw [desugarCtx_push] at ih2
    have ih3 := desugar_hasType h3; rw [desugarCtx_push] at ih3
    exact .congPi (desugar_defEq h1) ih2 ih3
  | .congSigma h1 h2 h3 => by
    have ih2 := desugar_defEq h2; rw [desugarCtx_push] at ih2
    have ih3 := desugar_hasType h3; rw [desugarCtx_push] at ih3
    exact .congSigma (desugar_defEq h1) ih2 ih3
  | .congW h1 h2 h3 => by
    have ih2 := desugar_defEq h2; rw [desugarCtx_push] at ih2
    have ih3 := desugar_hasType h3; rw [desugarCtx_push] at ih3
    exact .congW (desugar_defEq h1) ih2 ih3
  | .congSum h1 h2 => .congSum (desugar_defEq h1) (desugar_defEq h2)
  | .congId h1 h2 h3 => .congId (desugar_defEq h1) (desugar_defEq h2) (desugar_defEq h3)
  | .congSEq h1 h2 h3 => .congSEq (desugar_defEq h1) (desugar_defEq h2) (desugar_defEq h3)
  | .congSquash h1 => .congSquash (desugar_defEq h1)
  | .congWf hl h1 h2 h3 => by
    have ih2 := desugar_defEq h2; rw [desugarCtx_push] at ih2
    have ih3 := desugar_hasType h3; rw [desugarCtx_push] at ih3
    exact .congWf hl (desugar_defEq h1) ih2 ih3
  | .congApp h1 h2 h3 => by
    have ih3 := desugar_defEqTy h3
    simp only [desugar_subst] at ih3 ⊢
    exact .congApp (desugar_defEq h1) (desugar_defEq h2) ih3
  | .congFst h1 => .congFst (desugar_defEq h1)
  | .congSnd h1 h2 => by
    have ih2 := desugar_defEqTy h2
    simp only [desugar_subst, desugar] at ih2 ⊢
    exact .congSnd (desugar_defEq h1) ih2
  | .congSucc h1 => .congSucc (desugar_defEq h1)
  | .congInl h1 h2 h3 => .congInl (desugar_defEq h1) (desugar_hasType h2) (desugar_hasType h3)
  | .congInr h1 h2 h3 => .congInr (desugar_defEq h1) (desugar_hasType h2) (desugar_hasType h3)
  | .congRefl h1 h2 h3 => .congRefl (desugar_defEq h1) (desugar_hasType h2) (desugar_hasType h3)
  | .congSup h1 h2 h3 h4 => by
    have ih2 := desugar_defEq h2
    simp only [desugar, desugar_subst, desugar_lift] at ih2
    exact .congSup (desugar_defEq h1) ih2 (desugar_hasType h3) (desugar_hasType h4)
  | .congSupf h1 h2 h3 h4 => by
    have ih2 := desugar_defEq h2
    simp only [desugar, desugar_mkVec, desugar_subst] at ih2
    exact .congSupf (desugar_defEq h1) ih2 (desugar_hasType h3) (desugar_hasType h4)
  | .congElimEmpty h1 h2 h3 => by
    have ih2 := desugar_defEq h2; rw [desugarCtx_push] at ih2
    have ih3 := desugar_defEqTy h3; simp only [desugar_subst] at ih3 ⊢
    exact .congElimEmpty (desugar_defEq h1) ih2 ih3
  | .congElimSEmpty h1 h2 h3 h4 => by
    have ih3 := desugar_defEq h3; rw [desugarCtx_push] at ih3
    have ih4 := desugar_defEqTy h4; simp only [desugar_subst] at ih4 ⊢
    exact .congElimSEmpty (desugar_hasType h1) (desugar_hasType h2) ih3 ih4
  | .congUnsquashEmpty h1 h2 =>
    .congUnsquashEmpty (desugar_hasType h1) (desugar_hasType h2)
  | .congCase h1 h2 h3 h4 h5 h6 h7 => by
    have ih4 := desugar_defEq h4
    have ih5 := desugar_defEq h5
    have ih6 := desugar_defEq h6
    have ih7 := desugar_hasType h7
    simp only [desugarCtx_push, desugar, desugar_subst, desugar_lift] at ih4 ih5 ih6 ih7 ⊢
    exact .congCase (desugar_hasType h1) (desugar_hasType h2) (desugar_defEq h3) ih4 ih5 ih6 ih7
  | .congElimNat h1 h2 h3 h4 h5 => by
    have ih2 := desugar_defEq h2
    have ih3 := desugar_defEq h3
    have ih4 := desugar_defEq h4
    have ih5 := desugar_hasType h5
    simp only [desugarCtx_push, desugar, desugar_subst, desugar_lift] at ih2 ih3 ih4 ih5 ⊢
    exact .congElimNat (desugar_defEq h1) ih2 ih3 ih4 ih5
  | .congJ h1 h2 h3 h4 h5 h6 => by
    have ih4 := desugar_defEq h4
    have ih5 := desugar_defEq h5
    have ih6 := desugar_hasType h6
    simp only [desugarCtx_push, desugar, desugar_subst2, desugar_lift] at ih4 ih5 ih6 ⊢
    exact .congJ (desugar_hasType h1) (desugar_hasType h2) (desugar_defEq h3) ih4 ih5 ih6
  | .congElimW h1 h2 h3 h4 h5 h6 => by
    have ih2 := desugar_hasType h2
    have ih4 := desugar_defEq h4
    have ih5 := desugar_defEq h5
    have ih6 := desugar_hasType h6
    simp only [desugarCtx_push, desugar, desugar_subst, desugar_lift] at ih2 ih4 ih5 ih6 ⊢
    exact .congElimW (desugar_hasType h1) ih2 (desugar_defEq h3) ih4 ih5 ih6
  | .congElimWf hl h1 h2 h3 h4 h5 h6 => by
    have ih2 := desugar_hasType h2
    have ih4 := desugar_defEq h4
    have ih5 := desugar_defEq h5
    have ih6 := desugar_hasType h6
    simp only [desugarCtx_push, desugar, desugar_mkVec, desugar_mkFin, desugar_mkNth,
      desugar_subst, desugar_lift] at ih2 ih4 ih5 ih6 ⊢
    exact .congElimWf hl (desugar_hasType h1) ih2 (desugar_defEq h3) ih4 ih5 ih6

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
