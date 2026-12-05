import CoreKernel.Expr

/-!
De Bruijn lifting, substitution, and derived `Vec`/`Fin`/`nth` constructors
(Lean 4 twin of `crates/core-kernel/src/subst.rs` and `expr.rs`).
-/

namespace CoreKernel

/-- Shift every free local variable `>= cutoff` up by `by_`. -/
def lift (e : Expr) (by_ : UInt32) (cutoff : UInt32 := 0) : Expr :=
  if by_ == 0 then e else
  match e with
  | .var i => if i >= cutoff then .var (i + by_) else e
  | .const _ | .sort _ | .unit _ | .triv _ | .empty _ | .nat | .zero | .natLit _ | .sEmpty _ => e
  | .pi a b => .pi (lift a by_ cutoff) (lift b by_ (cutoff + 1))
  | .lam a b => .lam (lift a by_ cutoff) (lift b by_ (cutoff + 1))
  | .app f a => .app (lift f by_ cutoff) (lift a by_ cutoff)
  | .sigma a b => .sigma (lift a by_ cutoff) (lift b by_ (cutoff + 1))
  | .pair at_ bt a b =>
      .pair (lift at_ by_ cutoff) (lift bt by_ (cutoff + 1)) (lift a by_ cutoff) (lift b by_ cutoff)
  | .fst p => .fst (lift p by_ cutoff)
  | .snd p => .snd (lift p by_ cutoff)
  | .elimEmpty m s => .elimEmpty (lift m by_ (cutoff + 1)) (lift s by_ cutoff)
  | .sum a b => .sum (lift a by_ cutoff) (lift b by_ cutoff)
  | .inl a b x => .inl (lift a by_ cutoff) (lift b by_ cutoff) (lift x by_ cutoff)
  | .inr a b y => .inr (lift a by_ cutoff) (lift b by_ cutoff) (lift y by_ cutoff)
  | .case m cl cr s =>
      .case (lift m by_ (cutoff + 1)) (lift cl by_ (cutoff + 1)) (lift cr by_ (cutoff + 1))
        (lift s by_ cutoff)
  | .succ n => .succ (lift n by_ cutoff)
  | .elimNat m b st s =>
      .elimNat (lift m by_ (cutoff + 1)) (lift b by_ cutoff) (lift st by_ (cutoff + 2))
        (lift s by_ cutoff)
  | .id t a b => .id (lift t by_ cutoff) (lift a by_ cutoff) (lift b by_ cutoff)
  | .refl t a => .refl (lift t by_ cutoff) (lift a by_ cutoff)
  | .j m b eq => .j (lift m by_ (cutoff + 2)) (lift b by_ cutoff) (lift eq by_ cutoff)
  | .sEq t a b => .sEq (lift t by_ cutoff) (lift a by_ cutoff) (lift b by_ cutoff)
  | .sRefl t a => .sRefl (lift t by_ cutoff) (lift a by_ cutoff)
  | .elimSEmpty m s => .elimSEmpty (lift m by_ (cutoff + 1)) (lift s by_ cutoff)
  | .squash a => .squash (lift a by_ cutoff)
  | .mkSquash t a => .mkSquash (lift t by_ cutoff) (lift a by_ cutoff)
  | .elimSquash m c s =>
      .elimSquash (lift m by_ (cutoff + 1)) (lift c by_ (cutoff + 1)) (lift s by_ cutoff)
  | .unsquashEmpty s => .unsquashEmpty (lift s by_ cutoff)
  | .w s p => .w (lift s by_ cutoff) (lift p by_ (cutoff + 1))
  | .sup s p a cs =>
      .sup (lift s by_ cutoff) (lift p by_ (cutoff + 1)) (lift a by_ cutoff) (lift cs by_ cutoff)
  | .elimW m st s =>
      .elimW (lift m by_ (cutoff + 1)) (lift st by_ (cutoff + 3)) (lift s by_ cutoff)
  | .wf l s n => .wf l (lift s by_ cutoff) (lift n by_ (cutoff + 1))
  | .supf l s n a cs =>
      .supf l (lift s by_ cutoff) (lift n by_ (cutoff + 1)) (lift a by_ cutoff) (lift cs by_ cutoff)
  | .elimWf m st s =>
      .elimWf (lift m by_ (cutoff + 1)) (lift st by_ (cutoff + 3)) (lift s by_ cutoff)

/-- Substitute `var depth` with `lift val depth 0` and decrement `var i` for `i > depth`. -/
def substAt (e : Expr) (val : Expr) (depth : UInt32 := 0) : Expr :=
  match e with
  | .var i =>
      if i == depth then lift val depth 0
      else if i > depth then .var (i - 1)
      else e
  | .const _ | .sort _ | .unit _ | .triv _ | .empty _ | .nat | .zero | .natLit _ | .sEmpty _ => e
  | .pi a b => .pi (substAt a val depth) (substAt b val (depth + 1))
  | .lam a b => .lam (substAt a val depth) (substAt b val (depth + 1))
  | .app f a => .app (substAt f val depth) (substAt a val depth)
  | .sigma a b => .sigma (substAt a val depth) (substAt b val (depth + 1))
  | .pair at_ bt a b =>
      .pair (substAt at_ val depth) (substAt bt val (depth + 1))
        (substAt a val depth) (substAt b val depth)
  | .fst p => .fst (substAt p val depth)
  | .snd p => .snd (substAt p val depth)
  | .elimEmpty m s => .elimEmpty (substAt m val (depth + 1)) (substAt s val depth)
  | .sum a b => .sum (substAt a val depth) (substAt b val depth)
  | .inl a b x => .inl (substAt a val depth) (substAt b val depth) (substAt x val depth)
  | .inr a b y => .inr (substAt a val depth) (substAt b val depth) (substAt y val depth)
  | .case m cl cr s =>
      .case (substAt m val (depth + 1)) (substAt cl val (depth + 1)) (substAt cr val (depth + 1))
        (substAt s val depth)
  | .succ n => .succ (substAt n val depth)
  | .elimNat m b st s =>
      .elimNat (substAt m val (depth + 1)) (substAt b val depth) (substAt st val (depth + 2))
        (substAt s val depth)
  | .id t a b => .id (substAt t val depth) (substAt a val depth) (substAt b val depth)
  | .refl t a => .refl (substAt t val depth) (substAt a val depth)
  | .j m b eq => .j (substAt m val (depth + 2)) (substAt b val depth) (substAt eq val depth)
  | .sEq t a b => .sEq (substAt t val depth) (substAt a val depth) (substAt b val depth)
  | .sRefl t a => .sRefl (substAt t val depth) (substAt a val depth)
  | .elimSEmpty m s => .elimSEmpty (substAt m val (depth + 1)) (substAt s val depth)
  | .squash a => .squash (substAt a val depth)
  | .mkSquash t a => .mkSquash (substAt t val depth) (substAt a val depth)
  | .elimSquash m c s =>
      .elimSquash (substAt m val (depth + 1)) (substAt c val (depth + 1)) (substAt s val depth)
  | .unsquashEmpty s => .unsquashEmpty (substAt s val depth)
  | .w s p => .w (substAt s val depth) (substAt p val (depth + 1))
  | .sup s p a cs =>
      .sup (substAt s val depth) (substAt p val (depth + 1))
        (substAt a val depth) (substAt cs val depth)
  | .elimW m st s =>
      .elimW (substAt m val (depth + 1)) (substAt st val (depth + 3)) (substAt s val depth)
  | .wf l s n => .wf l (substAt s val depth) (substAt n val (depth + 1))
  | .supf l s n a cs =>
      .supf l (substAt s val depth) (substAt n val (depth + 1))
        (substAt a val depth) (substAt cs val depth)
  | .elimWf m st s =>
      .elimWf (substAt m val (depth + 1)) (substAt st val (depth + 3)) (substAt s val depth)

def subst (e val : Expr) : Expr := substAt e val 0
def subst2 (e v1 v0 : Expr) : Expr := subst (substAt e v1 1) v0
def subst3 (e v2 v1 v0 : Expr) : Expr := subst (substAt (substAt e v2 2) v1 1) v0

-- ---- Derived formers: Vec, Fin, nth (pure ElimNat, not primitives) ----

/-- `Vec^l(elem; len)` defined via `elimNat` into `sort l`. -/
def mkVec (l : Level) (elem len : Expr) : Expr :=
  .elimNat (.sort l) (.unit l) (.sigma (lift elem 2 0) (.var 1)) len

/-- `Fin(len)` defined via `elimNat` into `sort 0`. -/
def mkFin (len : Expr) : Expr :=
  .elimNat (.sort 0) (.empty 0) (.sum (.unit 0) (.var 0)) len

/-- `nth^l(elem; len; cs; idx) : elem`, projecting `idx : Fin(len)` from `cs : Vec^l(elem; len)`. -/
def mkNth (l : Level) (elem len cs idx : Expr) : Expr :=
  let motive :=
    .pi (mkVec l (lift elem 1 0) (.var 0))
      (.pi (mkFin (.var 1)) (lift elem 3 0))
  let base :=
    .lam (mkVec l elem .zero)
      (.lam (mkFin .zero) (.elimEmpty (lift elem 3 0) (.var 0)))
  let step :=
    .lam (mkVec l (lift elem 2 0) (.succ (.var 1)))
      (.lam (mkFin (.succ (.var 2)))
        (.case (lift elem 5 0)
          (.fst (.var 2))
          (.app (.app (.var 3) (.snd (.var 2))) (.var 0))
          (.var 0)))
  .app (.app (.elimNat motive base step len) cs) idx

end CoreKernel
