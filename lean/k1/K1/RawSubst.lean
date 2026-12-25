import K1.Typing

namespace K1.Raw

abbrev Env := Nat → Expr

def push (x : Expr) (ρ : Env) : Env
  | 0 => x
  | i+1 => ρ i

def inst (ρ : Env) (e : Expr) (d := 0) :=
  e.mapVars (fun c i => if i < c then .Var i else (ρ (i-c)).shift c 0) d

/-- The same, but it leaves closed parts alone. -/
def instOpen (ρ : Env) (e : Expr) (d := 0) : Expr :=
  e.mapOpen (fun c i => if i < c then .Var i else (ρ (i-c)).shift c 0) d

@[csimp] theorem inst_eq : @inst = @instOpen := by
  funext ρ e d
  exact (Expr.mapOpen_eq (by intros; simp [*]) e d).symm

theorem inst_shift (ρ : Env) (e : Expr) (n d : Nat) :
    inst ρ (e.shift n d) d = inst (fun i => ρ (i+n)) e d := by
  unfold inst Expr.shift
  induction e generalizing d <;> simp only [Expr.mapVars, *] <;> try rfl
  case Var i =>
    split
    · simp [Expr.mapVars, *]
    · simp [Expr.mapVars, show ¬ i+n < d by omega, show i+n-d = i-d+n by omega]

theorem shifts (e : Expr) (d n k : Nat) :
    (e.shift d k).shift n (k+d) = e.shift (d+n) k := by
  unfold Expr.shift
  induction e generalizing k <;>
    simp only [Expr.mapVars, show k+d+1 = k+1+d by omega, *] <;> try rfl
  case Var i =>
    by_cases h : i < k
    · simp only [if_pos h, Expr.mapVars, if_pos (show i < k+d by omega)]
    · simp only [if_neg h, Expr.mapVars, if_neg (show ¬ i+d < k+d by omega), Nat.add_assoc]

theorem weaken (ρ : Env) (e : Expr) (d n : Nat) :
    inst ρ (e.shift n d) (d+n) = (inst ρ e d).shift n d := by
  unfold inst Expr.shift
  induction e generalizing d <;>
    simp only [Expr.mapVars, show d+n+1 = d+1+n by omega, *] <;> try rfl
  case Var i =>
    split
    · simp [Expr.mapVars, *, show i < d+n by omega]
    · simp only [Expr.mapVars, if_neg (show ¬ i+n < d+n by omega), Nat.add_sub_add_right]
      simpa only [Nat.zero_add, Expr.shift] using (shifts (ρ (i-d)) d n 0).symm

private theorem cancel (e x : Expr) (d k : Nat) :
    (e.shift (d+1) k).subst [x] (k+d) = e.shift d k := by
  unfold Expr.subst Expr.replace Expr.shift
  induction e generalizing k <;>
    simp only [Expr.mapVars, show k+d+1 = k+1+d by omega, *] <;> try rfl
  case Var i =>
    split
    · simp [Expr.mapVars, show i < k+d by omega]
    · simp [Expr.mapVars, show ¬i+d+1 < k+d by omega,
        show i+d+1-(k+d) ≠ 0 by omega, ← Nat.add_assoc]

theorem inst_body (ρ : Env) (e x : Expr) (d := 0) :
    (inst ρ e (d+1)).subst [x] d = inst (push x ρ) e d := by
  unfold inst Expr.subst Expr.replace
  induction e generalizing d <;> simp only [Expr.mapVars, *] <;> try rfl
  case Var i =>
    by_cases h : i < d
    · simp [h, show i < d+1 by omega, Expr.mapVars]
    by_cases t : i = d
    · subst i; simp [Expr.mapVars, push]
    simp only [if_neg h, if_neg (show ¬i < d+1 by omega)]
    conv => rhs; rw [show i-d = (i-(d+1))+1 by omega, push]
    simpa only [Nat.zero_add, Expr.subst, Expr.replace] using cancel (ρ (i-(d+1))) x d 0

theorem inst_subst (ρ : Env) (e x : Expr) (d := 0) :
    inst ρ (e.subst [x] d) d = inst (push (inst ρ x) ρ) e d := by
  unfold inst Expr.subst Expr.replace
  induction e generalizing d <;> simp only [Expr.mapVars, *] <;> try rfl
  case Var i =>
    by_cases h : i < d
    · simp [h, Expr.mapVars]
    by_cases t : i = d
    · subst i
      simpa [inst, push] using weaken ρ x 0 d
    simp [h, show i-d ≠ 0 by omega, Expr.mapVars, show ¬ i-1 < d by omega,
      show i-d = (i-1-d)+1 by omega, push]

theorem inst_var (ρ : Env) (i : Nat) : inst ρ (.Var i) = ρ i := by
  simp [inst, Expr.mapVars, Expr.shift_zero]

theorem inst_fresh (ρ : Env) (f x : Expr) :
    inst (push x ρ) (fresh f) = .App (inst ρ f) x := by
  change Expr.App (inst (push x ρ) (f.shift 1 0)) (inst (push x ρ) (.Var 0)) = _
  rw [inst_shift, inst_var]
  rfl

theorem inst_step {D : Signature} [bare : Bare D] (ng : ∀ i, D.arity i = none) (ρ : Env)
    {x y} (s : Step D x y) : Step D (inst ρ x) (inst ρ y) := by
  induction s with
  | delta i => have h := i.1; rw [ng] at h; cases h
  | beta =>
    rw [inst_subst, ← inst_body]
    exact .beta
  | fst => exact .fst
  | snd => exact .snd
  | j => exact .j
  | squash => exact .squash
  | unpack => exact .unpack
  | zero => exact .zero
  | litZero => exact .litZero
  | succ => exact .succ
  | litSucc => exact .litSucc
  | appFn _ ih => exact .appFn ih
  | fstArg _ ih => exact .fstArg ih
  | sndArg _ ih => exact .sndArg ih
  | path _ ih => exact .path ih
  | packed _ ih => exact .packed ih
  | inner _ ih => exact .inner ih
  | target _ ih => exact .target ih
  | rule _ _ r => exact (bare.target r).elim

end K1.Raw
