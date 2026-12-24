import K1.Rename

/-! Known numbers, worked out in one step. `1000 * 2345` by the rules takes 1000 steps, each with an addition. A few equations
on unknown numbers say what a function does. For multiplication they are `f 0 y = 0` and `f (x+1) y = y + f x y`. The checker
finds that these hold (`Checker.lean`), and the theorems here conclude `f 1000 2345 = 2345000`. So this is no new rule. -/

namespace K1.Count
open Raw

variable {D : Signature} {G : Ctx} {e f g s x y x' y' A R P T F K : Expr}

/-- No variable of the context occurs. -/
def Fixed (e : Expr) : Prop := ∀ ρ d, inst ρ e d = e

theorem fixed (h : e.looseBvars = 0) : Fixed e := fun ρ d => inst_closed ρ e d (h ▸ Nat.zero_le d)

theorem Fixed.subst (h : Fixed e) (x : Expr) : e.subst [x] = e := by
  have := inst_body .Var e x
  rw [h] at this
  exact this.trans (h ..)

/-- Known numbers for variables. -/
def known (vs : List Nat) : Env := fun i => .NatLit (vs.getD i 0)

/-- What holds for unknown numbers holds for known ones. -/
theorem at_known (c : D.Closed) {n : Nat} (vs : List Nat) (h : Conv D (.replicate n .Nat) A x y) :
    Conv D G (A.put (known vs)) (x.put (known vs)) (y.put (known vs)) :=
  h.put c fun i A l => by
    cases (List.eq_of_mem_replicate (List.mem_of_getElem? l) : A = .Nat)
    exact .natLit

theorem everywhere (c : D.Closed) (fe : Fixed e) (fA : Fixed A) (h : HasType D [] e A) : HasType D G e A := by
  have := h.rename c (ρ := id) (H := G) fun _ _ h => by simp at h
  rwa [Expr.rename, Expr.rename, Expr.put, Expr.put, fe, fA] at this

/-- `f` takes two numbers. -/
abbrev Two (D : Signature) (f R : Expr) := ∀ G, HasType D G f (.Pi .Nat (.Pi .Nat R))
abbrev One (D : Signature) (f R : Expr) := ∀ G, HasType D G f (.Pi .Nat R)

abbrev call (f x y : Expr) := Expr.App (.App f x) y

theorem app {B : Expr} (hB : Fixed B) (h : Conv D G (.Pi A B) f g) (hx : Conv D G A x y) : Conv D G B (.App f x) (.App g y) := by
  have l := Direct.app h.left hx.left
  have r := Direct.app h.right hx.right
  have e := Edge.app h hx
  rw [hB.subst] at l r e
  exact .single (.direct l) (.direct r) e

theorem fixed_arrow {A B : Expr} (hA : Fixed A) (hB : Fixed B) : Fixed (.Pi A B) := fun ρ d => by
  change Expr.Pi (inst ρ A d) (inst ρ B (d+1)) = _
  rw [hA, hB]

theorem fixed_nat : Fixed .Nat := fun _ _ => rfl

theorem two (hR : Fixed R) (hf : Two D f R) (hx : Conv D G .Nat x x') (hy : Conv D G .Nat y y') :
    Conv D G R (call f x y) (call f x' y') :=
  app hR (app (fixed_arrow fixed_nat hR) (.nil (hf G)) hx) hy

theorem lit (n : Nat) : Conv D G .Nat (.NatLit n) (.NatLit n) := .nil (.direct .natLit)
theorem lit_zero : Conv D G .Nat (.NatLit 0) .Zero := .single (.direct .natLit) (.direct .zero) .litZero
theorem lit_succ (n : Nat) : Conv D G .Nat (.NatLit (n+1)) (.Succ (.NatLit n)) :=
  .single (.direct .natLit) (.direct (.succ (.direct .natLit))) .litSucc

/-- Two unknown numbers: `x` is the first. -/
abbrev Law (D : Signature) (A l r : Expr) := Conv D (.replicate 2 .Nat) A l r
abbrev X := Expr.Var 1
abbrev Y := Expr.Var 0

theorem fixed_const (i : Nat) (ls : List Level) : Fixed (.Const i ls) := fun _ _ => rfl
theorem inst_app (ρ : Env) (d : Nat) : inst ρ (.App x y) d = .App (inst ρ x d) (inst ρ y d) := rfl
theorem inst_next (ρ : Env) (d : Nat) : inst ρ (.Succ x) d = .Succ (inst ρ x d) := rfl
theorem inst_zero (ρ : Env) (d : Nat) : inst ρ .Zero d = .Zero := rfl

theorem Law.at (c : D.Closed) (a b : Nat) (hA : Fixed A) (h : Law D A x y) :
    Conv D G A (inst (known [b, a]) x) (inst (known [b, a]) y) := by
  have := at_known (G := G) c [b, a] h
  rwa [show A.put _ = A from hA _ _] at this

set_option hygiene false
/-- An equation `h` at two known numbers. The names `c`, `n`, `hR` and `hf` are those of the theorems below. -/
local macro "law " t:term:max h:term:max a:term:max b:term:max " with " fs:term,* : tactic => `(tactic| (
  have e := Law.at (G := G) c $a $b $t $h
  simp only [inst_app, inst_next, inst_zero, inst_var, known, List.getD_cons_zero, List.getD_cons_succ, fixed_const _ _ _ _, $[$fs:term],*] at e))

/-- The same for a call of a function with two numbers. -/
local macro "two_law " t:term:max h:term:max a:term:max b:term:max " with " fs:term,* : tactic => `(tactic| (
  law $t $h $a $b with $fs,*
  refine Conv.trans (two $t hf ?_ ?_) e <;> first | exact lit _ | exact lit_zero | exact lit_succ _))
set_option hygiene true

/-! ## Each function by its equations -/

section
variable {i : Nat} (c : D.Closed)
/-- The function itself. -/
local notation "f" => Expr.Const i []

/-- A function that is known to give `out a b` for the numbers `a` and `b`. -/
def Gives (D : Signature) (g A : Expr) (out : Nat → Nat → Expr) := ∀ G a b, Conv D G A (call g (.NatLit a) (.NatLit b)) (out a b)

include c

theorem add (hf : Two D f .Nat) (z : Law D .Nat (call f .Zero Y) Y) (s : Law D .Nat (call f (.Succ X) Y) (.Succ (call f X Y))) :
    Gives D f .Nat fun a b => .NatLit (a + b) := fun G a b => by
  dsimp only
  have n := fixed_nat
  induction a with
  | zero => rw [Nat.zero_add]; two_law n z 0 b with n _ _
  | succ a ih =>
    rw [Nat.succ_add]; refine Conv.trans ?_ (ih.succ.trans (lit_succ _).symm)
    two_law n s a b with n _ _

theorem mul (hf : Two D f .Nat) (hg : Two D g .Nat) (cg : Fixed g) (sum : Gives D g .Nat fun a b => .NatLit (a + b))
    (z : Law D .Nat (call f .Zero Y) .Zero) (s : Law D .Nat (call f (.Succ X) Y) (call g Y (call f X Y))) :
    Gives D f .Nat fun a b => .NatLit (a * b) := fun G a b => by
  dsimp only
  have n := fixed_nat
  induction a with
  | zero => rw [Nat.zero_mul]; refine Conv.trans ?_ lit_zero.symm; two_law n z 0 b with n _ _
  | succ a ih =>
    rw [show (a+1)*b = b + a*b by rw [Nat.succ_mul, Nat.add_comm]]; refine Conv.trans ?_ ((two n hg (lit b) ih).trans (sum G b (a*b)))
    two_law n s a b with n _ _, cg _ _

theorem pow (hf : Two D f .Nat) (hg : Two D g .Nat) (cg : Fixed g) (product : Gives D g .Nat fun a b => .NatLit (a * b))
    (z : Law D .Nat (call f X .Zero) (.Succ .Zero)) (s : Law D .Nat (call f X (.Succ Y)) (call g (call f X Y) X)) :
    Gives D f .Nat fun a b => .NatLit (a ^ b) := fun G a b => by
  dsimp only
  have n := fixed_nat
  induction b with
  | zero => rw [Nat.pow_zero]; refine Conv.trans ?_ ((lit_succ 0).trans lit_zero.succ).symm; two_law n z a 0 with n _ _
  | succ b ih =>
    rw [Nat.pow_succ]; refine Conv.trans ?_ ((two n hg ih (lit a)).trans (product G (a^b) a))
    two_law n s a b with n _ _, cg _ _

theorem sub (hf : Two D f .Nat) (z : Law D .Nat (call f X .Zero) X) (zs : Law D .Nat (call f .Zero (.Succ Y)) .Zero)
    (ss : Law D .Nat (call f (.Succ X) (.Succ Y)) (call f X Y)) :
    Gives D f .Nat fun a b => .NatLit (a - b) := fun G a b => by
  dsimp only
  have n := fixed_nat
  induction b generalizing a with
  | zero => rw [Nat.sub_zero]; two_law n z a 0 with n _ _
  | succ b ih =>
    cases a with
    | zero => rw [Nat.zero_sub]; refine Conv.trans ?_ lit_zero.symm; two_law n zs 0 b with n _ _
    | succ a => rw [Nat.succ_sub_succ]; refine Conv.trans ?_ (ih a); two_law n ss a b with n _ _

theorem leb (hR : Fixed R) (hT : Fixed T) (hF : Fixed F) (hf : Two D f R) (z : Law D R (call f .Zero Y) T)
    (sz : Law D R (call f (.Succ X) .Zero) F) (ss : Law D R (call f (.Succ X) (.Succ Y)) (call f X Y)) :
    Gives D f R fun a b => if a ≤ b then T else F := fun G a b => by
  dsimp only
  induction a generalizing b with
  | zero => rw [if_pos (Nat.zero_le _)]; two_law hR z 0 b with hT _ _
  | succ a ih =>
    cases b with
    | zero => rw [if_neg (Nat.not_succ_le_zero _)]; two_law hR sz a 0 with hF _ _
    | succ b => simp only [Nat.succ_le_succ_iff]; refine Conv.trans ?_ (ih b); two_law hR ss a b with hF _ _

theorem same (hR : Fixed R) (hT : Fixed T) (hF : Fixed F) (hf : Two D f R) (zz : Law D R (call f .Zero .Zero) T)
    (zs : Law D R (call f .Zero (.Succ Y)) F) (sz : Law D R (call f (.Succ X) .Zero) F)
    (ss : Law D R (call f (.Succ X) (.Succ Y)) (call f X Y)) :
    Gives D f R fun a b => if a = b then T else F := fun G a b => by
  dsimp only
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rw [if_pos rfl]; two_law hR zz 0 0 with hT _ _
    | succ b => rw [if_neg nofun]; two_law hR zs 0 b with hF _ _
  | succ a ih =>
    cases b with
    | zero => rw [if_neg nofun]; two_law hR sz a 0 with hF _ _
    | succ b => simp only [Nat.succ.injEq]; refine Conv.trans ?_ (ih b); two_law hR ss a b with hF _ _

/-- Half of a number, and whether it is odd. `P` packs the two and `k` counts one further. -/
theorem digit {B : Expr} (hR : Fixed R) (hB : Fixed B) (hP : Fixed P) (hK : Fixed K) (hT : Fixed T) (hF : Fixed F)
    (hf : One D f R) (tP : ∀ G, HasType D G P (.Pi .Nat (.Pi B R))) (tK : ∀ G, HasType D G K (.Pi R R))
    (tF : ∀ G, HasType D G F B)
    (z : Law D R (.App f .Zero) (call P .Zero F)) (s : Law D R (.App f (.Succ X)) (.App K (.App f X)))
    (even : Law D R (.App K (call P X F)) (call P X T)) (odd : Law D R (.App K (call P X T)) (call P (.Succ X) F)) (a : Nat) :
    Conv D G R (.App f (.NatLit a)) (call P (.NatLit (a / 2)) (if a % 2 = 1 then T else F)) := by
  have pack {x y b : Expr} (h : Conv D G .Nat x y) (hb : HasType D G b B) : Conv D G R (call P x b) (call P y b) :=
    app hR (app (fixed_arrow hB hR) (.nil (tP G)) h) (.nil hb)
  induction a with
  | zero =>
    law hR z 0 0 with hP _ _, hF _ _
    exact (app hR (.nil (hf G)) lit_zero).trans (e.trans (pack lit_zero.symm (tF G)))
  | succ a ih =>
    law hR s a 0 with hK _ _
    refine (app hR (.nil (hf G)) (lit_succ a)).trans (e.trans ((app hR (.nil (tK G)) ih).trans ?_))
    clear e
    by_cases h : a % 2 = 1
    · law hR odd (a/2) 0 with hP _ _, hF _ _, hT _ _, hK _ _
      rw [if_pos h, if_neg (by omega), show (a+1)/2 = a/2+1 by omega]
      exact e.trans (pack (lit_succ _).symm (tF G))
    · law hR even (a/2) 0 with hP _ _, hF _ _, hT _ _, hK _ _
      rw [if_neg h, if_pos (by omega), show (a+1)/2 = a/2 by omega]
      exact e

/-- Quotient and remainder. `P` packs the two, `K` counts one further, and `S` chooses by whether `g p r`, which is `p ≤ r`. -/
theorem divmod {B S : Expr} (hR : Fixed R) (hP : Fixed P) (hK : Fixed K) (hS : Fixed S) (cg : Fixed g)
    (hT : Fixed T) (hF : Fixed F) (hf : Two D f R) (tP : Two D P R) (tK : ∀ G, HasType D G K (.Pi .Nat (.Pi R R)))
    (tS : ∀ G, HasType D G S (.Pi B (.Pi R (.Pi R R)))) (le : Gives D g B fun a b => if a ≤ b then T else F)
    (z : Law D R (call f .Zero Y) (call P .Zero .Zero)) (sz : Law D R (call f (.Succ X) .Zero) (call P .Zero (.Succ X)))
    (ss : Law D R (call f (.Succ X) (.Succ Y)) (call K Y (call f X (.Succ Y))))
    (k : Conv D (.replicate 3 .Nat) R (call K (.Var 2) (call P (.Var 1) (.Var 0)))
      (.App (call S (call g (.Var 2) (.Var 0)) (call P (.Succ (.Var 1)) .Zero)) (call P (.Var 1) (.Succ (.Var 0)))))
    (yes : Law D R (.App (call S T (call P (.Succ X) .Zero)) (call P X (.Succ Y))) (call P (.Succ X) .Zero))
    (no : Law D R (.App (call S F (call P (.Succ X) .Zero)) (call P X (.Succ Y))) (call P X (.Succ Y))) :
    Gives D f R fun a b => call P (.NatLit (a / b)) (.NatLit (a % b)) := fun G a b => by
  dsimp only
  cases b with
  | zero =>
    rw [Nat.div_zero, Nat.mod_zero]
    cases a with
    | zero => refine Conv.trans ?_ (two hR tP lit_zero lit_zero).symm; two_law hR z 0 0 with hP _ _
    | succ a => refine Conv.trans ?_ (two hR tP lit_zero (lit_succ a)).symm; two_law hR sz a 0 with hP _ _
  | succ d =>
    induction a with
    | zero => rw [Nat.zero_div, Nat.zero_mod]; refine Conv.trans ?_ (two hR tP lit_zero lit_zero).symm; two_law hR z 0 (d+1) with hP _ _
    | succ a ih =>
      generalize hq : a / (d+1) = q at ih
      generalize hr : a % (d+1) = r at ih
      have rr := fixed_arrow hR hR
      have ih := (two hR hf (lit a) (lit_succ d)).symm.trans ih
      have first : Conv D G R (call f (.NatLit (a+1)) (.NatLit (d+1))) (call K (.NatLit d) (call P (.NatLit q) (.NatLit r))) := by
        refine Conv.trans ?_ (app hR (app rr (.nil (tK G)) (lit d)) ih)
        two_law hR ss a d with hK _ _
      refine first.trans ?_
      have e := at_known (G := G) c [r, q, d] k
      simp only [Expr.put, inst_app, inst_next, inst_zero, inst_var, known, List.getD_cons_zero, List.getD_cons_succ, hR _ _, hK _ _,
        hP _ _, hS _ _, cg _ _] at e
      refine e.trans ?_
      have sum : a + 1 = (d+1) * q + r + 1 := by rw [← hq, ← hr, Nat.div_add_mod]
      have lt : r < d + 1 := hr ▸ Nat.mod_lt _ (Nat.succ_pos d)
      have l := two hR tP (lit_succ (G := G) q).symm lit_zero.symm
      have r' := two hR tP (lit (G := G) q) (lit_succ r).symm
      have pick := app hR (app rr (app (fixed_arrow hR rr) (.nil (tS G)) (le G d r)) (.nil l.left)) (.nil r'.left)
      dsimp only at pick
      refine pick.trans ?_
      clear pick e first ih
      by_cases h : d ≤ r
      · have : r = d := by omega
        subst this
        law hR yes q r with hP _ _, hS _ _, hT _ _
        rw [if_pos h, sum, Nat.add_assoc, ← Nat.mul_succ, Nat.mul_div_cancel_left _ (Nat.succ_pos r), Nat.mul_mod_right]
        exact e.trans l
      · law hR no q r with hP _ _, hS _ _, hF _ _
        rw [if_neg h, sum, Nat.add_assoc, Nat.mul_add_div (Nat.succ_pos d), Nat.mul_add_mod, Nat.div_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.add_zero]
        exact e.trans r'
end

/-- What the definition `i` is known to do with numbers. -/
inductive Quick (D : Signature) (i : Nat) where
  | add (typed : Two D (.Const i []) .Nat) (gives : Gives D (.Const i []) .Nat fun a b => .NatLit (a + b))
  | mul (typed : Two D (.Const i []) .Nat) (gives : Gives D (.Const i []) .Nat fun a b => .NatLit (a * b))
  | pow (typed : Two D (.Const i []) .Nat) (gives : Gives D (.Const i []) .Nat fun a b => .NatLit (a ^ b))
  | leb (R T F : Expr) (fixed : Fixed R) (hT : Fixed T) (hF : Fixed F) (typed : Two D (.Const i []) R)
      (gives : Gives D (.Const i []) R fun a b => if a ≤ b then T else F)
  | other (R : Expr) (out : Nat → Nat → Expr) (fixed : Fixed R) (typed : Two D (.Const i []) R) (gives : Gives D (.Const i []) R out)
  | digit (R P T F : Expr) (fixed : Fixed R) (hP : Fixed P) (typed : One D (.Const i []) R)
      (gives : ∀ G a, Conv D G R (.App (.Const i []) (.NatLit a)) (call P (.NatLit (a / 2)) (if a % 2 = 1 then T else F)))

/-- A call with two numbers that are `a` and `b`. Powers with more than a million bits stay as they are. -/
def Quick.at2 {i : Nat} (q : Quick D i) (a b : Nat) (hx : Conv D G .Nat x (.NatLit a)) (hy : Conv D G .Nat y (.NatLit b)) :
    Option { r : Expr × Expr // Conv D G r.1 (call (.Const i []) x y) r.2 } :=
  match q with
  | .add t g => some ⟨(.Nat, .NatLit (a + b)), (two fixed_nat t hx hy).trans (g ..)⟩
  | .mul t g => some ⟨(.Nat, .NatLit (a * b)), (two fixed_nat t hx hy).trans (g ..)⟩
  | .pow t g => if a.log2 * b < 1000000 then some ⟨(.Nat, .NatLit (a ^ b)), (two fixed_nat t hx hy).trans (g ..)⟩ else none
  | .leb R T F h _ _ t g => some ⟨(R, if a ≤ b then T else F), (two h t hx hy).trans (g ..)⟩
  | .other R out h t g => some ⟨(R, out a b), (two h t hx hy).trans (g ..)⟩
  | .digit .. => none

def Quick.at1 {i : Nat} (q : Quick D i) (a : Nat) (hx : Conv D G .Nat x (.NatLit a)) :
    Option { r : Expr × Expr // Conv D G r.1 (.App (.Const i []) x) r.2 } :=
  match q with
  | .digit R P T F h _ t g => some ⟨(R, call P (.NatLit (a / 2)) (if a % 2 = 1 then T else F)), (app h (.nil (t G)) hx).trans (g ..)⟩
  | _ => none

/-- Whether this looks like a recursion on one of its numbers. The equations decide. -/
def shape (D : Signature) (i : Nat) : Bool :=
  let rec inner : Expr → Bool
    | .Lam .Nat b => inner b
    | .App f _ => inner f
    | .ElimNat _ _ _ (.Var _) => true
    | _ => false
  (D.bodyAt i []).any inner

end K1.Count
