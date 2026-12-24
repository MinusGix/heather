import K1.Count

/-! Known machine words, worked out in one step. A word type is any data type built like `BitVec`: a chain of two-valued bits, lowest
first, indexed by its length. By the rules, adding two words of 64 bits goes through the bits one by one. A few equations on unknown words
say what a function does to the first bit and that it does the same to the rest. For `zip_with(Bool::and, x, y)` one of them is
`f (cons 1 x) (cons 0 y) = cons 0 (f x y)`. The checker finds that these hold, and the theorems here conclude what `f` gives for all known words.
So this is no new rule.

A known word is written `ofNat n a`, which is short, and not as a chain of bits. -/

namespace K1.Word
open Raw Count

variable {D : Signature} {G : Ctx} {x y z x' y' L C : Expr} {u v : Level}

/-- What holds for the empty list of variables, or for one number, at the number `x`. -/
theorem at_one (c : D.Closed) (hx : Direct D G x .Nat) {e A : Expr} (h : HasType D [.Nat] e A) :
    HasType D G (e.put fun _ => x) (A.put fun _ => x) :=
  ((Conv.nil h).put c fun i B l => by
    cases i with
    | zero => cases l; exact hx
    | succ i => cases l).left

theorem direct_one (c : D.Closed) (hx : Direct D G x .Nat) {e A : Expr} (h : Direct D [.Nat] e A) :
    Direct D G (e.put fun _ => x) (A.put fun _ => x) :=
  (puts c).direct c (fun i B l => by
    cases i with
    | zero => cases l; exact hx
    | succ i => cases l) h

section
variable (c : D.Closed) (hx : Direct D G x .Nat) (hy : Direct D G y .Nat) (e : Conv D G .Nat x y)
  (hC : ∀ G, HasType D (.Nat :: G) C (.Sort v)) (cx : C.subst [x] = C.put fun _ => x) (cy : C.subst [y] = C.put fun _ => y)
include c hx hy e hC cx cy

theorem types_equal : Conv D G (.Sort v) (C.put fun _ => x) (C.put fun _ => y) := by
  have fam : HasType D G (.Lam .Nat C) (.Pi .Nat (.Sort v)) := .direct (.lam (.direct .nat) (hC G))
  have app : Conv D G (.Sort v) (.App (.Lam .Nat C) x) (.App (.Lam .Nat C) y) := app (fun _ _ => rfl) (.nil fam) e
  have bx : Conv D G (.Sort v) (.App (.Lam .Nat C) x) (C.put fun _ => x) := .single app.left (at_one c hx (hC [])) (cx ▸ .compute .beta)
  have by' : Conv D G (.Sort v) (.App (.Lam .Nat C) y) (C.put fun _ => y) := .single app.right (at_one c hy (hC [])) (cy ▸ .compute .beta)
  exact bx.symm.trans (app.trans by')

/-- Equal numbers give equal values of a function, also where its type mentions the number. -/
theorem at_equal (hL : HasType D G L (.Pi .Nat C)) : Conv D G (C.put fun _ => x) (.App L x) (.App L y) := by
  have types := types_equal c hx hy e hC cx cy
  have l := Direct.app hL e.left
  have r := Direct.app hL e.right
  have ed := Edge.app (.nil hL) e
  rw [cx] at l ed
  rw [cy] at r
  exact .single (.direct l) (.change r types.symm) ed

/-- The same for a term that mentions the number. -/
theorem replace {t : Expr} (ht : ∀ G, Direct D (.Nat :: G) t C) (tx : t.subst [x] = t.put fun _ => x) (ty : t.subst [y] = t.put fun _ => y) :
    Conv D G (C.put fun _ => x) (t.put fun _ => x) (t.put fun _ => y) := by
  have types := types_equal c hx hy e hC cx cy
  have m := at_equal c hx hy e hC cx cy (L := .Lam .Nat t) (.direct (.lam (.direct .nat) (.direct (ht G))))
  have l : Conv D G _ (.App (.Lam .Nat t) x) (t.put fun _ => x) := .single m.left (.direct (direct_one c hx (ht []))) (tx ▸ .compute .beta)
  exact l.symm.trans (m.trans (.single m.right (.change (direct_one c hy (ht [])) types.symm) (ty ▸ .compute .beta)))
end

/-- Terms whose own type is `A` are equal at `C` too, if that is the same type. -/
theorem at_type {A C : Expr} (h : Conv D G A x y) (hx : Direct D G x A) (hy : Direct D G y A) (t : Conv D G (.Sort v) A C) : Conv D G C x y :=
  .single (.change hx t) (.change hy t) (.change t h)

/-- The parts of a word type, as numbers of definitions: the family with its constructors after it, the bits likewise, and `ofNat`. -/
structure Parts where
  w : Nat
  b : Nat
  o : Nat
  deriving DecidableEq, Hashable

namespace Parts
variable (P : Parts)
abbrev W : Expr := .Const P.w []
abbrev nil : Expr := .Const (P.w + 1) []
abbrev cons : Expr := .Const (P.w + 2) []
abbrev B : Expr := .Const P.b []
abbrev bit (v : Bool) : Expr := .Const (P.b + 1 + v.toNat) []
/-- Words of the width `n`. -/
abbrev T (n : Nat) : Expr := .App P.W (.NatLit n)
abbrev T' (n : Nat) : Expr := .App P.W (.Succ (.NatLit n))
abbrev of (n a : Expr) : Expr := .App (.App (.Const P.o []) n) a
/-- The known word. -/
abbrev num (n a : Nat) : Expr := P.of (.NatLit n) (.NatLit a)
abbrev put (n b x : Expr) : Expr := .App (.App (.App P.cons n) b) x
end Parts

abbrev low (a : Nat) : Bool := a % 2 == 1

/-- What the parts must satisfy. -/
structure Words (D : Signature) (P : Parts) : Prop where
  closed : D.Closed
  family : ∃ u, ∀ G, HasType D G P.W (.Pi .Nat (.Sort u))
  bitTy : ∃ u, ∀ G, HasType D G P.B (.Sort u)
  bits : ∀ G v, HasType D G (P.bit v) P.B
  consTy : ∀ G, HasType D G P.cons (.Pi .Nat (.Pi P.B (.Pi (.App P.W (.Var 1)) (.App P.W (.Succ (.Var 2))))))
  ofTy : ∀ G, HasType D G (.Const P.o []) (.Pi .Nat (.Pi .Nat (.App P.W (.Var 1))))
  empty : ∀ G a, Conv D G (P.T 0) (P.num 0 a) P.nil
  first : ∀ G n a, Conv D G (P.T' n) (P.of (.Succ (.NatLit n)) (.NatLit a)) (P.put (.NatLit n) (P.bit (low a)) (P.num n (a / 2)))

namespace Words
variable {P : Parts} (W : Words D P)
include W

theorem widths (n : Nat) : ∃ u, Conv D G (.Sort u) (P.T (n+1)) (P.T' n) :=
  let ⟨u, h⟩ := W.family
  ⟨u, app (fun _ _ => rfl) (.nil (h G)) (lit_succ n)⟩

/-- The width of a word that isn't empty can be written in two ways. -/
theorem wide {n : Nat} (h : Conv D G (P.T' n) x y) (hx : Direct D G x (P.T' n)) (hy : Direct D G y (P.T' n)) : Conv D G (P.T (n+1)) x y :=
  let ⟨_, w⟩ := W.widths n
  at_type h hx hy w.symm
theorem narrow {n : Nat} (h : Conv D G (P.T (n+1)) x y) (hx : Direct D G x (P.T (n+1))) (hy : Direct D G y (P.T' n)) : Conv D G (P.T' n) x y :=
  let ⟨_, w⟩ := W.widths n
  .single (.change hx w) (.direct hy) (.change w h)

theorem typeOK : ∃ u, ∀ (H : Ctx) (i : Nat), H[i]? = some .Nat → HasType D H (.App P.W (.Var i)) (.Sort u) :=
  let ⟨u, hf⟩ := W.family
  ⟨u, fun H _ h => .direct (.app (hf H) (.direct (.var h)))⟩

theorem num_direct (n a : Nat) : Direct D G (P.num n a) (P.T n) :=
  .app (.direct (.app (W.ofTy G) (.direct .natLit))) (.direct .natLit)
theorem next_direct (n a : Nat) : Direct D G (P.of (.Succ (.NatLit n)) (.NatLit a)) (P.T' n) :=
  .app (.direct (.app (W.ofTy G) (.direct (.succ (.direct .natLit))))) (.direct .natLit)

theorem cons_typed (n : Nat) : HasType D G (.App P.cons (.NatLit n)) (.Pi P.B (.Pi (P.T n) (P.T' n))) :=
  .direct (.app (W.consTy G) (.direct .natLit))

theorem put_direct {n : Nat} (hx : HasType D G x P.B) (hy : HasType D G y (P.T n)) : Direct D G (P.put (.NatLit n) x y) (P.T' n) :=
  .app (.direct (.app (W.cons_typed n) hx)) hy

/-- The first bit and the rest. -/
theorem num_succ (n a : Nat) : Conv D G (P.T (n+1)) (P.num (n+1) a) (P.put (.NatLit n) (P.bit (low a)) (P.num n (a / 2))) := by
  refine .trans ?_ (W.wide (W.first G n a) (W.next_direct ..) (W.put_direct (W.bits ..) (.direct (W.num_direct ..))))
  obtain ⟨u, h⟩ := W.typeOK
  exact app (fixed rfl) (at_equal (C := .Pi .Nat (.App P.W (.Var 1))) W.closed .natLit (.succ (.direct .natLit)) (lit_succ n)
    (fun _ => .direct (.pi (.direct .nat) (h _ 1 rfl))) rfl rfl (W.ofTy G)) (lit a)

theorem put_equal {n : Nat} (hx : Conv D G P.B x x') (hy : Conv D G (P.T n) y y') :
    Conv D G (P.T (n+1)) (P.put (.NatLit n) x y) (P.put (.NatLit n) x' y') := by
  exact W.wide (app (fixed rfl) (app (fixed rfl) (.nil (W.cons_typed n)) hx) hy) (W.put_direct hx.left hy.left) (W.put_direct hx.right hy.right)

/-- A chain of known bits is a known word. -/
theorem join {n a : Nat} (b : Bool) (hx : Conv D G P.B x (P.bit b)) (hy : Conv D G (P.T n) y (P.num n a)) :
    Conv D G (P.T (n+1)) (P.put (.NatLit n) x y) (P.num (n+1) (2 * a + b.toNat)) := by
  refine (W.put_equal hx hy).trans (.symm ?_)
  have := W.num_succ (G := G) n (2 * a + b.toNat)
  rwa [show low (2 * a + b.toNat) = b by cases b <;> simp [low] <;> omega,
    show (2 * a + b.toNat) / 2 = a by cases b <;> simp <;> omega] at this

/-! ## Operations

Each theorem has equations about unknown words as hypotheses, which the checker finds. The unknown word of the width `K` is `ofNat K A`. -/

omit W in
/-- Three unknown numbers: `K` is a width, and `A` and `B` stand for words. -/
abbrev Law (D : Signature) (T l r : Expr) := Conv D (.replicate 3 .Nat) T l r
abbrev K := Expr.Var 2
abbrev A := Expr.Var 1
abbrev B := Expr.Var 0

set_option hygiene false
/-- An equation at known numbers. -/
local macro "bits_law " h:term:max b:term:max a:term:max n:term:max " with " fs:term,* : tactic => `(tactic| (
  have e := at_known (G := G) W.closed [$b, $a, $n] $h
  simp only [Expr.put, inst_app, inst_next, inst_zero, inst_var, known, List.getD_cons_zero, List.getD_cons_succ, fixed_const _ _ _ _,
    show ∀ ρ d n, inst ρ (.NatLit n) d = .NatLit n from fun _ _ _ => rfl, $[$fs:term],*] at e))
set_option hygiene true

/-- `ofNat` keeps the lowest `n` bits. -/
theorem num_mod (n a : Nat) : Conv D G (P.T n) (P.num n a) (P.num n (a % 2^n)) := by
  induction n generalizing a with
  | zero => exact (W.empty G _).trans (W.empty G _).symm
  | succ n ih =>
    have := (W.num_succ n a).trans (W.join (low a) (.nil (W.bits ..)) (ih (a/2)))
    rwa [show 2 * (a / 2 % 2^n) + (low a).toNat = a % 2^(n+1) by
      rw [Nat.pow_succ', Nat.mod_mul, Nat.add_comm]; congr 1; rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [low, h]] at this

/-- The type of a function with one word. -/
abbrev _root_.K1.Word.Parts.Map (P : Parts) : Expr := .Pi (.App P.W (.Var 0)) (.App P.W (.Var 1))
/-- With two words and a bit. -/
abbrev _root_.K1.Word.Parts.Scan (P : Parts) : Expr :=
  .Pi (.App P.W (.Var 0)) (.Pi (.App P.W (.Var 1)) (.Pi P.B (.App P.W (.Var 3))))

theorem scanTy : ∃ u, ∀ G, HasType D (.Nat :: G) P.Scan (.Sort u) :=
  let ⟨_, h⟩ := W.typeOK
  let ⟨_, b⟩ := W.bitTy
  ⟨_, fun _ => .direct (.pi (h _ 0 rfl) (.direct (.pi (h _ 1 rfl) (.direct (.pi (b _) (h _ 3 rfl))))))⟩
theorem mapTy : ∃ u, ∀ G, HasType D (.Nat :: G) P.Map (.Sort u) :=
  let ⟨_, h⟩ := W.typeOK
  ⟨_, fun _ => .direct (.pi (h _ 0 rfl) (h _ 1 rfl))⟩

omit W in
abbrev call4 (f n x y l : Expr) : Expr := .App (.App (.App (.App f n) x) y) l

omit W in
/-- Go through the bits of two words with a carry. -/
def scanned (out next : Bool → Bool → Bool → Bool) : Nat → Nat → Nat → Bool → Nat
  | 0, _, _, _ => 0
  | n+1, a, b, c => 2 * scanned out next n (a / 2) (b / 2) (next (low a) (low b) c) + (out (low a) (low b) c).toNat

theorem scan (hL : Fixed L) (tL : ∀ G, HasType D G L (.Pi .Nat P.Scan)) (out next : Bool → Bool → Bool → Bool)
    (z : ∀ G c, Conv D G (P.T 0) (call4 L (.NatLit 0) P.nil P.nil (P.bit c)) P.nil)
    (s : ∀ i j c, Law D (.App P.W (.Succ K)) (call4 L (.Succ K) (P.put K (P.bit i) (P.of K A)) (P.put K (P.bit j) (P.of K B)) (P.bit c))
      (P.put K (P.bit (out i j c)) (call4 L K (P.of K A) (P.of K B) (P.bit (next i j c))))) (n a b : Nat) (c : Bool) :
    Conv D G (P.T n) (call4 L (.NatLit n) (P.num n a) (P.num n b) (P.bit c)) (P.num n (scanned out next n a b c)) := by
  induction n generalizing a b c with
  | zero =>
    refine .trans ?_ ((z G c).trans (W.empty G 0).symm)
    have t : HasType D G (.App L (.NatLit 0)) (.Pi (P.T 0) (.Pi (P.T 0) (.Pi P.B (P.T 0)))) := .direct (.app (tL G) (.direct .natLit))
    exact app (fixed rfl) (app (fixed rfl) (app (fixed rfl) (.nil t) (W.empty ..)) (W.empty ..)) (.nil (W.bits ..))
  | succ n ih =>
    obtain ⟨_, hC⟩ := W.scanTy
    have two : Conv D G (.Pi (P.T (n+1)) (.Pi (P.T (n+1)) (.Pi P.B (P.T (n+1))))) (.App L (.NatLit (n+1))) (.App L (.Succ (.NatLit n))) :=
      at_equal W.closed .natLit (.succ (.direct .natLit)) (lit_succ n) hC rfl rfl (tL G)
    have word (a) : HasType D G (P.num (n+1) a) (P.T (n+1)) := .direct (W.num_direct ..)
    refine .trans (app (fixed rfl) (app (fixed rfl) (app (fixed rfl) two (.nil (word a))) (.nil (word b))) (.nil (W.bits G c))) ?_
    have t : HasType D G (.App L (.Succ (.NatLit n))) (.Pi (P.T' n) (.Pi (P.T' n) (.Pi P.B (P.T' n)))) :=
      .direct (.app (tL G) (.direct (.succ (.direct .natLit))))
    have opened (a) : Conv D G (P.T' n) (P.num (n+1) a) (P.put (.NatLit n) (P.bit (low a)) (P.num n (a / 2))) :=
      W.narrow (W.num_succ n a) (W.num_direct ..) (W.put_direct (W.bits ..) (.direct (W.num_direct ..)))
    have args := app (fixed rfl) (app (fixed rfl) (.nil t) (opened a)) (opened b)
    bits_law (s (low a) (low b) c) (b / 2) (a / 2) n with hL _ _
    have ih := ih (a / 2) (b / 2) (next (low a) (low b) c)
    have bit (v) := W.bits (D := D) G v
    refine .trans (W.wide ((app (fixed rfl) args (.nil (bit c))).trans e) (.app args.left (bit c)) (W.put_direct (bit _) ih.left)) ?_
    exact W.join _ (.nil (bit _)) ih

/-- A function of one word whose value agrees with one of the kind above. -/
theorem map {f : Expr} {out : Bool → Nat → Nat → Nat → Nat} {c : Bool} (hf : Fixed f) (hL : Fixed L)
    (link : Law D (.App P.W K) (.App (.App f K) (P.of K A)) (call4 L K (P.of K A) (P.of K A) (P.bit c)))
    (gives : ∀ G n a b c, Conv D G (P.T n) (call4 L (.NatLit n) (P.num n a) (P.num n b) (P.bit c)) (P.num n (out c n a b)))
    (G) (n a : Nat) : Conv D G (P.T n) (.App (.App f (.NatLit n)) (P.num n a)) (P.num n (out c n a a)) := by
  bits_law link 0 a n with hf _ _, hL _ _
  exact e.trans (gives ..)

/-- Of two words and a gate `g`. -/
theorem zip {f g : Expr} {out : Bool → Nat → Nat → Nat → Nat} {c : Bool} (hf : Fixed f) (hg : Fixed g) (hL : Fixed L)
    (link : Law D (.App P.W K) (call4 f K g (P.of K A) (P.of K B)) (call4 L K (P.of K A) (P.of K B) (P.bit c)))
    (gives : ∀ G n a b c, Conv D G (P.T n) (call4 L (.NatLit n) (P.num n a) (P.num n b) (P.bit c)) (P.num n (out c n a b)))
    (G) (n a b : Nat) : Conv D G (P.T n) (call4 f (.NatLit n) g (P.num n a) (P.num n b)) (P.num n (out c n a b)) := by
  bits_law link b a n with hf _ _, hg _ _, hL _ _
  exact e.trans (gives ..)

theorem toNat {f g : Expr} (hf : Fixed f) (tf : ∀ G, HasType D G f (.Pi .Nat (.Pi (.App P.W (.Var 0)) .Nat))) (hg : Fixed g) (tg : Two D g .Nat)
    (sum : Gives D g .Nat fun a b => .NatLit (a + b)) (z : ∀ G, Conv D G .Nat (.App (.App f (.NatLit 0)) P.nil) (.NatLit 0))
    (s : ∀ i, Law D .Nat (.App (.App f (.Succ K)) (P.put K (P.bit i) (P.of K A)))
      (call g (call g (.App (.App f K) (P.of K A)) (.App (.App f K) (P.of K A))) (.NatLit i.toNat))) (G) (n a : Nat) :
    Conv D G .Nat (.App (.App f (.NatLit n)) (P.num n a)) (.NatLit (a % 2^n)) := by
  induction n generalizing a with
  | zero =>
    rw [Nat.pow_zero, Nat.mod_one]
    exact (app (fixed rfl) (.nil (.direct (.app (tf G) (.direct .natLit)))) (W.empty G a)).trans (z G)
  | succ n ih =>
    obtain ⟨_, t⟩ := W.typeOK
    have wider : Conv D G (.Pi (P.T (n+1)) .Nat) (.App f (.NatLit (n+1))) (.App f (.Succ (.NatLit n))) :=
      at_equal W.closed .natLit (.succ (.direct .natLit)) (lit_succ n) (fun _ => .direct (.pi (t _ 0 rfl) (.direct .nat))) rfl rfl (tf G)
    refine .trans (app (fixed rfl) wider (W.num_succ n a)) ?_
    have ih := ih (a / 2)
    bits_law (s (low a)) 0 (a / 2) n with hf _ _, hg _ _
    refine e.trans ?_
    have := (two fixed_nat tg ((two fixed_nat tg ih ih).trans (sum ..)) (lit (low a).toNat)).trans (sum ..)
    dsimp only at this
    rwa [show a / 2 % 2^n + a / 2 % 2^n + (low a).toNat = a % 2^(n+1) by
      rw [Nat.pow_succ', Nat.mod_mul, Nat.add_comm, ← Nat.two_mul]; congr 1; rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [low, h]] at this

omit W in
/-- One bit of a word. -/
def bitAt : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | _+1, a, 0 => low a
  | n+1, a, i+1 => bitAt n (a / 2) i

theorem get {f : Expr} (hf : Fixed f) (tf : ∀ G, HasType D G f (.Pi .Nat (.Pi (.App P.W (.Var 0)) (.Pi .Nat P.B))))
    (z : Law D P.B (.App (.App (.App f (.NatLit 0)) P.nil) B) (P.bit false))
    (s0 : ∀ i, Law D P.B (.App (.App (.App f (.Succ K)) (P.put K (P.bit i) (P.of K A))) .Zero) (P.bit i))
    (s : ∀ i, Law D P.B (.App (.App (.App f (.Succ K)) (P.put K (P.bit i) (P.of K A))) (.Succ B)) (.App (.App (.App f K) (P.of K A)) B))
    (G) (n a i : Nat) : Conv D G P.B (.App (.App (.App f (.NatLit n)) (P.num n a)) (.NatLit i)) (P.bit (bitAt n a i)) := by
  induction n generalizing a i with
  | zero =>
    bits_law z i 0 0 with hf _ _
    exact (app (fixed rfl) (app (fixed rfl) (.nil (.direct (.app (tf G) (.direct .natLit)))) (W.empty G a)) (lit i)).trans e
  | succ n ih =>
    obtain ⟨_, t⟩ := W.typeOK
    obtain ⟨_, b⟩ := W.bitTy
    have two : Conv D G (.Pi (P.T (n+1)) (.Pi .Nat P.B)) (.App f (.NatLit (n+1))) (.App f (.Succ (.NatLit n))) :=
      at_equal W.closed .natLit (.succ (.direct .natLit)) (lit_succ n)
        (fun _ => .direct (.pi (t _ 0 rfl) (.direct (.pi (.direct .nat) (b _))))) rfl rfl (tf G)
    have opened := app (fixed rfl) two (W.num_succ n a)
    cases i with
    | zero =>
      bits_law (s0 (low a)) 0 (a / 2) n with hf _ _
      exact (app (fixed rfl) opened lit_zero).trans e
    | succ i =>
      bits_law (s (low a)) i (a / 2) n with hf _ _
      exact (app (fixed rfl) opened (lit_succ i)).trans (e.trans (ih ..))

theorem num_next (n a : Nat) : Conv D G (P.T (n+1)) (P.num (n+1) a) (P.of (.Succ (.NatLit n)) (.NatLit a)) := by
  obtain ⟨u, h⟩ := W.typeOK
  exact app (fixed rfl) (at_equal (C := .Pi .Nat (.App P.W (.Var 1))) W.closed .natLit (.succ (.direct .natLit)) (lit_succ n)
    (fun _ => .direct (.pi (.direct .nat) (h _ 1 rfl))) rfl rfl (W.ofTy G)) (lit a)

omit W in
theorem last : HasType D (.Nat :: G) (.Var 0) .Nat := .direct (.var (A := .Nat) rfl)

/-- `cons k v (ofNat k a)` for an unknown `k`. -/
theorem put_unknown (v : Bool) (a : Nat) :
    Direct D (.Nat :: G) (P.put (.Var 0) (P.bit v) (P.of (.Var 0) (.NatLit a))) (.App P.W (.Succ (.Var 0))) :=
  .app (.direct (.app (.direct (.app (W.consTy _) last)) (W.bits ..))) (.direct (.app (.direct (.app (W.ofTy _) last)) (.direct .natLit)))

omit W in
theorem both {f a : Expr} {ρ : Env} (hf : f.subst [x] = f.put ρ) (ha : a.subst [x] = a.put ρ) : (Expr.App f a).subst [x] = (Expr.App f a).put ρ := by
  change Expr.App (f.subst [x]) (a.subst [x]) = .App (f.put ρ) (a.put ρ); rw [hf, ha]
omit W in
/-- `f k x` with a number for the unknown `k`. -/
theorem head {f a b : Expr} {ρ : Env} (h : Fixed f) (ha : a.subst [x] = a.put ρ) (hb : b.subst [x] = b.put ρ) :
    (Expr.App (.App f a) b).subst [x] = (Expr.App (.App f a) b).put ρ := both (both ((h.subst x).trans (h ρ 0).symm) ha) hb

/-- Move the bits up by one place, with `v` at the bottom. `R` gives the bits above it. -/
theorem up {f R : Expr} {v : Bool} (hf : Fixed f) (tf : ∀ G, HasType D G f (.Pi .Nat P.Map)) (hR : Fixed R)
    (tR : ∀ G, HasType D G R (.Pi .Nat (.Pi (.App P.W (.Succ (.Var 0))) (.App P.W (.Var 1)))))
    (z : ∀ G, Conv D G (P.T 0) (.App (.App f (.NatLit 0)) P.nil) P.nil)
    (s : Law D (.App P.W (.Succ K)) (.App (.App f (.Succ K)) (P.of (.Succ K) A)) (P.put K (P.bit v) (.App (.App R K) (P.of (.Succ K) A))))
    (rz : Law D (P.T 0) (.App (.App R (.NatLit 0)) (P.of (.Succ (.NatLit 0)) A)) P.nil)
    (rs : ∀ i, Law D (.App P.W (.Succ K)) (.App (.App R (.Succ K)) (P.put (.Succ K) (P.bit i) (P.of (.Succ K) A)))
      (P.put K (P.bit i) (.App (.App R K) (P.of (.Succ K) A)))) (G) (n a : Nat) :
    Conv D G (P.T n) (.App (.App f (.NatLit n)) (P.num n a)) (P.num n (2 * a + v.toNat)) := by
  obtain ⟨_, t⟩ := W.typeOK
  have next (n) : HasType D G (.Succ (.NatLit n)) .Nat := .direct (.succ (.direct .natLit))
  have rest (n a) : Conv D G (P.T n) (.App (.App R (.NatLit n)) (P.of (.Succ (.NatLit n)) (.NatLit a))) (P.num n a) := by
    induction n generalizing a with
    | zero => bits_law rz 0 a 0 with hR _ _; exact e.trans (W.empty G a).symm
    | succ n ih =>
      have tn : HasType D G (.App R (.NatLit (n+1))) (.Pi (P.T' (n+1)) (P.T (n+1))) := .direct (.app (tR G) (.direct .natLit))
      refine .trans (app (fixed rfl) (.nil tn) (W.first G (n+1) a)) ?_
      bits_law (rs (low a)) 0 (a / 2) n with hR _ _
      have same := replace (C := .App P.W (.Var 0)) W.closed .natLit (.succ (.direct .natLit)) (lit_succ (G := G) n) (fun _ => t _ 0 rfl) rfl rfl
        (fun G => .app (.direct (.app (tR _) last)) (.direct (W.put_unknown (low a) (a / 2)))) (head hR rfl rfl) (head hR rfl rfl)
      simp only [Expr.put, inst_app, inst_var, fixed_const _ _ _ _, hR _ _, show ∀ ρ d n, inst ρ (.NatLit n) d = .NatLit n from fun _ _ _ => rfl] at same
      refine same.trans (.trans (W.wide e ?_ (W.put_direct (W.bits ..) (ih _).left)) ?_)
      · exact .app (.direct (.app (tR G) (next n))) (.direct (.app (.direct (.app (.direct (.app (W.consTy G) (next n))) (W.bits ..))) (.direct (W.next_direct ..))))
      · have := W.join (low a) (.nil (W.bits ..)) (ih (a / 2))
        rwa [show 2 * (a / 2) + (low a).toNat = a by rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [low, h] <;> omega] at this
  cases n with
  | zero => exact (app (fixed rfl) (.nil (.direct (.app (tf G) (.direct .natLit)))) (W.empty G a)).trans ((z G).trans (W.empty ..).symm)
  | succ n =>
    obtain ⟨_, m⟩ := W.mapTy
    have wider : Conv D G (.Pi (P.T (n+1)) (P.T (n+1))) (.App f (.NatLit (n+1))) (.App f (.Succ (.NatLit n))) :=
      at_equal W.closed .natLit (.succ (.direct .natLit)) (lit_succ n) m rfl rfl (tf G)
    refine .trans (app (fixed rfl) wider (W.num_next n a)) ?_
    bits_law s 0 a n with hf _ _, hR _ _
    refine .trans (W.wide e (.app (.direct (.app (tf G) (next n))) (.direct (W.next_direct ..))) (W.put_direct (W.bits ..) (rest ..).left)) ?_
    exact W.join v (.nil (W.bits ..)) (rest ..)

omit W in
/-- Move the bits down by one place. The top one becomes what `top` gives for it. -/
def lower (top : Bool → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | 1, a => (top (low a)).toNat
  | n+2, a => 2 * lower top (n+1) (a / 2) + (low (a / 2)).toNat

theorem down {f : Expr} {top : Bool → Bool} (hf : Fixed f) (tf : ∀ G, HasType D G f (.Pi .Nat P.Map))
    (z : ∀ G, Conv D G (P.T 0) (.App (.App f (.NatLit 0)) P.nil) P.nil)
    (one : ∀ G i, Conv D G (P.T' 0) (.App (.App f (.Succ (.NatLit 0))) (P.put (.NatLit 0) (P.bit i) P.nil)) (P.put (.NatLit 0) (P.bit (top i)) P.nil))
    (s : ∀ i j, Law D (.App P.W (.Succ (.Succ K)))
      (.App (.App f (.Succ (.Succ K))) (P.put (.Succ K) (P.bit i) (P.put K (P.bit j) (P.of K A))))
      (P.put (.Succ K) (P.bit j) (.App (.App f (.Succ K)) (P.put K (P.bit j) (P.of K A))))) (G) (n a : Nat) :
    Conv D G (P.T n) (.App (.App f (.NatLit n)) (P.num n a)) (P.num n (lower top n a)) := by
  obtain ⟨_, t⟩ := W.typeOK
  obtain ⟨_, m⟩ := W.mapTy
  have next (n) : HasType D G (.Succ (.NatLit n)) .Nat := .direct (.succ (.direct .natLit))
  have bit (v) := W.bits (D := D) G v
  have wider (n) : Conv D G (.Pi (P.T (n+1)) (P.T (n+1))) (.App f (.NatLit (n+1))) (.App f (.Succ (.NatLit n))) :=
    at_equal W.closed .natLit (.succ (.direct .natLit)) (lit_succ n) m rfl rfl (tf G)
  have nil : HasType D G P.nil (P.T 0) := (W.empty G 0).right
  match n with
  | 0 => exact (app (fixed rfl) (.nil (.direct (.app (tf G) (.direct .natLit)))) (W.empty G a)).trans ((z G).trans (W.empty ..).symm)
  | 1 =>
    refine .trans (app (fixed rfl) (wider 0) ((W.num_succ 0 a).trans (W.put_equal (.nil (bit _)) (W.empty ..)))) ?_
    refine .trans (W.wide (one G (low a)) (.app (.direct (.app (tf G) (next 0))) (.direct (W.put_direct (bit _) nil))) (W.put_direct (bit _) nil)) ?_
    have := W.join (top (low a)) (.nil (bit _)) (W.empty G 0).symm
    simp only [Nat.mul_zero, Nat.zero_add] at this
    exact this
  | n+2 =>
    have ih := down hf tf z one s G (n+1) (a / 2)
    generalize ha : a / 2 = a' at ih
    refine .trans (app (fixed rfl) (wider (n+1)) (W.num_succ (n+1) a)) ?_
    rw [ha]
    have next2 : HasType D G (.Succ (.Succ (.NatLit n))) .Nat := .direct (.succ (next n))
    let l := Expr.App (.App f (.Succ (.Var 0))) (P.put (.Var 0) (P.bit (low a)) (P.of (.Var 0) (.NatLit a')))
    let r := P.put (.Var 0) (P.bit (low a')) (.App (.App f (.Var 0)) (P.of (.Var 0) (.NatLit a')))
    have tl (G) : Direct D (.Nat :: G) l (.App P.W (.Succ (.Var 0))) :=
      .app (.direct (.app (tf _) (.direct (.succ last)))) (.direct (W.put_unknown ..))
    have tr (G) : Direct D (.Nat :: G) r (.App P.W (.Succ (.Var 0))) :=
      .app (.direct (.app (.direct (.app (W.consTy _) last)) (W.bits ..)))
        (.direct (.app (.direct (.app (tf _) last)) (.direct (.app (.direct (.app (W.ofTy _) last)) (.direct .natLit)))))
    obtain ⟨u, fam⟩ := W.family
    have ty (G) : HasType D (.Nat :: G) (.App P.W (.Succ (.Var 0))) (.Sort u) := .direct (.app (fam _) (.direct (.succ last)))
    have el := replace W.closed .natLit (.succ (.direct .natLit)) (lit_succ (G := G) n) ty rfl rfl tl (head hf rfl rfl) (head hf rfl rfl)
    have er := replace W.closed .natLit (.succ (.direct .natLit)) (lit_succ (G := G) n) ty rfl rfl tr
      (both rfl (head hf rfl rfl)) (both rfl (head hf rfl rfl))
    have tys := types_equal W.closed .natLit (.succ (.direct .natLit)) (lit_succ (G := G) n) ty rfl rfl
    simp only [l, r, Expr.put, inst_app, inst_next, inst_var, fixed_const _ _ _ _, hf _ _, show ∀ ρ d n, inst ρ (.NatLit n) d = .NatLit n from fun _ _ _ => rfl] at el er tys
    bits_law (s (low a) (low a')) 0 (a' / 2) n with hf _ _
    have first := W.first G n a'
    have tc (v) : HasType D G (.App (.App P.cons (.Succ (.NatLit n))) (P.bit v)) (.Pi (P.T' n) (.App P.W (.Succ (.Succ (.NatLit n))))) :=
      .direct (.app (.direct (.app (W.consTy G) (next n))) (bit v))
    have tf2 : HasType D G (.App f (.Succ (.Succ (.NatLit n)))) (.Pi (.App P.W (.Succ (.Succ (.NatLit n)))) (.App P.W (.Succ (.Succ (.NatLit n))))) :=
      .direct (.app (tf G) next2)
    have tf1 : HasType D G (.App f (.Succ (.NatLit n))) (.Pi (P.T' n) (P.T' n)) := .direct (.app (tf G) (next n))
    have go := (app (fixed rfl) (.nil tf2) (app (fixed rfl) (.nil (tc (low a))) first)).trans
      (e.trans (app (fixed rfl) (.nil (tc (low a'))) (app (fixed rfl) (.nil tf1) first)).symm)
    have go := at_type go (.app tf2 (.direct (.app (tc _) (.direct (W.next_direct ..))))) (.app (tc _) (.direct (.app tf1 (.direct (W.next_direct ..))))) tys.symm
    have all := el.trans (go.trans er.symm)
    rw [show lower top (n+2) a = 2 * lower top (n+1) a' + (low a').toNat by rw [← ha]; rfl]
    refine .trans (W.wide all ?_ ?_) (W.join (low a') (.nil (bit _)) ih)
    · exact .app (.direct (.app (tf G) (next (n+1)))) (.direct (W.put_direct (bit _) (.direct (W.num_direct ..))))
    · exact W.put_direct (bit _) ih.left

end Words

/-! ## What the checker finds -/

theorem anywhere (c : D.Closed) {T : Expr} (fT : Fixed T) (fx : Fixed x) (fy : Fixed y) (h : Conv D [] T x y) : Conv D G T x y := by
  have := h.put c (ρ := .Var) (H := G) fun _ _ h => by simp at h
  rwa [Expr.put, Expr.put, Expr.put, fT, fx, fy] at this

/-- `ofNat` takes the first bit from a function `d` that halves a number. `O` and `H` take the parts of its result. -/
theorem first_of {P : Parts} {O H R C : Expr} {d : Nat} (c : D.Closed) (consTy : ∀ G, HasType D G P.cons (.Pi .Nat (.Pi P.B
      (.Pi (.App P.W (.Var 1)) (.App P.W (.Succ (.Var 2)))))))
    (ofTy : ∀ G, HasType D G (.Const P.o []) (.Pi .Nat (.Pi .Nat (.App P.W (.Var 1)))))
    (hO : Fixed O) (hH : Fixed H) (hC : Fixed C) (tO : ∀ G, HasType D G O (.Pi R P.B)) (tH : ∀ G, HasType D G H (.Pi R .Nat))
    (half : ∀ G a, Conv D G R (.App (.Const d []) (.NatLit a)) (call C (.NatLit (a / 2)) (if a % 2 = 1 then P.bit true else P.bit false)))
    (l : Count.Law D (.App P.W (.Succ X)) (P.of (.Succ X) Y) (P.put X (.App O (.App (.Const d []) Y)) (P.of X (.App H (.App (.Const d []) Y)))))
    (o : ∀ v, Count.Law D P.B (.App O (call C X (P.bit v))) (P.bit v)) (h : ∀ v, Count.Law D .Nat (.App H (call C X (P.bit v))) X)
    (G) (n a : Nat) : Conv D G (P.T' n) (P.of (.Succ (.NatLit n)) (.NatLit a)) (P.put (.NatLit n) (P.bit (low a)) (P.num n (a / 2))) := by
  have half := half G a
  rw [show (if a % 2 = 1 then P.bit true else P.bit false) = P.bit (low a) by
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [low, h]] at half
  have l := at_known (G := G) c [a, n] l
  have o := at_known (G := G) c [0, a / 2] (o (low a))
  have h := at_known (G := G) c [0, a / 2] (h (low a))
  simp only [Expr.put, inst_app, inst_next, inst_zero, inst_var, known, List.getD_cons_zero, List.getD_cons_succ, fixed_const _ _ _ _, hO _ _, hH _ _,
    hC _ _] at l o h
  have tc : HasType D G (.App P.cons (.NatLit n)) (.Pi P.B (.Pi (P.T n) (P.T' n))) := .direct (.app (consTy G) (.direct .natLit))
  have tw : HasType D G (.App (.Const P.o []) (.NatLit n)) (.Pi .Nat (P.T n)) := .direct (.app (ofTy G) (.direct .natLit))
  have bit := (app (fun _ _ => rfl) (.nil (tO G)) half).trans o
  have rest := (app (fun _ _ => rfl) (.nil (tH G)) half).trans h
  exact l.trans (app (fixed rfl) (app (fixed rfl) (.nil tc) bit) (app (fixed rfl) (.nil tw) rest))

/-- What the definition `i` is known to do with words. For a function of a gate, only with the gate `g`. -/
inductive Op (D : Signature) (P : Parts) (i : Nat) (g : Option Expr) where
  | toNat (gives : ∀ G n a, Conv D G .Nat (.App (.App (.Const i []) (.NatLit n)) (P.num n a)) (.NatLit (a % 2^n)))
  | get (gives : ∀ G n a j, Conv D G P.B (.App (.App (.App (.Const i []) (.NatLit n)) (P.num n a)) (.NatLit j)) (P.bit (Words.bitAt n a j)))
  | one (out : Nat → Nat → Nat) (gives : ∀ G n a, Conv D G (P.T n) (.App (.App (.Const i []) (.NatLit n)) (P.num n a)) (P.num n (out n a)))
  | zip (out : Nat → Nat → Nat → Nat) (gives : ∀ f G n a b, g = some f →
      Conv D G (P.T n) (Words.call4 (.Const i []) (.NatLit n) f (P.num n a) (P.num n b)) (P.num n (out n a b)))
  | scan (out : Bool → Nat → Nat → Nat → Nat) (gives : ∀ G n a b c,
      Conv D G (P.T n) (Words.call4 (.Const i []) (.NatLit n) (P.num n a) (P.num n b) (P.bit c)) (P.num n (out c n a b)))

/-- The arguments of a definition that could be an operation on words, going by its type. -/
inductive Shape where | of | toNat | get | one | zip | scan
  deriving DecidableEq

/-- What kind of operation the type `T` allows, and for which word type. -/
def shape? : Expr → Option (Shape × Nat)
  | .Pi .Nat (.Pi .Nat (.App (.Const w []) (.Var 1))) => some (.of, w)
  | .Pi .Nat (.Pi (.App (.Const w []) (.Var 0)) .Nat) => some (.toNat, w)
  | .Pi .Nat (.Pi (.App (.Const w []) (.Var 0)) (.App (.Const _ []) (.Var 1))) => some (.one, w)
  | .Pi .Nat (.Pi (.App (.Const w []) (.Var 0)) (.Pi .Nat (.Const _ []))) => some (.get, w)
  | .Pi .Nat (.Pi (.Pi _ (.Pi _ _)) (.Pi (.App (.Const w []) (.Var 1)) (.Pi (.App (.Const _ []) (.Var 2)) (.App (.Const _ []) (.Var 3))))) =>
    some (.zip, w)
  | .Pi .Nat (.Pi (.App (.Const w []) (.Var 0)) (.Pi (.App (.Const _ []) (.Var 1)) (.Pi (.Const _ []) (.App (.Const _ []) (.Var 3))))) =>
    some (.scan, w)
  | _ => none

end K1.Word
