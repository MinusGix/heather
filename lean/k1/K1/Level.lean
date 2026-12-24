import Std

namespace K1

structure Level where
  floor : Nat
  params : List (Nat × Nat)
  deriving DecidableEq, Hashable, Repr

namespace Level

private abbrev Entries := List (Nat × Nat)

/-- Strict key order also excludes duplicate parameters. -/
def Canonical (a : Level) : Prop :=
  a.params.Pairwise (fun x y => x.1 < y.1) ∧ ∀ x ∈ a.params, x.2 ≤ a.floor

def constant (n : Nat) : Level := ⟨n, []⟩
def zero := constant 0
def param (p : Nat) : Level := ⟨0, [(p, 0)]⟩

private def value (v : Nat → Nat) (c : Nat) : Entries → Nat
  | [] => c
  | x :: xs => Max.max (v x.1 + x.2) (value v c xs)

def eval (v : Nat → Nat) (a : Level) := value v a.floor a.params

def add (a : Level) (n : Nat) : Level :=
  ⟨a.floor + n, a.params.map fun x => (x.1, x.2 + n)⟩

def succ (a : Level) := a.add 1

private def merge : Entries → Entries → Entries
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x.1 < y.1 then x :: merge xs (y :: ys)
    else if y.1 < x.1 then y :: merge (x :: xs) ys
    else (x.1, Max.max x.2 y.2) :: merge xs ys

def max (a b : Level) : Level :=
  ⟨Max.max a.floor b.floor, merge a.params b.params⟩

theorem max_zero_zero : Level.zero.max .zero = .zero := by
  simp [max, zero, constant, merge]

def isLeq (a b : Level) : Bool :=
  a.floor ≤ b.floor && a.params.all fun x =>
    b.params.any fun y => x.1 == y.1 && x.2 ≤ y.2

/-- Total arguments model a telescope covering every referenced key. -/
def subst (a : Level) (args : Nat → Level) : Level :=
  a.params.foldr (fun x acc => max ((args x.1).add x.2) acc) (constant a.floor)

theorem canonical_add {a : Level} (h : a.Canonical) (n : Nat) : (a.add n).Canonical := by
  refine ⟨List.pairwise_map.mpr h.1, ?_⟩
  simp only [add, List.forall_mem_map]
  exact fun x hx => Nat.add_le_add_right (h.2 x hx) n

theorem canonical_succ {a : Level} (h : a.Canonical) : a.succ.Canonical :=
  canonical_add h 1

theorem eval_add (v : Nat → Nat) (a : Level) (n : Nat) :
    eval v (a.add n) = eval v a + n := by
  obtain ⟨c, xs⟩ := a
  simp only [eval, add]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, value, ih]; omega

theorem eval_succ (v : Nat → Nat) (a : Level) : eval v a.succ = eval v a + 1 :=
  eval_add v a 1

private theorem merge_valid (xs ys : Entries) (c lo : Nat)
    (hx : (Level.mk c xs).Canonical) (hy : (Level.mk c ys).Canonical)
    (lx : ∀ x ∈ xs, lo ≤ x.1) (ly : ∀ y ∈ ys, lo ≤ y.1) :
    (Level.mk c (merge xs ys)).Canonical ∧ ∀ z ∈ merge xs ys, lo ≤ z.1 := by
  fun_induction merge xs ys generalizing lo
  · rw [merge]; exact ⟨hy, ly⟩
  · rw [merge]; exact ⟨hx, lx⟩; assumption
  all_goals
    rw [merge]
    have origX := hx
    have origY := hy
    simp only [Canonical, List.pairwise_cons, List.forall_mem_cons] at hx hy lx ly
  · rename_i x xs y ys h ih
    rw [if_pos h]
    obtain ⟨⟨s, b⟩, l⟩ := ih (x.1 + 1) ⟨hx.1.2, hx.2.2⟩ origY hx.1.1
      (List.forall_mem_cons.mpr ⟨h, fun z hz => Nat.lt_trans h (hy.1.1 z hz)⟩)
    simp only [Canonical, List.pairwise_cons, List.forall_mem_cons]
    exact ⟨⟨⟨l, s⟩, hx.2.1, b⟩, lx.1, fun z hz => Nat.le_trans lx.1 (Nat.le_of_lt (l z hz))⟩
  · rename_i x xs y ys hn h ih
    rw [if_neg hn, if_pos h]
    obtain ⟨⟨s, b⟩, l⟩ := ih (y.1 + 1) origX ⟨hy.1.2, hy.2.2⟩
      (List.forall_mem_cons.mpr ⟨h, fun z hz => Nat.lt_trans h (hx.1.1 z hz)⟩) hy.1.1
    simp only [Canonical, List.pairwise_cons, List.forall_mem_cons]
    exact ⟨⟨⟨l, s⟩, hy.2.1, b⟩, ly.1, fun z hz => Nat.le_trans ly.1 (Nat.le_of_lt (l z hz))⟩
  · rename_i x xs y ys hn hm ih
    rw [if_neg hn, if_neg hm]
    have e : x.1 = y.1 := by omega
    obtain ⟨⟨s, b⟩, l⟩ := ih (x.1 + 1) ⟨hx.1.2, hx.2.2⟩ ⟨hy.1.2, hy.2.2⟩
      hx.1.1 (by rw [e]; exact hy.1.1)
    simp only [Canonical, List.pairwise_cons, List.forall_mem_cons]
    exact ⟨⟨⟨l, s⟩, Nat.max_le.mpr ⟨hx.2.1, hy.2.1⟩, b⟩, lx.1,
      fun z hz => Nat.le_trans lx.1 (Nat.le_of_lt (l z hz))⟩

theorem canonical_max {a b : Level} (ha : a.Canonical) (hb : b.Canonical) :
    (max a b).Canonical :=
  (merge_valid a.params b.params (Max.max a.floor b.floor) 0
    ⟨ha.1, fun x h => Nat.le_trans (ha.2 x h) (Nat.le_max_left ..)⟩
    ⟨hb.1, fun x h => Nat.le_trans (hb.2 x h) (Nat.le_max_right ..)⟩
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)).1

private theorem value_floor (v : Nat → Nat) (c d : Nat) (xs : Entries) :
    value v (Max.max c d) xs = Max.max c (value v d xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [value, ih]; omega

theorem eval_max (v : Nat → Nat) (a b : Level) :
    eval v (max a b) = Max.max (eval v a) (eval v b) := by
  obtain ⟨c, xs⟩ := a
  obtain ⟨d, ys⟩ := b
  simp only [eval, max]
  fun_induction merge xs ys
  · rw [merge, value, value_floor]
  · rw [merge, value, Nat.max_comm c d, value_floor, Nat.max_comm d]; assumption
  · rename_i h ih
    rw [merge, if_pos h, value, ih]; simp only [value]; omega
  · rename_i hn h ih
    rw [merge, if_neg hn, if_pos h, value, ih]; simp only [value]; omega
  · rename_i x xs y ys hn hm ih
    have e : x.1 = y.1 := by omega
    rw [merge, if_neg hn, if_neg hm, value, ih, value, value]
    simp only [e]
    omega

private theorem merge_bound {n : Nat} (xs ys : Entries)
    (hx : ∀ x ∈ xs, x.1 < n) (hy : ∀ y ∈ ys, y.1 < n) :
    ∀ z ∈ merge xs ys, z.1 < n := by
  fun_induction merge xs ys
  · rw [merge]; exact hy
  · rw [merge]; exact hx; assumption
  all_goals
    rw [merge]
    simp_all only [List.forall_mem_cons, ↓reduceIte, true_and] <;> apply_assumption <;> simp_all

theorem subst_bound (a : Level) {σ : Nat → Level} {n : Nat}
    (h : ∀ i, ∀ p ∈ (σ i).params, p.1 < n) :
    ∀ p ∈ (a.subst σ).params, p.1 < n := by
  unfold subst
  induction a.params with
  | nil => simp [constant]
  | cons x xs ih =>
    apply merge_bound _ _ _ ih
    simp only [add, List.forall_mem_map]
    exact h x.1

theorem canonical_subst (a : Level) {args : Nat → Level} (h : ∀ p, (args p).Canonical) :
    (a.subst args).Canonical := by
  unfold subst
  induction a.params with
  | nil => simp [constant, Canonical]
  | cons x xs ih => exact canonical_max (canonical_add (h _) _) ih

theorem eval_subst (v : Nat → Nat) (a : Level) (args : Nat → Level) :
    eval v (a.subst args) = eval (fun p => eval v (args p)) a := by
  obtain ⟨c, xs⟩ := a
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [subst, List.foldr_cons, eval_max, eval_add] at ih ⊢
    rw [ih]
    rfl

private theorem eval_le (a : Level) (v : Nat → Nat) (n : Nat) :
    eval v a ≤ n ↔ a.floor ≤ n ∧ ∀ x ∈ a.params, v x.1 + x.2 ≤ n := by
  unfold eval
  induction a.params with
  | nil => simp [value]
  | cons x xs ih =>
    rw [value, Nat.max_le, ih, List.forall_mem_cons]
    exact ⟨fun ⟨h, f, t⟩ => ⟨f, h, t⟩, fun ⟨f, h, t⟩ => ⟨h, f, t⟩⟩

private def Covers (xs ys : Entries) :=
  ∀ x ∈ xs, ∃ y ∈ ys, x.1 = y.1 ∧ x.2 ≤ y.2

private theorem le_spec (a b : Level) :
    isLeq a b = true ↔ a.floor ≤ b.floor ∧ Covers a.params b.params := by
  simp [isLeq, Covers, List.all_eq_true, List.any_eq_true]

theorem isLeq_iff_eval {a b : Level} (hb : b.Canonical) :
    isLeq a b = true ↔ ∀ v, eval v a ≤ eval v b := by
  rw [le_spec]
  constructor
  · rintro ⟨f, h⟩ v
    obtain ⟨bf, bt⟩ := (eval_le b v _).mp (Nat.le_refl _)
    refine (eval_le a v _).mpr ⟨Nat.le_trans f bf, fun x hx => ?_⟩
    obtain ⟨y, hy, e, k⟩ := h x hx
    rw [e]
    exact Nat.le_trans (Nat.add_le_add_left k _) (bt y hy)
  · intro h
    have z : eval (fun _ => 0) b ≤ b.floor :=
      (eval_le ..).mpr ⟨Nat.le_refl _, fun y hy => by simpa using hb.2 y hy⟩
    refine ⟨Nat.le_trans ((eval_le ..).mp (h _)).1 z, fun x hx => ?_⟩
    -- Isolate x. Even offset zero must dominate every unrelated summand.
    let v := fun p => if x.1 = p then b.floor + 1 else 0
    have lower := ((eval_le ..).mp (h v)).2 x hx
    simp only [v, if_true] at lower
    apply Decidable.byContradiction
    intro missing
    have upper : eval v b ≤ b.floor + x.2 := by
      refine (eval_le ..).mpr ⟨by omega, fun y hy => ?_⟩
      have bound := hb.2 y hy
      dsimp [v]
      split
      · rename_i e
        have : ¬ x.2 ≤ y.2 := fun k => missing ⟨y, hy, e, k⟩
        omega
      · omega
    unfold v at upper
    omega

private abbrev Sorted (xs : Entries) := xs.Pairwise (fun x y => x.1 < y.1)

private theorem head_le {x y : Nat × Nat} {xs ys : Entries}
    (s : Sorted (y :: ys)) (h : Covers (x :: xs) (y :: ys)) :
    y.1 ≤ x.1 ∧ (x.1 = y.1 → x.2 ≤ y.2) := by
  obtain ⟨z, hz, e, k⟩ := h x (by simp)
  rcases List.mem_cons.mp hz with rfl | hz
  · exact ⟨Nat.le_of_eq e.symm, fun _ => k⟩
  · have := List.rel_of_pairwise_cons s hz
    constructor <;> omega

private theorem tail_covers {x : Nat × Nat} {xs ys : Entries}
    (s : Sorted (x :: xs)) (h : Covers (x :: xs) (x :: ys)) : Covers xs ys := by
  intro z hz
  obtain ⟨w, hw, e, k⟩ := h z (List.mem_cons_of_mem _ hz)
  rcases List.mem_cons.mp hw with rfl | hw
  · have := List.rel_of_pairwise_cons s hz
    omega
  · exact ⟨w, hw, e, k⟩

private theorem covers_antisymm {xs ys : Entries} (sx : Sorted xs) (sy : Sorted ys)
    (h : Covers xs ys) (g : Covers ys xs) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => obtain ⟨_, hy, _⟩ := g y (by simp); cases hy
  | cons x xs ih =>
    cases ys with
    | nil => obtain ⟨_, hx, _⟩ := h x (by simp); cases hx
    | cons y ys =>
      have a := head_le sy h
      have b := head_le sx g
      have key := Nat.le_antisymm b.1 a.1
      have e : x = y := Prod.ext key (Nat.le_antisymm (a.2 key) (b.2 key.symm))
      subst y
      exact congrArg (x :: ·) (ih (List.pairwise_cons.mp sx).2 (List.pairwise_cons.mp sy).2
        (tail_covers sx h) (tail_covers sy g))

theorem eq_iff_eval {a b : Level} (ha : a.Canonical) (hb : b.Canonical) :
    a = b ↔ ∀ v, eval v a = eval v b := by
  refine ⟨by rintro rfl v; rfl, fun h => ?_⟩
  have ab := (le_spec a b).mp ((isLeq_iff_eval hb).mpr fun v => Nat.le_of_eq (h v))
  have ba := (le_spec b a).mp ((isLeq_iff_eval ha).mpr fun v => Nat.le_of_eq (h v).symm)
  have f := Nat.le_antisymm ab.1 ba.1
  have p := covers_antisymm ha.1 hb.1 ab.2 ba.2
  cases a; cases b; simp_all only [Level.mk.injEq, and_self]

end Level
end K1
