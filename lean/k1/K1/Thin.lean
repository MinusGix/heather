import K1.Rename

/-! The smallest context for a question. A comparison deep inside a proof often has a long context and uses little of
it. `thin` drops the variables that don't matter, and the answer there is also one in the long context
(`Thin.typed`, `Thin.equal`). -/

namespace K1

/-- `rename`, without entering closed terms. -/
def Expr.move (ρ : _root_.Nat → _root_.Nat) (e : Expr) : Expr :=
  e.mapOpen (fun c i => if i < c then .Var i else .Var (ρ (i-c) + c)) 0

theorem Expr.move_eq (ρ : _root_.Nat → _root_.Nat) (e : Expr) : e.move ρ = e.rename ρ :=
  mapOpen_eq (by intros; simp [*]) e 0

/-- There and back. -/
theorem move_back {down up : Nat → Nat} (e : Expr) (c : Nat) (h : ∀ i, e.free.testBit (i+c) → up (down i) = i) :
    Raw.inst (fun i => .Var (up i)) (Raw.inst (fun i => .Var (down i)) e c) c = e := by
  unfold Raw.inst
  induction e generalizing c with
  | Var i =>
    by_cases lt : i < c
    · simp only [Expr.mapVars, if_pos lt]
    · have := h (i-c) (by simp [Expr.free, Nat.testBit_shiftLeft, Nat.sub_add_cancel (Nat.le_of_not_lt lt)])
      simp only [Expr.mapVars, if_neg lt, Expr.shift, Nat.not_lt_zero, if_false, Nat.not_lt.mpr (Nat.le_add_left ..),
        Nat.add_sub_cancel, this, Nat.sub_add_cancel (Nat.le_of_not_lt lt)]
  | Pi _ _ a b | Lam _ _ a b | Sigma _ _ a b =>
    simp only [Expr.free, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h
    simp only [Expr.mapVars]
    rw [a c fun i t => h i (.inl t), b (c+1) fun i t => h i (.inr (by rwa [Nat.add_comm 1, Nat.add_assoc]))]
  | App _ _ a b | Refl _ _ a b | SRefl _ _ a b | MkSquash _ _ a b | ElimEmpty _ _ a b | ElimSEmpty _ _ a b =>
    simp only [Expr.free, Nat.testBit_or, Bool.or_eq_true] at h
    simp only [Expr.mapVars]
    rw [a c fun i t => h i (.inl t), b c fun i t => h i (.inr t)]
  | Pair _ _ _ a b d | Id _ _ _ a b d | SEq _ _ _ a b d | J _ _ _ a b d | ElimSquash _ _ _ a b d =>
    simp only [Expr.free, Nat.testBit_or, Bool.or_eq_true] at h
    simp only [Expr.mapVars]
    rw [a c fun i t => h i (.inl t), b c fun i t => h i (.inr (.inl t)), d c fun i t => h i (.inr (.inr t))]
  | Fst _ a | Snd _ a | Succ _ a | Squash _ a | UnsquashEmpty _ a =>
    simp only [Expr.free] at h
    simp only [Expr.mapVars]
    rw [a c h]
  | ElimNat _ _ _ _ a b d e =>
    simp only [Expr.free, Nat.testBit_or, Bool.or_eq_true] at h
    simp only [Expr.mapVars]
    rw [a c fun i t => h i (.inl t), b c fun i t => h i (.inr (.inl t)), d c fun i t => h i (.inr (.inr (.inl t))),
      e c fun i t => h i (.inr (.inr (.inr t)))]
  | _ => rfl

/-- `a` gives a position, counted from the oldest variable, for each variable of a context. `n` is the length of
the context that the positions are in. Past the end, both contexts go on alike. -/
def place (a : Array Nat) (n i : Nat) : Nat :=
  if h : i < a.size then n - 1 - a[a.size - 1 - i] else i - a.size + n

theorem place_push (a : Array Nat) (n i x : Nat) (low : ∀ h : i < a.size, a[a.size - 1 - i] < n) :
    place (a.push x) (n+1) (i+1) = place a n i + 1 := by
  simp only [place, Array.size_push, Nat.add_lt_add_iff_right]
  split
  · rename_i h
    have := low h
    simp only [Array.getElem_push, show a.size + 1 - 1 - (i+1) = a.size - 1 - i by omega, show a.size - 1 - i < a.size by omega,
      dite_true]
    omega
  · omega

theorem place_skip (a : Array Nat) (n i x : Nat) : place (a.push x) n (i+1) = place a n i := by
  simp only [place, Array.size_push, Nat.add_lt_add_iff_right]
  split
  · simp only [Array.getElem_push, show a.size + 1 - 1 - (i+1) = a.size - 1 - i by omega, show a.size - 1 - i < a.size by omega,
      dite_true]
  · omega

theorem place_last (a : Array Nat) (n : Nat) : place (a.push n) (n+1) 0 = 0 := by simp [place]

theorem place_grow (a : Array Nat) (n i : Nat) (low : ∀ h : i < a.size, a[a.size - 1 - i] < n) :
    place a (n+1) i = place a n i + 1 := by
  simp only [place]
  split
  · have := low ‹_›; omega
  · omega

/-- The variables of `G` in the set `m`, and all that their types use. -/
structure Thin (G : Ctx) (m : Nat) where
  ctx : Ctx
  /-- Where each variable of `G` is in `ctx`. -/
  downs : Array Nat
  /-- Where each variable of `ctx` is in `G`. -/
  ups : Array Nat
  low : ∀ (k : Nat) (h : k < ups.size), ups[k] < downs.size
  renames : Renames (place ups downs.size) ctx G
  keeps : ∀ i, m.testBit i → (∀ h : i < downs.size, downs[downs.size - 1 - i] < ups.size) ∧
    place ups downs.size (place downs ups.size i) = i

namespace Thin
variable {G : Ctx} {m : Nat}

def down (t : Thin G m) (e : Expr) : Expr := e.move (place t.downs t.ups.size)
def up (t : Thin G m) (e : Expr) : Expr := e.move (place t.ups t.downs.size)

theorem up_down (t : Thin G m) {e : Expr} (h : ∀ i, e.free.testBit i → m.testBit i) : t.up (t.down e) = e := by
  rw [up, down, Expr.move_eq, Expr.move_eq]
  exact move_back e 0 fun i b => (t.keeps i (h i b)).2

end Thin

theorem Renames.skip {ρ : Nat → Nat} {G H : Ctx} (r : Renames ρ G H) (A : Expr) : Renames (fun i => ρ i + 1) G (A :: H) :=
  fun i B h => by
    obtain ⟨C, l, e⟩ := r i B h
    refine ⟨C, l, ?_⟩
    rw [← Raw.shift_shift, e]
    refine Nominal.mapVars_mapVars (fun c i _ => ?_) _ 0 ((Expr.looseBvars_sound ..).mp (Nat.le_refl _))
    split
    · simp only [Expr.mapVars, if_pos ‹_›]
    · simp only [Expr.shift, Expr.mapVars, Nat.not_lt_zero, if_false, Nat.not_lt.mpr (Nat.le_add_left ..), Nat.add_right_comm]

def thin : (G : Ctx) → (m : Nat) → Thin G m
  | [], _ => ⟨[], #[], #[], nofun, nofun, fun i _ => ⟨nofun, by simp [place]⟩⟩
  | A :: G, m =>
    if bit : m.testBit 0 then
      let t := thin G ((m >>> 1) ||| A.free)
      { ctx := t.down A :: t.ctx
        downs := t.downs.push t.ups.size
        ups := t.ups.push t.downs.size
        low := fun k h => by
          simp only [Array.getElem_push, Array.size_push]
          split
          · exact Nat.lt_succ_of_lt (t.low ..)
          · exact Nat.lt_succ_self _
        renames := by
          have same : place (t.ups.push t.downs.size) (t.downs.push t.ups.size).size = under (place t.ups t.downs.size) := by
            funext i
            rw [Array.size_push]
            cases i with
            | zero => exact place_last ..
            | succ i => exact place_push _ _ _ _ fun h => t.low _ _
          have back : (t.down A).rename (place t.ups t.downs.size) = A := by
            rw [← Expr.move_eq]; exact t.up_down fun i b => by rw [Nat.testBit_or, b, Bool.or_true]
          rw [same]
          have := t.renames.under (t.down A)
          rwa [back] at this
        keeps := fun i b => by
          simp only [Array.size_push]
          cases i with
          | zero => exact ⟨fun _ => by simp, by rw [place_last, place_last]⟩
          | succ i =>
            have ⟨l, e⟩ := t.keeps i (by
              rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.add_comm 1, b, Bool.true_or])
            refine ⟨fun h => ?_, by rw [place_push _ _ _ _ l, place_push _ _ _ _ fun h => t.low _ _, e]⟩
            have := l (by omega)
            simp only [Array.getElem_push, show t.downs.size + 1 - 1 - (i+1) = t.downs.size - 1 - i by omega,
              show t.downs.size - 1 - i < t.downs.size by omega, dite_true]
            omega }
    else
      let t := thin G (m >>> 1)
      { ctx := t.ctx
        downs := t.downs.push 0
        ups := t.ups
        low := fun k h => by rw [Array.size_push]; exact Nat.lt_succ_of_lt (t.low ..)
        renames := by
          rw [Array.size_push, show place t.ups (t.downs.size+1) = fun i => place t.ups t.downs.size i + 1 from
            funext fun i => place_grow _ _ _ fun h => t.low _ _]
          exact t.renames.skip A
        keeps := fun i b => by
          simp only [Array.size_push]
          cases i with
          | zero => exact absurd b bit
          | succ i =>
            have ⟨l, e⟩ := t.keeps i (by rw [Nat.testBit_shiftRight, Nat.add_comm 1, b])
            refine ⟨fun h => ?_, by rw [place_skip, place_grow _ _ _ fun h => t.low _ _, e]⟩
            have := l (by omega)
            simp only [Array.getElem_push, show t.downs.size + 1 - 1 - (i+1) = t.downs.size - 1 - i by omega,
              show t.downs.size - 1 - i < t.downs.size by omega, dite_true]
            exact this }

/-- The variables in `m`, those that their types use, and so on. -/
def reach : Ctx → (i m : Nat) → Nat
  | [], _, m => m
  | A :: G, i, m => reach G (i+1) (if m.testBit i then m ||| (A.free <<< (i+1)) else m)

/-- Nothing if all variables are needed. A term with a variable that has no binder can use others beyond them. -/
def thin? (G : Ctx) (m : Nat) : Option (Thin G m) :=
  let all := (1 <<< G.length) - 1
  if m &&& all = all || reach G 0 m &&& all = all then none else some (thin G m)

-- An equality between uses of the oldest of three variables. The middle one goes.
#guard (thin? [.Id .Nat (.Var 1) (.Var 1), .Unit .zero, .Nat] 1).map (·.ctx) = some [.Id .Nat (.Var 0) (.Var 0), .Nat]
#guard (thin? [.Id .Nat (.Var 1) (.Var 1), .Unit .zero, .Nat] 1).map (·.up (.App (.Var 0) (.Var 1))) = some (.App (.Var 0) (.Var 2))
#guard (thin? [.Id .Nat (.Var 0) (.Var 0), .Nat] 1).isNone
#guard (thin? [.Nat] (Expr.free (.App (.Var 0) (.Var 5)))).isNone

namespace Thin
variable {D : Signature} {G : Ctx} {e x y A B : Expr}

theorem typed (c : D.Closed) (t : Thin G e.free) (h : Direct D t.ctx (t.down e) A) : Direct D G e (t.up A) := by
  have := h.rename c t.renames
  rwa [← Expr.move_eq, ← Expr.move_eq, show Expr.move _ (t.down e) = e from t.up_down fun _ => id] at this

theorem equal (c : D.Closed) (t : Thin G (A.free ||| (x.free ||| y.free)))
    (h : Conv D t.ctx (t.down A) (t.down x) (t.down y)) : Conv D G A x y := by
  have := h.rename c t.renames
  rw [← Expr.move_eq, ← Expr.move_eq, ← Expr.move_eq, show Expr.move _ (t.down A) = A from t.up_down fun i b => by simp [b],
    show Expr.move _ (t.down x) = x from t.up_down fun i b => by simp [b],
    show Expr.move _ (t.down y) = y from t.up_down fun i b => by simp [b]] at this
  exact this

theorem becomes (c : D.Closed) (t : Thin G (A.free ||| x.free))
    (h : Conv D t.ctx (t.down A) (t.down x) y) : Conv D G A x (t.up y) := by
  have := h.rename c t.renames
  rw [← Expr.move_eq, ← Expr.move_eq, ← Expr.move_eq, show Expr.move _ (t.down A) = A from t.up_down fun i b => by simp [b],
    show Expr.move _ (t.down x) = x from t.up_down fun i b => by simp [b]] at this
  exact this

end Thin

end K1
