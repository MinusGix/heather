import K1.Machine

/-! What holds in a signature also holds in one with more declarations. So a checker can keep what it found out about a definition
while it goes through a file. -/

namespace K1

/-- `E` has all that `D` has, and maybe more. -/
structure Grows (D E : Signature) : Prop where
  universes : D.universes ≤ E.universes
  arity : ∀ {i n}, D.arity i = some n → E.arity i = some n
  type : ∀ {i n}, D.arity i = some n → E.typeAt i = D.typeAt i
  body : ∀ {i n}, D.arity i = some n → E.bodyAt i = D.bodyAt i
  target : ∀ {i n}, D.arity i = some n → E.target i = D.target i
  rule : ∀ {i n}, D.arity i = some n → E.rule i = D.rule i
  struct : ∀ {i n}, D.arity i = some n → E.struct i = D.struct i

namespace Grows
variable {D E F : Signature} {G : Ctx} {e x y A : Expr}

theorem refl (D : Signature) : Grows D D := ⟨Nat.le_refl _, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem trans (h : Grows D E) (k : Grows E F) : Grows D F :=
  ⟨Nat.le_trans h.universes k.universes, fun a => k.arity (h.arity a), fun a => (k.type (h.arity a)).trans (h.type a),
    fun a => (k.body (h.arity a)).trans (h.body a), fun a => (k.target (h.arity a)).trans (h.target a),
    fun a => (k.rule (h.arity a)).trans (h.rule a), fun a => (k.struct (h.arity a)).trans (h.struct a)⟩

theorem valid (h : Grows D E) {u : Level} (v : Valid D u) : Valid E u := ⟨v.1, fun p m => Nat.lt_of_lt_of_le (v.2 p m) h.universes⟩
theorem instance' (h : Grows D E) {i : Nat} {ls : List Level} (v : InstanceOf D i ls) : InstanceOf E i ls := ⟨h.arity v.1, fun l m => h.valid (v.2 l m)⟩

theorem step (g : Grows D E) (s : Step D x y) : Step E x y := by
  induction s with
  | delta i b => exact .delta (g.instance' i) (by rw [g.body i.1]; exact b)
  | rule i b t f r => exact .rule (g.instance' i) (by rw [g.body i.1]; exact b) (by rw [g.target i.1]; exact t) f (by rw [g.rule i.1]; exact r)
  | beta => exact .beta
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

set_option hygiene false
local macro "all_rules" : tactic => `(tactic| (
    all_goals intros
    all_goals first
      | (rename_i i; rw [← g.type i.1]; exact .const (g.instance' i))
      | (rename_i h; exact .sort (g.valid h))
      | (rename_i h; exact .unit (g.valid h))
      | (rename_i h; exact .triv (g.valid h))
      | (rename_i h; exact .empty (g.valid h))
      | (rename_i h; exact .sempty (g.valid h))
      | (rename_i s; exact .compute (g.step s))
      | (rename_i i t s _ all; exact .struct _ (g.instance' i) t (by rw [g.struct i.1]; exact s) all)
      | exact .var (by assumption)
      | exact .nat
      | exact .zero
      | exact .natLit
      | exact .unit
      | exact .empty
      | exact .sempty
      | exact .seqProof
      | exact .packed
      | exact .litZero
      | exact .litSucc
      | (apply HasType.direct <;> assumption)
      | (apply HasType.change <;> assumption)
      | (apply Direct.pi <;> assumption)
      | (apply Direct.sigma <;> assumption)
      | (apply Direct.lam <;> assumption)
      | (apply Direct.freshApp <;> assumption)
      | (apply Direct.app <;> assumption)
      | (apply Direct.pair <;> assumption)
      | (apply Direct.fst <;> assumption)
      | (apply Direct.snd <;> assumption)
      | (apply Direct.elimEmpty <;> assumption)
      | (apply Direct.id <;> assumption)
      | (apply Direct.refl <;> assumption)
      | (apply Direct.j <;> assumption)
      | (apply Direct.seq <;> assumption)
      | (apply Direct.srefl <;> assumption)
      | (apply Direct.elimSEmpty <;> assumption)
      | (apply Direct.squash <;> assumption)
      | (apply Direct.mkSquash <;> assumption)
      | (apply Direct.elimSquash <;> assumption)
      | (apply Direct.unsquashEmpty <;> assumption)
      | (apply Direct.succ <;> assumption)
      | (apply Direct.elimNat <;> assumption)
      | (apply Conv.nil <;> assumption)
      | (apply Conv.back <;> assumption)
      | (apply Conv.link <;> assumption)
      | (apply Edge.change <;> assumption)
      | (apply Edge.piEta <;> assumption)
      | (apply Edge.sigmaEta <;> assumption)
      | (apply Edge.pi <;> assumption)
      | (apply Edge.sigma <;> assumption)
      | (apply Edge.id <;> assumption)
      | (apply Edge.seq <;> assumption)
      | (apply Edge.squash <;> assumption)
      | (apply Edge.succ <;> assumption)
      | (apply Edge.fst <;> assumption)
      | (apply Edge.snd <;> assumption)
      | (apply Edge.app <;> assumption)
      | (apply Edge.refl <;> assumption)
      | (apply Edge.elimEmpty <;> assumption)
      | (apply Edge.elimSEmpty <;> assumption)
      | (apply Edge.j <;> assumption)
      | (apply Edge.elimNat <;> assumption)))
set_option hygiene true

theorem direct (g : Grows D E) (t : Direct D G e A) : Direct E G e A := by
  apply Direct.rec
    (motive_1 := fun G e A _ => HasType E G e A) (motive_2 := fun G e A _ => Direct E G e A)
    (motive_3 := fun G A x y _ => Conv E G A x y) (motive_4 := fun G A x y _ => Edge E G A x y) (t := t)
  all_rules

theorem conv (g : Grows D E) (t : Conv D G A x y) : Conv E G A x y := by
  apply Conv.rec
    (motive_1 := fun G e A _ => HasType E G e A) (motive_2 := fun G e A _ => Direct E G e A)
    (motive_3 := fun G A x y _ => Conv E G A x y) (motive_4 := fun G A x y _ => Edge E G A x y) (t := t)
  all_rules

theorem typed (g : Grows D E) (t : HasType D G e A) : HasType E G e A := (g.conv (.nil t)).left

end Grows

namespace Machine
variable {D E : Signature} {G : Ctx} {e f a A : Expr} {u : Level}

def Call.grow (g : Grows D E) (c : Call D G f a) : Call E G f a :=
  ⟨c.F, c.A, c.B, c.Sa, c.uF, c.ua, c.u, g.direct c.typeF, g.typed c.sortF, g.conv c.pi, g.direct c.typeA, g.typed c.sortA, g.conv c.dom, g.direct c.type, g.typed c.sort⟩

def Fn.grow (g : Grows D E) (c : Fn D G e) : Fn E G e := ⟨c.A, c.B, c.ua, c.u, let ⟨_, d, p⟩ := c.has; ⟨_, g.direct d, g.conv p⟩, g.typed c.sortA, g.typed c.sortB⟩

def Red.grow (g : Grows D E) (c : Red D G e A u) : Red E G e A u := ⟨c.to, c.B, g.step c.step, g.direct c.type, g.typed c.sort, g.conv c.same⟩
end Machine

end K1
