import K1.Word

/-! Computing with environments. `(λ x. b) a` computes to `b` with `a` for `x`, and a checker that writes that term out has to
type all of it again. This machine keeps `b` as it is, next to a list of what its variables stand for. So `b` is typed
once, under its binder, and `Conv.put` says that it has its type for all values of its variables.

A closure is a term in a context together with such a list. The term that it stands for (`Clo.read`) is only needed
in the proofs, and where the machine hands a result back. -/

namespace K1.Machine
open Raw

mutual
/-- `e` in the context `ctx`, where it has the type `A`, which is in the universe `u`. -/
inductive Clo where
  | mk (ctx : Ctx) (e A : Expr) (u : Level) (env : Env)
/-- What the variables of a context stand for, the newest first. `x` is the term, and `c` what to compute for it. A value is
remembered under its number `id`. Below the last entry, the variables are those of the context that the machine runs in. -/
inductive Env where
  | top
  | cons (x : Thunk Expr) (id : Nat) (c : Clo) (rest : Env)
end

namespace Env
/-- The term for each variable. -/
def read : Env → Raw.Env
  | .top => .Var
  | .cons x _ _ r => push x.get r.read

def get? : Env → Nat → Option (Thunk Expr × Nat × Clo)
  | .top, _ => none
  | .cons x n c _, 0 => some (x, n, c)
  | .cons _ _ _ r, i+1 => r.get? i

/-- The first list in front of the second. -/
def append : Env → Env → Env
  | .top, r => r
  | .cons x n c s, r => .cons x n c (s.append r)
end Env

namespace Clo
def ctx : Clo → Ctx | mk G _ _ _ _ => G
def e : Clo → Expr | mk _ e _ _ _ => e
def A : Clo → Expr | mk _ _ A _ _ => A
def u : Clo → Level | mk _ _ _ u _ => u
def env : Clo → Env | mk _ _ _ _ s => s
/-- The term that this stands for, and its type. -/
def read (c : Clo) : Expr := c.e.put c.env.read
def type (c : Clo) : Expr := c.A.put c.env.read
end Clo

/-- `a` has a type that is equal to `X`. The checker only knows that a comparison of types in the same universe can go on
from another, so `u` is always given. -/
def Has (D : Signature) (H : Ctx) (u : Level) (X a : Expr) : Prop := ∃ A, Direct D H a A ∧ Conv D H (.Sort u) A X

theorem Has.typed (h : Has D H u X a) : HasType D H a X := let ⟨_, t, p⟩ := h; .change t p
theorem Has.to (h : Has D H u X a) (q : Conv D H (.Sort u) X Y) : Has D H u Y a := let ⟨_, t, p⟩ := h; ⟨_, t, p.trans q⟩

/-- Another type for a comparison. -/
theorem cast (p : Conv D H X a b) (ha : Has D H u X a) (hb : Has D H u X b) (q : Conv D H (.Sort u) X Y) : Conv D H Y a b :=
  .single (ha.to q).typed (hb.to q).typed (.change q p)

mutual
/-- Each variable stands for something of its type. `H` is the context that the machine runs in. -/
inductive Fits (D : Signature) (H : Ctx) : Ctx → Env → Prop where
  | base : Fits D H H .top
  | closed : Fits D H [] .top
  | cons : Fits D H G r → Good D H c → Direct D H x.get (A.put r.read) → Conv D H (A.put r.read) x.get c.read →
      Conv D H (.Sort c.u) c.type (A.put r.read) → Fits D H (A :: G) (.cons x n c r)
inductive Good (D : Signature) (H : Ctx) : Clo → Prop where
  | mk : Fits D H G s → Direct D G e A → HasType D G A (.Sort u) → Good D H (.mk G e A u s)
end

/-- `c` computes to `v`. -/
structure Result (D : Signature) (H : Ctx) (c v : Clo) : Prop where
  good : Good D H v
  level : v.u = c.u
  type : Conv D H (.Sort c.u) v.type c.type
  same : Conv D H c.type c.read v.read

variable {D : Signature} {H G : Ctx} {s r : Env} {c v w : Clo} {e f a A B X Y : Expr} {u : Level} {i n : Nat} {x : Thunk Expr}

theorem put_var (e : Expr) : e.put .Var = e := by
  have : (fun c i => if i < c then Expr.Var i else (Expr.Var (i-c)).shift c 0) = fun _ i => .Var i := by
    funext c i; split
    · rfl
    · simp only [Expr.shift, Expr.mapVars, Nat.not_lt_zero, if_false]; congr 1; omega
  unfold Expr.put inst; rw [this]
  generalize 0 = d
  induction e generalizing d <;> simp only [Expr.mapVars, *]

theorem put_shift (A : Expr) (s : Raw.Env) (x : Expr) (i : Nat) : (A.shift (i+1) 0).put (push x s) = (A.shift i 0).put s := by
  rw [Expr.put, inst_shift, Expr.put, inst_shift]; rfl

theorem Fits.puts (h : Fits D H G s) : Puts D s.read G H := by
  induction G generalizing s with
  | nil => intro i A l; cases l
  | cons A G ih =>
    cases h with
    | base => intro i B l; simp only [Env.read, put_var]; exact .var l
    | cons f _ d _ _ =>
      intro i B l
      cases i with
      | zero => cases l; rw [Env.read, put_shift, Expr.shift_zero]; exact d
      | succ i => rw [Env.read, put_shift]; exact ih f i B l

theorem Good.direct (cl : D.Closed) (h : Good D H c) : Direct D H c.read c.type := by
  cases h with | mk f t _ => exact (K1.puts cl).direct cl f.puts t

theorem Good.typed (cl : D.Closed) (h : Good D H c) : HasType D H c.type (.Sort c.u) := by
  cases h with | mk f _ t => exact ((Conv.nil t).put cl f.puts).left

theorem Good.has (cl : D.Closed) (h : Good D H c) : Has D H c.u c.type c.read := ⟨_, h.direct cl, .nil (h.typed cl)⟩

theorem Result.has (cl : D.Closed) (h : Result D H c v) : Has D H c.u c.type v.read := ⟨_, h.good.direct cl, h.type⟩

theorem Result.refl (cl : D.Closed) (h : Good D H c) : Result D H c c :=
  ⟨h, rfl, .nil (h.typed cl), .nil (.direct (h.direct cl))⟩

theorem Result.trans (cl : D.Closed) (h : Result D H c v) (k : Result D H v w) : Result D H c w :=
  have t := h.level ▸ k.type
  ⟨k.good, k.level.trans h.level, t.trans h.type,
    h.same.trans (cast (u := c.u) k.same (h.level ▸ h.good.has cl) (h.level ▸ k.has cl) h.type)⟩

/-- One step from a closure to another. All steps of the machine go through this. -/
theorem link (cl : D.Closed) (hc : Good D H c) (hv : Good D H v) (l : v.u = c.u) (t : Conv D H (.Sort c.u) v.type c.type)
    (e : Edge D H c.type c.read v.read) : Result D H c v :=
  ⟨hv, l, t, .single (.direct (hc.direct cl)) (.change (hv.direct cl) t) e⟩

/-- A reduction inside of the context. -/
theorem step (cl : D.Closed) (h : Good D H (.mk G e A u s)) (st : Step D e a) (ta : Direct D G a B) (tB : HasType D G B (.Sort u))
    (t : Conv D H (.Sort u) (B.put s.read) (A.put s.read)) : Result D H (.mk G e A u s) (.mk G a B u s) := by
  cases h with | mk f te tA =>
  exact link cl (.mk f te tA) (.mk f ta tB) rfl t (.compute (st.put cl _))

/-! ## Variables and functions -/

theorem Fits.look (h : Fits D H G s) (g : s.get? i = some (x, n, c)) :
    ∃ A, G[i]? = some A ∧ Good D H c ∧ Conv D H ((A.shift (i+1) 0).put s.read) (s.read i) c.read ∧
      Conv D H (.Sort c.u) c.type ((A.shift (i+1) 0).put s.read) := by
  induction s using Env.rec (motive_1 := fun _ => True) generalizing G i with
  | mk => trivial
  | top => cases g
  | cons y m d r _ ih =>
    cases h with | cons f good _ same types =>
    cases i with
    | zero => cases g; exact ⟨_, rfl, good, by rw [Env.read, put_shift, Expr.shift_zero]; exact same, by rw [Env.read, put_shift, Expr.shift_zero]; exact types⟩
    | succ i =>
      obtain ⟨A, l, r⟩ := ih f g
      exact ⟨A, l, by rw [Env.read, put_shift]; exact r⟩

/-- A variable computes to what it stands for. -/
theorem look_up (h : Good D H (.mk G (.Var i) A u s)) (g : s.get? i = some (x, n, c)) (l : c.u = u) : Result D H (.mk G (.Var i) A u s) c := by
  cases h with | mk f t _ =>
  obtain ⟨B, b, good, same, types⟩ := f.look g
  have : A = B.shift (i+1) 0 := by cases t with | var a => rw [b] at a; cases a; rfl
  subst this
  exact ⟨good, l, l ▸ types, by rw [Clo.read, Clo.e, Clo.env, Expr.put, inst_var]; exact same⟩

/-- A closed term needs no context. -/
theorem alone (cl : D.Closed) (h : Good D H (.mk G e A u s)) (he : e.looseBvars = 0) (hA : A.looseBvars = 0) (d : Direct D [] e A)
    (t : HasType D [] A (.Sort u)) : Result D H (.mk G e A u s) (.mk [] e A u .top) := by
  have same (x : Expr) (h : x.looseBvars = 0) : x.put s.read = x.put Env.top.read := by
    rw [Expr.put, Expr.put, inst_closed _ x 0 (by omega), inst_closed _ x 0 (by omega)]
  refine ⟨.mk .closed d t, rfl, ?_, ?_⟩
  · show Conv D H _ (A.put Env.top.read) (A.put s.read); rw [← same A hA]; exact .nil (h.typed cl)
  · show Conv D H _ (e.put s.read) (e.put Env.top.read); rw [← same e he]; exact .nil (.direct (h.direct cl))

/-- A call. The body of `v` gets one more variable, which stands for the argument. -/
theorem enter {Gv : Ctx} {ev Tv A' B' Sa F : Expr} {uv ua uF : Level} {sv : Env} (cl : D.Closed)
    (h : Good D H (.mk G (.App f a) (B.subst [a]) u s))
    (hf : Good D H (.mk G f F uF s)) (pi : Conv D G (.Sort uF) F (.Pi A B)) (rf : Result D H (.mk G f F uF s) (.mk Gv ev Tv uv sv))
    (ha : Good D H (.mk G a Sa ua s)) (dom : Conv D G (.Sort ua) Sa A) (ra : Result D H (.mk G a Sa ua s) c)
    (tv : HasType D Gv ev (.Pi A' B')) (tB : HasType D (A' :: Gv) B' (.Sort u))
    (types : Conv D H (.Sort ua) c.type (A'.put sv.read))
    (dx : Direct D H x.get (A'.put sv.read)) (ex : Conv D H (A'.put sv.read) x.get c.read)
    (out : Conv D H (.Sort u) (B'.put (push x.get sv.read)) ((B.subst [a]).put s.read)) :
    Result D H (.mk G (.App f a) (B.subst [a]) u s) (.mk (A' :: Gv) (fresh ev) B' u (.cons x n c sv)) := by
  have fits := match h with | .mk f _ _ => f.puts
  have fv := match rf.good with | .mk f _ _ => f
  have cu : c.u = ua := ra.level
  refine link cl h (.mk (.cons fv ra.good dx ex (cu ▸ types)) (.freshApp tv) tB) rfl out ?_
  have p : Conv D H ((Expr.Pi A B).put s.read) (f.put s.read) (ev.put sv.read) :=
    cast (u := uF) rf.same (hf.has cl) (rf.has cl) (pi.put cl fits)
  have toA := dom.put cl fits
  have q : Conv D H (A.put s.read) (a.put s.read) x.get :=
    (cast ra.same (ha.has cl) (ra.has cl) toA).trans
      (cast ex.symm ⟨_, ra.good.direct cl, types⟩ ⟨_, dx, .nil types.right⟩ (types.symm.trans (ra.type.trans toA)))
  have e : Edge D H ((B.subst [a]).put s.read) _ _ := (inst_subst' s.read B a) ▸ Edge.app p q
  show Edge D H _ _ ((fresh ev).put (push x.get sv.read))
  rw [Expr.put, inst_fresh]
  exact e

/-- What to put for a variable of the type `T`, given something of an equal type. -/
theorem wrap {T t R : Expr} (ha : Direct D H t R) (q : Conv D H (.Sort u) R T) :
    Direct D H (.App (.Lam T (.Var 0)) t) T ∧ Conv D H T (.App (.Lam T (.Var 0)) t) t := by
  have d : Direct D H (.App (.Lam T (.Var 0)) t) T := by
    have := Direct.app (.direct (.lam q.right (.direct (.var (G := T :: H) (i := 0) rfl)))) (.change ha q)
    rwa [show (T.shift 1 0).subst [t] = T from ?_] at this
    have := inst_subst (.Var) (T.shift 1 0) t
    rw [inst_shift] at this
    exact (put_var _).symm.trans (this.trans (put_var T))
  have b : Step D (.App (.Lam T (.Var 0)) t) ((Expr.Var 0).subst [t]) := .beta
  rw [show (Expr.Var 0).subst [t] = t by simp [Expr.subst, Expr.replace, Expr.mapVars, Expr.shift_zero]] at b
  exact ⟨d, .single (.direct d) (.change ha q) (.compute b)⟩

/-! ## A computed target

For `match x { … }`, `x` computes to a closure `v` of its own. Its variables are put in front of the others, and the target is then the term of `v`. -/

theorem push_puts {x : Expr} (h : Direct D H x A) : Puts D (push x .Var) (A :: H) H := by
  intro i B l
  cases i with
  | zero => cases l; rw [put_shift, Expr.shift_zero, put_var]; exact h
  | succ i => rw [put_shift, put_var]; exact .var l

theorem subst_put (B x : Expr) : B.subst [x] = B.put (push x .Var) := by
  have := inst_subst .Var B x
  rw [show inst .Var x = x from put_var x, show inst .Var (B.subst [x]) = _ from put_var _] at this
  exact this

def next : Raw.Env := fun i => .Var (i+1)

theorem next_eq (e : Expr) : e.shift 1 0 = e.put next := by
  have := inst_shift .Var e 1 0
  rw [show inst .Var _ = _ from put_var _] at this
  exact this

theorem next_puts : Puts D next H (X :: H) := by
  intro i A l
  rw [← next_eq, shift_shift]
  exact .var (i := i+1) l

theorem next_back (e x : Expr) : (e.put next).put (push x .Var) = e := by
  have a := inst_shift .Var e 1 0
  rw [show inst .Var _ = _ from put_var _] at a
  have b := inst_shift (push x .Var) e 1 0
  rw [a] at b
  exact b.trans (put_var e)

/-- A family of types at two arguments that are equal. -/
theorem family {x y : Expr} (cl : D.Closed) (tA : HasType D H A (.Sort ua)) (tB : HasType D (A :: H) B (.Sort u)) (hx : Direct D H x A) (hy : Direct D H y A)
    (q : Conv D H A x y) : Conv D H (.Sort u) (B.subst [x]) (B.subst [y]) := by
  have l : HasType D H (.Lam A B) (.Pi A (.Sort u)) := .direct (.lam tA tB)
  have at' {z} (h : Direct D H z A) : HasType D H (B.subst [z]) (.Sort u) := by
    rw [subst_put]; exact ((Conv.nil tB).put cl (push_puts h)).left
  have app {z} (h : Direct D H z A) : HasType D H (.App (.Lam A B) z) (.Sort u) := .direct (.app l (.direct h))
  exact ((Conv.single (app hx) (at' hx) (.compute .beta)).symm.trans (.single (app hx) (app hy) (.app (.nil l) q))).trans
    (.single (app hy) (at' hy) (.compute .beta))

/-- `f t` has the type of `f x` when `x` and `t` are equal, also if `t` itself has another type at first. -/
theorem app_typed {f x t : Expr} (cl : D.Closed) (hf : Has D H (ua.max u) (.Pi A B) f) (tA : HasType D H A (.Sort ua)) (tB : HasType D (A :: H) B (.Sort u))
    (hx : Direct D H x A) (ht : Has D H ua A t) (q : Conv D H A x t) : HasType D H (.App f t) (B.subst [x]) := by
  obtain ⟨A', dt, a⟩ := ht
  let F := Expr.Lam A B
  let I := Expr.Lam A (.Var 0)
  let E := Expr.App (F.put next) (.App (I.put next) (.Var 0))
  have tF : HasType D H F (.Pi A (.Sort u)) := .direct (.lam tA tB)
  have tI : HasType D H I (.Pi A (A.put next)) := by
    rw [← next_eq]
    exact .direct (.lam tA (.direct (.var (G := A :: H) (i := 0) rfl)))
  have upF {X} := ((Conv.nil tF).put cl (next_puts (X := X))).left
  have upI {X} := ((Conv.nil tI).put cl (next_puts (X := X))).left
  have eA (z) : (inst next (A.put next) 1).subst [z] = A.put next := by
    rw [show (inst next (A.put next) 1).subst [z] = _ from inst_body next (A.put next) z 0]
    have a := inst_shift .Var A 1 0
    rw [show inst .Var _ = _ from put_var _] at a
    have b := inst_shift (push z next) A 1 0
    rw [a] at b
    exact b
  -- the coerced variable, over any type that is equal to `A`
  have co {X} (v : HasType D (X :: H) (.Var 0) (A.put next)) : Direct D (X :: H) (.App (I.put next) (.Var 0)) (A.put next) :=
    eA (.Var 0) ▸ .app upI v
  have sE {X} (v : HasType D (X :: H) (.Var 0) (A.put next)) : HasType D (X :: H) E (.Sort u) := .direct (.app upF (.direct (co v)))
  have var {X} : Direct D (X :: H) (.Var 0) (X.put next) := by
    rw [← next_eq]
    exact .var (G := X :: H) (i := 0) rfl
  have v0 := var (X := A)
  have v0' : HasType D (A' :: H) (.Var 0) (A.put next) := .change var (a.put cl next_puts)
  have back (e : Expr) : (inst next e 1).subst [.Var 0] = e := by
    rw [show (inst next e 1).subst [.Var 0] = _ from inst_body next e (.Var 0) 0, show push (.Var 0) next = .Var from funext fun i => by cases i <;> rfl]
    exact put_var e
  have same : Conv D (A :: H) (.Sort u) B E := by
    have s₁ : Conv D (A :: H) (A.put next) (.Var 0) (.App (I.put next) (.Var 0)) :=
      (Conv.single (.direct (co (.direct v0))) (.direct v0) (.compute (by exact Step.beta (b := .Var 0)))).symm
    have s₂ : Conv D (A :: H) (.Sort u) (.App (F.put next) (.Var 0)) B :=
      .single (.direct (.app upF (.direct v0))) tB (.compute (by have := Step.beta (D := D) (A := A.put next) (b := inst next B 1) (x := .Var 0); rw [back] at this; exact this))
    exact s₂.symm.trans (.single (.direct (.app upF (.direct v0))) (sE (.direct v0)) (.app (.nil upF) s₁))
  have pi : Conv D H (.Sort (ua.max u)) (.Pi A B) (.Pi A' E) :=
    .single (.direct (.pi tA tB)) (.direct (.pi a.left (sE v0'))) (.pi a.symm same)
  have d : Direct D H (.App f t) (E.subst [t]) := .app (hf.to pi).typed (.direct dt)
  have w := wrap dt a
  have eE : E.subst [t] = .App F (.App I t) := by
    rw [subst_put]
    show Expr.App ((F.put next).put _) (.App ((I.put next).put _) ((Expr.Var 0).put _)) = _
    rw [next_back, next_back, show (Expr.Var 0).put (push t .Var) = t from inst_var _ 0]
  rw [eE] at d
  have c₁ : Conv D H (.Sort u) (.App F (.App I t)) (B.subst [.App I t]) :=
    .single (.direct (.app tF (.direct w.1))) (by rw [subst_put]; exact ((Conv.nil tB).put cl (push_puts w.1)).left) (.compute .beta)
  exact .change d (c₁.trans (family cl tA tB w.1 hx (w.2.trans q.symm)))

def Env.size : Env → Nat
  | .top => 0
  | .cons _ _ _ r => r.size + 1

/-- Each type only mentions older variables of the list. -/
def Tele : Ctx → Prop
  | [] => True
  | A :: G => A.looseBvars ≤ G.length ∧ Tele G

instance decideTele : (G : Ctx) → Decidable (Tele G)
  | [] => .isTrue trivial
  | A :: G => have := decideTele G; by unfold Tele; infer_instance

theorem inst_congr {ρ σ : Raw.Env} {n : Nat} (h : ∀ i < n, ρ i = σ i) (e : Expr) (d : Nat) (l : Expr.Scoped (n+d) e) : inst ρ e d = inst σ e d := by
  unfold inst
  induction e generalizing d <;> simp only [Expr.mapVars, Expr.Scoped] at * <;> try rfl
  case Var i =>
    split
    · rfl
    · rw [h _ (by omega)]
  case Pi a b | Lam a b | Sigma a b => rw [a d l.1, b (d+1) l.2]
  case App a b | Refl a b | SRefl a b | MkSquash a b | ElimEmpty a b | ElimSEmpty a b => rw [a d l.1, b d l.2]
  case Pair a b c | Id a b c | SEq a b c | J a b c | ElimSquash a b c => rw [a d l.1, b d l.2.1, c d l.2.2]
  case Fst a | Snd a | Succ a | Squash a | UnsquashEmpty a => rw [a d l]
  case ElimNat a b c e => rw [a d l.1, b d l.2.1, c d l.2.2.1, e d l.2.2.2]

theorem put_congr {ρ σ : Raw.Env} (e : Expr) (h : ∀ i < e.looseBvars, ρ i = σ i) : e.put ρ = e.put σ :=
  inst_congr h e 0 ((Expr.looseBvars_sound ..).mp (Nat.le_refl _))

theorem read_append (s r : Env) (i : Nat) : (s.append r).read i = if i < s.size then s.read i else r.read (i - s.size) := by
  induction s using Env.rec (motive_1 := fun _ => True) generalizing i with
  | mk => trivial
  | top => simp [Env.append, Env.size]
  | cons x n c t _ ih =>
    cases i with
    | zero => simp [Env.append, Env.size, Env.read, push]
    | succ i => simp only [Env.append, Env.size, Env.read, push, ih, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]

theorem put_front (s r : Env) (e : Expr) (l : e.looseBvars ≤ s.size) : e.put (s.append r).read = e.put s.read :=
  put_congr e fun i h => by rw [read_append, if_pos (Nat.lt_of_lt_of_le h l)]

theorem put_back (s r : Env) (e : Expr) : (e.shift s.size 0).put (s.append r).read = e.put r.read := by
  rw [Expr.put, inst_shift]; congr 1; funext i
  rw [read_append, if_neg (by omega), Nat.add_sub_cancel]

theorem Fits.append {K : Ctx} (h : Fits D H K r) (z : r.size = K.length) (t : Tele K) (k : Fits D H G s) : Fits D H (K ++ G) (r.append s) := by
  induction K generalizing r with
  | nil => cases h <;> exact k
  | cons A K ih =>
    cases h with
    | base => cases z
    | cons f g d c l =>
      have z : _ = K.length := Nat.succ.inj z
      have e := put_front _ s A (z ▸ t.1)
      exact .cons (ih f z t.2) g (e ▸ d) (e ▸ c) (e ▸ l)

/-- A target `v`, ready to go in front of the context `G`: its variables are only those of its list. -/
structure Loose (D : Signature) (H K : Ctx) (r : Env) (t : Expr) : Prop where
  fits : Fits D H K r
  size : r.size = K.length
  tele : Tele K
  term : t.looseBvars ≤ K.length

section
variable {K : Ctx} {t Tt T : Expr} {ut : Level} {r : Env}

theorem Loose.good (l : Loose D H K r t) (h : Fits D H G s) (d : Direct D (K ++ G) e T) (dT : HasType D (K ++ G) T (.Sort u)) :
    Good D H (.mk (K ++ G) e T u (r.append s)) := .mk (l.fits.append l.size l.tele h) d dT

theorem Loose.term_eq (l : Loose D H K r t) (s : Env) : t.put (r.append s).read = t.put r.read := put_front _ _ _ (l.size ▸ l.term)
theorem Loose.shift_eq (l : Loose D H K r t) (s : Env) (e : Expr) : (e.shift K.length 0).put (r.append s).read = e.put s.read := l.size ▸ put_back r s e

/-- What a recursor or projection takes, after its last argument was computed. -/
theorem received {A : Expr} (cl : D.Closed) (hf : Fits D H (A :: G) (.cons x n c s)) (rt : Result D H c (.mk K t Tt ut r)) :
    Conv D H (A.put s.read) x.get (t.put r.read) := by
  cases hf with | cons fs good dx ex types =>
  exact ex.trans (cast rt.same (good.has cl) (rt.has cl) types)

theorem received_has {A : Expr} (cl : D.Closed) (hf : Fits D H (A :: G) (.cons x n c s)) (rt : Result D H c v) : Has D H c.u (A.put s.read) v.read := by
  cases hf with | cons _ _ _ _ types => exact (rt.has cl).to types

/-- A recursor or projection with its last argument computed, and one step after that. In the context `K'`, `f'` and `t'` stand for the
same as `f` and `t` in theirs. Only the result `z` needs a type there. -/
theorem graft_app {K' : Ctx} {f f' t' z A B : Expr} {r' : Env} {ua : Level} (cl : D.Closed) (h : Good D H (.mk (A :: G) (fresh f) B u (.cons x n c s)))
    (tf : Has D G (ua.max u) (.Pi A B) f) (tA : HasType D G A (.Sort ua)) (tB : HasType D (A :: G) B (.Sort u))
    (rt : Result D H c (.mk K t Tt ut r)) (fits' : Fits D H K' r') (ef : f'.put r'.read = f.put s.read)
    (et : Conv D H (A.put s.read) (t.put r.read) (t'.put r'.read)) (lt : Has D H ua (A.put s.read) (t'.put r'.read))
    (st : Step D (.App f' t') z) (d : Direct D K' z T) (dT : HasType D K' T (.Sort u)) (out : Conv D H (.Sort u) (T.put r'.read) (B.put (push x.get s.read))) :
    Result D H (.mk (A :: G) (fresh f) B u (.cons x n c s)) (.mk K' z T u r') := by
  have hv : Good D H (.mk K' z T u r') := .mk fits' d dT
  have hd := h.direct cl
  have all : Fits D H (A :: G) (.cons x n c s) := match h with | .mk f _ _ => f
  have q := (received cl all rt).trans et
  have fs := match all with | .cons f _ _ _ _ => f.puts
  have dx := match all with | .cons _ _ d _ _ => d
  have p : Conv D H ((Expr.Pi A B).put s.read) (f.put s.read) (f.put s.read) := (Conv.nil tf.typed).put cl fs
  have hf : Has D H (ua.max u) ((Expr.Pi A B).put s.read) (f.put s.read) := by
    obtain ⟨F, a, b⟩ := tf
    exact ⟨_, (Good.mk (match all with | .cons f _ _ _ _ => f) a b.left).direct cl, b.put cl fs⟩
  have tB' : HasType D (A.put s.read :: H) (inst s.read B 1) (.Sort u) := by
    have := ((Conv.nil tB).put cl ((K1.puts cl).under fs)).left
    rwa [show B.put (lifted s.read) = inst s.read B 1 from one s.read B] at this
  have mid : HasType D H _ ((inst s.read B 1).subst [x.get]) := app_typed cl hf ((Conv.nil tA).put cl fs).left tB' dx lt q
  have e : Edge D H ((inst s.read B 1).subst [x.get]) _ _ := Edge.app p q
  have body : (inst s.read B 1).subst [x.get] = B.put (push x.get s.read) := inst_body s.read B x.get
  rw [body] at mid e
  have first : Conv D H (B.put (push x.get s.read)) ((fresh f).put (push x.get s.read)) (.App (f.put s.read) (t'.put r'.read)) := by
    refine .single (.direct hd) mid ?_
    rw [show (fresh f).put (push x.get s.read) = .App (f.put s.read) x.get from inst_fresh s.read f x.get]; exact e
  have second : Step D (.App (f.put s.read) (t'.put r'.read)) (z.put r'.read) := by rw [← ef]; exact st.put cl _
  exact ⟨hv, rfl, out, first.trans (.single mid (.change (hv.direct cl) out) (.compute second))⟩

theorem put_past {s s' : Env} {k : Nat} (h : ∀ i, s'.read (i + k) = s.read i) (e : Expr) : (e.shift k 0).put s'.read = e.put s.read := by
  rw [Expr.put, inst_shift]; congr 1; funext i; exact h i

/-- An entry of a context where its type is spelled in another way. -/
theorem Fits.other {A A' : Expr} (cl : D.Closed) (h : Fits D H (A :: K) (.cons x n c r)) (f : Fits D H G s) (q : Conv D H (.Sort c.u) (A.put r.read) (A'.put s.read)) :
    Fits D H (A' :: G) (.cons ⟨fun _ => .App (.Lam (A'.put s.read) (.Var 0)) x.get⟩ n c s) := by
  cases h with | cons fs good dx ex types =>
  have w := wrap dx q
  exact .cons f good w.1 (w.2.trans (.single (.change dx q) (.change (good.direct cl) (types.trans q)) (.change q ex))) (types.trans q)

theorem Fits.sort {A : Expr} (h : Fits D H (A :: K) (.cons x n c r)) : HasType D H (A.put r.read) (.Sort c.u) := by
  cases h with | cons _ _ _ _ types => exact types.right

/-- How many parameters two globals start with that are the same. -/
def common : Expr → Expr → Nat
  | .Pi A B, .Pi C E => if A = C then common B E + 1 else 0
  | _, _ => 0

theorem graft_nat {m b z k F Sk : Expr} {uk : Level} (cl : D.Closed) (h : Good D H (.mk G (.ElimNat m b z k) (.App m k) u s))
    (tm : HasType D G m F) (tb : HasType D G b (.App m .Zero)) (tz : HasType D G z (natStep m))
    (hk : Good D H (.mk G k Sk uk s)) (nat : Conv D G (.Sort uk) Sk .Nat) (rt : Result D H (.mk G k Sk uk s) (.mk K t Tt ut r)) (l : Loose D H K r t)
    (d : Direct D (K ++ G) (.ElimNat (m.shift K.length 0) (b.shift K.length 0) (z.shift K.length 0) t) T) (dT : HasType D (K ++ G) T (.Sort u))
    (out : Conv D H (.Sort u) (T.put (r.append s).read) ((Expr.App m k).put s.read)) :
    Result D H (.mk G (.ElimNat m b z k) (.App m k) u s)
      (.mk (K ++ G) (.ElimNat (m.shift K.length 0) (b.shift K.length 0) (z.shift K.length 0) t) T u (r.append s)) := by
  have fs := match h with | .mk f _ _ => f
  refine link cl h (l.good fs d dT) rfl out ?_
  have q := cast rt.same (hk.has cl) (rt.has cl) (nat.put cl fs.puts)
  show Edge D H _ _ (.ElimNat ((m.shift K.length 0).put (r.append s).read) ((b.shift K.length 0).put (r.append s).read) ((z.shift K.length 0).put (r.append s).read) (t.put (r.append s).read))
  rw [l.term_eq, l.shift_eq, l.shift_eq, l.shift_eq]
  have c := (Conv.nil tz).put cl fs.puts
  rw [inst_natStep] at c
  exact .elimNat ((Conv.nil tm).put cl fs.puts) ((Conv.nil tb).put cl fs.puts) c q

/-- `J m b (refl x)` is `b`. -/
theorem path_step {m b k F Sk Tb A y z w Z : Expr} {uk v : Level} (cl : D.Closed) (h : Good D H (.mk G (.J m b k) (.App (.App m z) k) u s))
    (tm : HasType D G m F) (scope : HasType D (.Id (A.shift 1 0) (y.shift 1 0) (.Var 0) :: A :: G) (fresh (fresh m)) (.Sort v))
    (tb : HasType D G b (.App (.App m y) (.Refl A y)))
    (hk : Good D H (.mk G k Sk uk s)) (path : Conv D G (.Sort uk) Sk (.Id A y z)) (rt : Result D H (.mk G k Sk uk s) (.mk K (.Refl Z w) Tt ut r))
    (mid : Conv D H (.Sort u) (.App ((Expr.App m z).put s.read) ((Expr.Refl Z w).put r.read)) ((Expr.App (.App m z) k).put s.read))
    (d : Direct D G b Tb) (dT : HasType D G Tb (.Sort u)) (out : Conv D H (.Sort u) (Tb.put s.read) ((Expr.App (.App m z) k).put s.read)) :
    Result D H (.mk G (.J m b k) (.App (.App m z) k) u s) (.mk G b Tb u s) := by
  have fs := match h with | .mk f _ _ => f
  have q := cast rt.same (hk.has cl) (rt.has cl) (path.put cl fs.puts)
  have hv : Good D H (.mk G b Tb u s) := .mk fs d dT
  have m' : HasType D _ _ (.Sort _) := ((Conv.nil scope).put cl ((K1.puts cl).under ((K1.puts cl).under fs.puts))).left
  rw [inst_freshen, inst_freshen] at m'
  change HasType D (.Id ((Expr.shift _ 1 0).put (lifted s.read)) ((Expr.shift _ 1 0).put (lifted s.read)) (.Var 0) :: _) _ _ at m'
  rw [inst_under, inst_under] at m'
  have b' : HasType D H (b.put s.read) _ := ((Conv.nil tb).put cl fs.puts).left
  have dj : Direct D H (.J (m.put s.read) (b.put s.read) ((Expr.Refl Z w).put r.read)) _ := .j (A := A.put s.read) (x := y.put s.read) (y := z.put s.read) q.right .intro m' b'
  have e : Edge D H (.App (.App (m.put s.read) (z.put s.read)) (k.put s.read)) (.J (m.put s.read) (b.put s.read) (k.put s.read)) (.J (m.put s.read) (b.put s.read) ((Expr.Refl Z w).put r.read)) :=
    .j ((Conv.nil tm).put cl fs.puts) q (.nil b')
  have second : Conv D H ((Expr.App (.App m z) k).put s.read) (.J (m.put s.read) (b.put s.read) ((Expr.Refl Z w).put r.read)) (b.put s.read) :=
    .single (.change dj mid) (.change (hv.direct cl) out) (.compute .j)
  exact ⟨hv, rfl, out, (Conv.single (.direct (h.direct cl)) (.change dj mid) e).trans second⟩

theorem graft_fst {p Sp A B : Expr} {up : Level} (cl : D.Closed) (h : Good D H (.mk G (.Fst p) A u s))
    (hp : Good D H (.mk G p Sp up s)) (pair : Conv D G (.Sort up) Sp (.Sigma A B)) (rt : Result D H (.mk G p Sp up s) (.mk K t Tt ut r))
    (d : Direct D K (.Fst t) T) (dT : HasType D K T (.Sort u)) (out : Conv D H (.Sort u) (T.put r.read) (A.put s.read)) :
    Result D H (.mk G (.Fst p) A u s) (.mk K (.Fst t) T u r) := by
  have fs := match h with | .mk f _ _ => f
  have ft := match rt.good with | .mk f _ _ => f
  exact link cl h (.mk ft d dT) rfl out (.fst (cast rt.same (hp.has cl) (rt.has cl) (pair.put cl fs.puts)))

theorem graft_snd {p Sp A B : Expr} {up : Level} (cl : D.Closed) (h : Good D H (.mk G (.Snd p) (B.subst [.Fst p]) u s))
    (hp : Good D H (.mk G p Sp up s)) (pair : Conv D G (.Sort up) Sp (.Sigma A B)) (rt : Result D H (.mk G p Sp up s) (.mk K t Tt ut r))
    (d : Direct D K (.Snd t) T) (dT : HasType D K T (.Sort u)) (out : Conv D H (.Sort u) (T.put r.read) ((B.subst [.Fst p]).put s.read)) :
    Result D H (.mk G (.Snd p) (B.subst [.Fst p]) u s) (.mk K (.Snd t) T u r) := by
  have fs := match h with | .mk f _ _ => f
  have ft := match rt.good with | .mk f _ _ => f
  refine link cl h (.mk ft d dT) rfl out ?_
  have e := Edge.snd (cast rt.same (hp.has cl) (rt.has cl) (pair.put cl fs.puts))
  show Edge D H ((B.subst [.Fst p]).put s.read) _ _
  rw [inst_subst']; exact e
end

/-! ## Facts that hold wherever a term is used

The machine asks for each of these once, and not each time that it comes by. -/

/-- What there is to know about the call `f a`. -/
structure Call (D : Signature) (G : Ctx) (f a : Expr) where
  (F A B Sa : Expr) (uF ua u : Level)
  typeF : Direct D G f F
  sortF : HasType D G F (.Sort uF)
  pi : Conv D G (.Sort uF) F (.Pi A B)
  typeA : Direct D G a Sa
  sortA : HasType D G Sa (.Sort ua)
  dom : Conv D G (.Sort ua) Sa A
  type : Direct D G (.App f a) (B.subst [a])
  sort : HasType D G (B.subst [a]) (.Sort u)

/-- A function with its domain and range. -/
structure Fn (D : Signature) (G : Ctx) (e : Expr) where
  (A B : Expr) (ua u : Level)
  has : Has D G (ua.max u) (.Pi A B) e
  sortA : HasType D G A (.Sort ua)
  sortB : HasType D (A :: G) B (.Sort u)

/-- One step from `e : A`. -/
structure Red (D : Signature) (G : Ctx) (e A : Expr) (u : Level) where
  (to B : Expr)
  step : Step D e to
  type : Direct D G to B
  sort : HasType D G B (.Sort u)
  same : Conv D G (.Sort u) B A

variable {K : Ctx}

theorem Red.result (cl : D.Closed) (r : Red D G e A u) (h : Good D H (.mk G e A u s)) : Result D H (.mk G e A u s) (.mk G r.to r.B u s) :=
  K1.Machine.step cl h r.step r.type r.sort (r.same.put cl (match h with | .mk f _ _ => f.puts))

theorem Good.sorted (h : Good D H (.mk G e A u s)) : HasType D G A (.Sort u) := match h with | .mk _ _ t => t

theorem Good.fits (h : Good D H (.mk G e A u s)) : Fits D H G s := match h with | .mk f _ _ => f

/-- Only the terms and their types matter for this. -/
theorem Result.of (hv : Good D H v) (l : v.u = c.u) (t : Conv D H (.Sort c.u) v.type c.type) (p : Conv D H c.type c.read v.read) : Result D H c v :=
  ⟨hv, l, t, p⟩

/-- Something that was shown about the term of `c` in another way. -/
theorem read_as {t R : Expr} (cl : D.Closed) (h : Good D H c) (g : Good D H (.mk G t A c.u .top))
    (q : Conv D H (.Sort c.u) (Clo.mk G t A c.u .top).type c.type) (o : Conv D H (.Sort c.u) R c.type) (p : Conv D H R c.read t) :
    Result D H c (.mk G t A c.u .top) :=
  ⟨g, rfl, q, by
    have e : (Clo.mk G t A c.u .top).read = t := put_var t
    have typed : HasType D H (Clo.mk G t A c.u .top).read c.type := .change (g.direct cl) q
    rw [e] at typed ⊢
    exact .single (.direct (h.direct cl)) typed (.change o p)⟩

/-- The cell of an argument that is a variable. -/
def entry {Sa : Expr} {ua : Level} (ha : Good D H (.mk G a Sa ua s)) : Option { r : Nat × Clo // Result D H (.mk G a Sa ua s) r.2 } :=
  match a, ha with
  | .Var i, ha =>
    match g : s.get? i with
    | some (_, n, c) => if l : c.u = ua then some ⟨(n, c), look_up ha g l⟩ else none
    | none => none
  | _, _ => none

/-! ## The same closure -/

theorem thunk_ext {α : Type} {a b : Thunk α} (h : a.get = b.get) : a = b := by
  cases a; cases b; congr 1; funext u; cases u; exact h

instance : DecidableEq (Thunk Expr) := fun a b => withPtrEqDecEq a b fun _ => decidable_of_iff (a.get = b.get) ⟨thunk_ext, congrArg _⟩

mutual
def Clo.dec : (a b : Clo) → Decidable (a = b)
  | .mk G e A u s, .mk G' e' A' u' s' =>
    if h : G = G' ∧ e = e' ∧ A = A' ∧ u = u' then
      match Env.dec s s' with
      | .isTrue k => .isTrue (by rw [h.1, h.2.1, h.2.2.1, h.2.2.2, k])
      | .isFalse k => .isFalse (by intro e; cases e; exact k rfl)
    else .isFalse (by intro e; cases e; exact h ⟨rfl, rfl, rfl, rfl⟩)
def Env.dec : (a b : Env) → Decidable (a = b)
  | .top, .top => .isTrue rfl
  | .top, .cons .. => .isFalse nofun
  | .cons .., .top => .isFalse nofun
  | .cons x n c r, .cons x' n' c' r' =>
    if h : x = x' ∧ n = n' then
      match Clo.dec c c', Env.dec r r' with
      | .isTrue k, .isTrue l => .isTrue (by rw [h.1, h.2, k, l])
      | .isFalse k, _ => .isFalse (by intro e; cases e; exact k rfl)
      | _, .isFalse k => .isFalse (by intro e; cases e; exact k rfl)
    else .isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
end

/-- Whether this is the same closure in memory. Otherwise it goes through both. -/
instance : DecidableEq Clo := fun a b => withPtrEqDecEq a b fun _ => Clo.dec a b

/-- A value that was computed. -/
structure Done (D : Signature) where
  (ctx : Ctx) (from' to : Clo)
  good : Result D ctx from' to

/-! ## Under any variables

What was computed without variables holds under all of them. -/

theorem up_conv {T x y : Expr} (cl : D.Closed) (h : Conv D [] T x y) : Conv D H T x y := by
  have := h.put cl (ρ := .Var) (H := H) fun _ _ h => by simp at h
  rwa [put_var, put_var, put_var] at this

theorem up_typed {x T : Expr} (cl : D.Closed) (h : HasType D [] x T) : HasType D H x T := (up_conv cl (.nil h)).left

theorem up_direct {x T : Expr} (cl : D.Closed) (h : Direct D [] x T) : Direct D H x T := by
  have := (K1.puts cl).direct cl (ρ := .Var) (H := H) (fun _ _ h => by simp at h) h
  rwa [show x.put .Var = x from put_var x, show T.put .Var = T from put_var T] at this

mutual
theorem Fits.up (cl : D.Closed) : ∀ {G : Ctx} {s : Env}, Fits D [] G s → Fits D H G s
  | _, _, .base => .closed
  | _, _, .closed => .closed
  | _, _, .cons f g d e t => .cons (f.up cl) (g.up cl) (up_direct cl d) (up_conv cl e) (up_conv cl t)
theorem Good.up (cl : D.Closed) : ∀ {c : Clo}, Good D [] c → Good D H c
  | _, .mk f d t => .mk (f.up cl) d t
end

theorem Result.up (cl : D.Closed) (r : Result D [] c v) : Result D H c v := ⟨r.good.up cl, r.level, up_conv cl r.type, up_conv cl r.same⟩

/-- A closed term is good without variables too. -/
theorem Good.own (h : Good D H (.mk [] e A u s)) : Good D [] (.mk [] e A u s) := by
  cases h with | mk f d t =>
  cases f <;> exact .mk .closed d t

/-! ## Recursion on numbers

`rec m b z k` moves to a context with a variable for each of the four. So however long a recursion is, its steps are the same term in
the same context. -/

/-- `m: ℕ → Sort v, b: m 0, z: Π n, m n → m (n+1), k: ℕ`, the newest first. -/
def frame (v : Level) : Ctx := [.Nat, natStep (.Var 1), .App (.Var 0) .Zero, .Pi .Nat (.Sort v)]
def natRec : Expr := .ElimNat (.Var 3) (.Var 2) (.Var 1) (.Var 0)

/-- A cell for the argument `a : T`. -/
structure Held (D : Signature) (H : Ctx) (a T : Expr) where
  (x : Thunk Expr) (n : Nat) (c : Clo)
  good : Good D H c
  direct : Direct D H x.get T
  same : Conv D H T x.get c.read
  types : Conv D H (.Sort c.u) c.type T
  own : Conv D H T a x.get

/-- The argument as it is, if its type is written like the one that is wanted, and otherwise `(λ x: T. x)(a)`. -/
def hold {T Sa : Expr} {ua : Level} (cl : D.Closed) (ha : Good D H (.mk G a Sa ua s)) (dom : Conv D G (.Sort ua) Sa T)
    (r : { r : Nat × Clo // Result D H (.mk G a Sa ua s) r.2 }) : Held D H (a.put s.read) (T.put s.read) :=
  have q : Conv D H (.Sort ua) (Sa.put s.read) (T.put s.read) := dom.put cl ha.fits.puts
  have at' := cast r.2.same (ha.has cl) (r.2.has cl) q
  have types : Conv D H (.Sort r.1.2.u) r.1.2.type (T.put s.read) := r.2.level ▸ r.2.type.trans q
  if eq : Sa.put s.read = T.put s.read then
    have d : Direct D H (a.put s.read) (T.put s.read) := eq ▸ ha.direct cl
    ⟨⟨fun _ => a.put s.read⟩, r.1.1, r.1.2, r.2.good, d, at', types, .nil (.direct d)⟩
  else
    have w := wrap (ha.direct cl) q
    ⟨⟨fun _ => .App (.Lam (T.put s.read) (.Var 0)) (a.put s.read)⟩, r.1.1, r.1.2, r.2.good, w.1, w.2.trans at', types, w.2.symm⟩

theorem enter_nat {m b z k : Expr} {v um : Level} (cl : D.Closed) (h : Good D H (.mk G (.ElimNat m b z k) (.App m k) u s))
    (hm : Good D H (.mk G m (.Pi .Nat (.Sort v)) um s)) (nm : Nat) (xb : Held D H (b.put s.read) ((Expr.App m .Zero).put s.read))
    (xz : Held D H (z.put s.read) ((natStep m).put s.read)) (xk : Held D H (k.put s.read) .Nat)
    (d : Direct D (frame v) natRec (.App (.Var 3) (.Var 0))) (dT : HasType D (frame v) (.App (.Var 3) (.Var 0)) (.Sort u))
    (out : Conv D H (.Sort u) (.App (m.put s.read) xk.x.get) (.App (m.put s.read) (k.put s.read))) :
    Result D H (.mk G (.ElimNat m b z k) (.App m k) u s) (.mk (frame v) natRec (.App (.Var 3) (.Var 0)) u
      (.cons xk.x xk.n xk.c (.cons xz.x xz.n xz.c (.cons xb.x xb.n xb.c (.cons ⟨fun _ => m.put s.read⟩ nm (.mk G m (.Pi .Nat (.Sort v)) um s) .top))))) := by
  obtain ⟨zx, zn, zc, zg, zd, zs, zt, zo⟩ := xz
  have dm := hm.direct cl
  have step := inst_natStep s.read m
  have f0 : Fits D H [.Pi .Nat (.Sort v)] (.cons ⟨fun _ => m.put s.read⟩ nm (.mk G m (.Pi .Nat (.Sort v)) um s) .top) :=
    .cons .closed hm dm (.nil (.direct dm)) (.nil (hm.typed cl))
  have eb (x : Expr) (ρ : Raw.Env) : (Expr.App (.Var 0) .Zero).put (push x ρ) = .App x .Zero := by
    simp [Expr.put, inst, Expr.mapVars, push, Expr.shift_zero]
  have ez (x y : Expr) (ρ : Raw.Env) : (natStep (.Var 1)).put (push y (push x ρ)) = natStep x := by
    rw [inst_natStep, Expr.put, inst_var]; rfl
  have f1 : Fits D H [.App (.Var 0) .Zero, .Pi .Nat (.Sort v)] (.cons xb.x xb.n xb.c (.cons ⟨fun _ => m.put s.read⟩ nm (.mk G m (.Pi .Nat (.Sort v)) um s) .top)) :=
    .cons f0 xb.good (by rw [Env.read, eb]; exact xb.direct) (by rw [Env.read, eb]; exact xb.same) (by rw [Env.read, eb]; exact xb.types)
  have f2 : Fits D H [natStep (.Var 1), .App (.Var 0) .Zero, .Pi .Nat (.Sort v)]
      (.cons zx zn zc (.cons xb.x xb.n xb.c (.cons ⟨fun _ => m.put s.read⟩ nm (.mk G m (.Pi .Nat (.Sort v)) um s) .top))) := by
    rw [step] at zd zs zt
    refine .cons f1 zg ?_ ?_ ?_ <;> rw [Env.read, Env.read, ez]
    · exact zd
    · exact zs
    · exact zt
  have f3 := Fits.cons (A := .Nat) (n := xk.n) f2 xk.good (by exact xk.direct) (by exact xk.same) (by exact xk.types)
  refine link cl h (.mk f3 d dT) rfl ?_ ?_
  · show Conv D H (.Sort u) ((Expr.App (.Var 3) (.Var 0)).put _) _
    simpa [Expr.put, inst, Expr.mapVars, Env.read, push, Expr.shift_zero] using out
  · show Edge D H (.App (m.put s.read) (k.put s.read)) (.ElimNat (m.put s.read) (b.put s.read) (z.put s.read) (k.put s.read)) (natRec.put _)
    have oz := zo
    rw [step] at oz
    have e := Edge.elimNat (.nil (.direct dm)) xb.own oz xk.own
    simpa [natRec, Expr.put, inst, Expr.mapVars, Env.read, push, Expr.shift_zero] using e

theorem lit_good : Good D H (.mk [] (.NatLit n) .Nat .zero .top) := .mk .closed .natLit (.direct .nat)

theorem zero_lit : Result D H (.mk G .Zero .Nat .zero s) (.mk [] (.NatLit 0) .Nat .zero .top) :=
  ⟨lit_good, rfl, .nil (.direct .nat), .symm (.single (.direct .natLit) (.direct .zero) .litZero)⟩

theorem next_lit {K : Ctx} {T A : Expr} {v : Level} {t : Env} (cl : D.Closed) (h : Good D H (.mk G e A .zero s)) (q : Conv D G (.Sort .zero) A .Nat)
    (r : Result D H (.mk G e A .zero s) (.mk K (.NatLit n) T v t)) :
    Result D H (.mk G (.Succ e) .Nat .zero s) (.mk [] (.NatLit (n+1)) .Nat .zero .top) := by
  refine ⟨lit_good, rfl, .nil (.direct .nat), ?_⟩
  have fs := match h with | .mk f _ _ => f
  have p : Conv D H .Nat (e.put s.read) (.NatLit n) := cast r.same (h.has cl) (r.has cl) (q.put cl fs.puts)
  show Conv D H .Nat (.Succ (e.put s.read)) (.NatLit (n+1))
  exact (Conv.single (.direct (.succ p.left)) (.direct (.succ p.right)) (.succ p)).trans
    (Conv.single (.direct .natLit) (.direct (.succ p.right)) .litSucc).symm

/-- `n + 1` as a successor. -/
theorem succ_lit {n k : Nat} {A : Expr} (cl : D.Closed) (h : Good D H (.mk G (.NatLit (k+1)) A u s)) (z : u = .zero) :
    Result D H (.mk G (.NatLit (k+1)) A u s) (.mk [.Nat] (.Succ (.Var 0)) .Nat .zero (.cons ⟨fun _ => .NatLit k⟩ n (.mk [] (.NatLit k) .Nat .zero .top) .top)) := by
  have : A = .Nat := by cases h with | mk _ t _ => cases t; rfl
  subst this z
  have nat : Conv D H (.Sort .zero) .Nat .Nat := .nil (.direct .nat)
  have v : Direct D [.Nat] (.Var 0) .Nat := .var (A := .Nat) rfl
  exact link cl h (.mk (.cons .closed (.mk .closed .natLit (.direct .nat)) .natLit (.nil (.direct .natLit)) nat) (.succ (.direct v)) (.direct .nat)) rfl nat .litSucc

/-- A literal needs no context. -/
theorem lit_alone (h : Good D H (.mk G (.NatLit n) A u s)) (z : u = .zero) : Result D H (.mk G (.NatLit n) A u s) (.mk [] (.NatLit n) .Nat .zero .top) := by
  have : A = .Nat := by cases h with | mk _ t _ => cases t; rfl
  subst this z
  exact ⟨lit_good, rfl, .nil (.direct .nat), .nil (.direct .natLit)⟩

/-- A successor of something that has a place. -/
theorem succ_cell {A : Expr} (cl : D.Closed) (h : Good D H (.mk G e A .zero s)) (q : Conv D G (.Sort .zero) A .Nat) (hs : Good D H (.mk G (.Succ e) .Nat .zero s))
    (r : Result D H (.mk G e A .zero s) c) : Result D H (.mk G (.Succ e) .Nat .zero s)
      (.mk [.Nat] (.Succ (.Var 0)) .Nat .zero (.cons ⟨fun _ => .App (.Lam .Nat (.Var 0)) (e.put s.read)⟩ n c .top)) := by
  have fs := match h with | .mk f _ _ => f.puts
  have q := q.put cl fs
  have w := wrap (h.direct cl) q
  have nat : Conv D H (.Sort .zero) .Nat .Nat := .nil (.direct .nat)
  have v : Direct D [.Nat] (.Var 0) .Nat := .var (A := .Nat) rfl
  have l : c.u = .zero := r.level
  have good : Good D H (.mk [.Nat] (.Succ (.Var 0)) .Nat .zero (.cons ⟨fun _ => .App (.Lam .Nat (.Var 0)) (e.put s.read)⟩ n c .top)) :=
    .mk (.cons .closed r.good w.1 (w.2.trans (cast r.same (h.has cl) (r.has cl) q)) (l ▸ r.type.trans q)) (.succ (.direct v)) (.direct .nat)
  refine link cl hs good rfl nat ?_
  have edge := Edge.succ w.2.symm
  have v0 : inst (Env.read (.cons ⟨fun _ => .App (.Lam .Nat (.Var 0)) (e.put s.read)⟩ n c .top)) (.Var 0) = .App (.Lam .Nat (.Var 0)) (e.put s.read) := inst_var _ 0
  show Edge D H .Nat (.Succ (e.put s.read)) (.Succ (inst (Env.read (.cons ⟨fun _ => .App (.Lam .Nat (.Var 0)) (e.put s.read)⟩ n c .top)) (.Var 0)))
  rw [v0]
  exact edge

abbrev plusM : Expr := .Lam .Nat .Nat
abbrev plusZ : Expr := .Lam .Nat (.Lam .Nat (.Succ (.Var 0)))

/-- `k + b` where addition is written out. -/
theorem plus {b k T : Expr} (t : Direct D H (.ElimNat plusM b plusZ k) T) {n j : Nat} (hb : Conv D H .Nat b (.NatLit j)) (hk : Conv D H .Nat k (.NatLit n)) :
    Conv D H .Nat (.ElimNat plusM b plusZ k) (.NatLit (n + j)) := by
  cases t with | elimNat tm tb tz _ =>
  have nat {H'} : HasType D H' .Nat (.Sort .zero) := .direct .nat
  have m : HasType D H plusM (.Pi .Nat (.Sort .zero)) := .direct (.lam nat nat)
  have at' {x} (hx : HasType D H x .Nat) : HasType D H (.ElimNat plusM b plusZ x) .Nat :=
    .change (.elimNat tm tb tz hx) (.single (.direct (.app m hx)) nat (.compute .beta))
  have lit (n) : HasType D H (.NatLit n) .Nat := .direct .natLit
  have same : Conv D H .Nat (.ElimNat plusM b plusZ k) (.ElimNat plusM b plusZ (.NatLit n)) := by
    have e := Edge.elimNat (.nil m) (.nil tb) (.nil tz) hk
    exact .single (at' hk.left) (at' hk.right) (.change (.single (.direct (.app m hk.left)) nat (.compute .beta)) (.single (.direct (.elimNat tm tb tz hk.left))
      (.change (.elimNat tm tb tz hk.right) (.symm (.single (.direct (.app m hk.left)) (.direct (.app m hk.right)) (.app (.nil m) hk)))) e))
  refine same.trans ?_
  clear same hk
  induction n with
  | zero => rw [Nat.zero_add]; exact (Conv.single (at' (lit 0)) hb.left (.compute .litZero)).trans hb
  | succ n ih =>
    have succ {H'} : HasType D (.Nat :: H') (.Succ (.Var 0)) .Nat := .direct (.succ (.direct (.var (A := .Nat) rfl)))
    have z : HasType D H plusZ (.Pi .Nat (.Pi .Nat .Nat)) := .direct (.lam nat (.direct (.lam nat succ)))
    have one : HasType D H (.App plusZ (.NatLit n)) (.Pi .Nat .Nat) := .direct (.app z (lit n))
    have two : HasType D H (.Lam .Nat (.Succ (.Var 0))) (.Pi .Nat .Nat) := .direct (.lam nat succ)
    have r := at' (lit n)
    have a : Conv D H .Nat (.ElimNat plusM b plusZ (.NatLit (n+1))) (.App (.App plusZ (.NatLit n)) (.ElimNat plusM b plusZ (.NatLit n))) :=
      .single (at' (lit _)) (.direct (.app one r)) (.compute .litSucc)
    have c : Conv D H .Nat (.App (.App plusZ (.NatLit n)) (.ElimNat plusM b plusZ (.NatLit n))) (.App (.Lam .Nat (.Succ (.Var 0))) (.ElimNat plusM b plusZ (.NatLit n))) :=
      .single (.direct (.app one r)) (.direct (.app two r)) (.app (.single one two (.compute .beta)) (.nil r))
    have d : Conv D H .Nat (.App (.Lam .Nat (.Succ (.Var 0))) (.ElimNat plusM b plusZ (.NatLit n))) (.Succ (.ElimNat plusM b plusZ (.NatLit n))) := by
      refine .single (.direct (.app two r)) (.direct (.succ r)) (.compute ?_)
      have := Step.beta (D := D) (A := .Nat) (b := .Succ (.Var 0)) (x := .ElimNat plusM b plusZ (.NatLit n))
      rwa [show (Expr.Succ (.Var 0)).subst [.ElimNat plusM b plusZ (.NatLit n)] = .Succ (.ElimNat plusM b plusZ (.NatLit n)) by
        simp [Expr.subst, Expr.replace, Expr.mapVars, Expr.shift_zero]] at this
    rw [Nat.add_right_comm]
    exact a.trans (c.trans (d.trans ((Conv.single (.direct (.succ ih.left)) (.direct (.succ ih.right)) (.succ ih)).trans
      (Conv.single (lit _) (.direct (.succ (lit _))) .litSucc).symm)))

/-- Data that was computed to the end. -/
structure Full (D : Signature) where
  (ctx : Ctx) (from' : Clo) (to : Expr)
  good : Conv D ctx from'.type from'.read to

end K1.Machine
