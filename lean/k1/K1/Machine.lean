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

/-- A recursor or projection with its last argument computed. -/
theorem graft_app {f A B : Expr} (cl : D.Closed) (h : Good D H (.mk (A :: G) (fresh f) B u (.cons x n c s))) (tf : HasType D G f (.Pi A B))
    (rt : Result D H c (.mk K t Tt ut r)) (l : Loose D H K r t)
    (d : Direct D (K ++ G) (.App (f.shift K.length 0) t) T) (dT : HasType D (K ++ G) T (.Sort u))
    (out : Conv D H (.Sort u) (T.put (r.append s).read) (B.put (push x.get s.read))) :
    Result D H (.mk (A :: G) (fresh f) B u (.cons x n c s)) (.mk (K ++ G) (.App (f.shift K.length 0) t) T u (r.append s)) := by
  have h' := h
  cases h with | mk fits _ _ =>
  cases fits with | cons fs good dx ex types =>
  refine link cl h' (l.good fs d dT) rfl out ?_
  have q := ex.trans (cast rt.same (good.has cl) (rt.has cl) types)
  have p : Conv D H ((Expr.Pi A B).put s.read) (f.put s.read) (f.put s.read) := (Conv.nil tf).put cl fs.puts
  have e := Edge.app p q
  show Edge D H (B.put (push x.get s.read)) ((fresh f).put (push x.get s.read)) (.App ((f.shift K.length 0).put (r.append s).read) (t.put (r.append s).read))
  rw [l.term_eq, l.shift_eq, Expr.put, Expr.put, inst_fresh, ← inst_body]
  exact e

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

theorem graft_path {m b k F Sk A y z : Expr} {uk : Level} (cl : D.Closed) (h : Good D H (.mk G (.J m b k) (.App (.App m z) k) u s))
    (tm : HasType D G m F) (tb : HasType D G b (.App (.App m y) (.Refl A y)))
    (hk : Good D H (.mk G k Sk uk s)) (path : Conv D G (.Sort uk) Sk (.Id A y z)) (rt : Result D H (.mk G k Sk uk s) (.mk K t Tt ut r)) (l : Loose D H K r t)
    (d : Direct D (K ++ G) (.J (m.shift K.length 0) (b.shift K.length 0) t) T) (dT : HasType D (K ++ G) T (.Sort u))
    (out : Conv D H (.Sort u) (T.put (r.append s).read) ((Expr.App (.App m z) k).put s.read)) :
    Result D H (.mk G (.J m b k) (.App (.App m z) k) u s) (.mk (K ++ G) (.J (m.shift K.length 0) (b.shift K.length 0) t) T u (r.append s)) := by
  have fs := match h with | .mk f _ _ => f
  refine link cl h (l.good fs d dT) rfl out ?_
  have q := cast rt.same (hk.has cl) (rt.has cl) (path.put cl fs.puts)
  show Edge D H _ _ (.J ((m.shift K.length 0).put (r.append s).read) ((b.shift K.length 0).put (r.append s).read) (t.put (r.append s).read))
  rw [l.term_eq, l.shift_eq, l.shift_eq]
  exact .j ((Conv.nil tm).put cl fs.puts) q ((Conv.nil tb).put cl fs.puts)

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

/-- `Raw.inst`, without entering terms that have none of the variables. -/
def instOpen (ρ : Raw.Env) (e : Expr) (d := 0) : Expr :=
  e.mapOpen (fun c i => if i < c then .Var i else (ρ (i-c)).shift c 0) d

@[csimp] theorem inst_eq : @Raw.inst = @instOpen := by
  funext ρ e d
  exact (Expr.mapOpen_eq (by intros; simp [*]) e d).symm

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
  type : HasType D G e (.Pi A B)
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
  good : Good D ctx from' → Result D ctx from' to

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

/-- `n + 1` as a successor. -/
theorem succ_lit {n k : Nat} {A : Expr} (cl : D.Closed) (h : Good D H (.mk G (.NatLit (k+1)) A u s)) (z : u = .zero) :
    Result D H (.mk G (.NatLit (k+1)) A u s) (.mk [.Nat] (.Succ (.Var 0)) .Nat .zero (.cons ⟨fun _ => .NatLit k⟩ n (.mk [] (.NatLit k) .Nat .zero .top) .top)) := by
  have : A = .Nat := by cases h with | mk _ t _ => cases t; rfl
  subst this z
  have nat : Conv D H (.Sort .zero) .Nat .Nat := .nil (.direct .nat)
  have v : Direct D [.Nat] (.Var 0) .Nat := .var (A := .Nat) rfl
  exact link cl h (.mk (.cons .closed (.mk .closed .natLit (.direct .nat)) .natLit (.nil (.direct .natLit)) nat) (.succ (.direct v)) (.direct .nat)) rfl nat .litSucc

/-- Data that was computed to the end. -/
structure Full (D : Signature) where
  (ctx : Ctx) (from' : Clo) (to : Expr)
  good : Good D ctx from' → Conv D ctx from'.type from'.read to

end K1.Machine
