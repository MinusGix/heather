import K1.Declare
import K1.Model

/-! Telescopes in the set model: Π, λ and tuples over several arguments, and the values of
the terms that `Declare.lean` builds. Arguments are outermost first. -/

namespace K1.Model
open ZFSet Nominal
noncomputable section

abbrev Tel := List (Env → V)

def pushes : List V → Env → Env
  | [], ρ => ρ
  | a :: as, ρ => pushes as (push a ρ)

/-- Arguments for a telescope. -/
inductive Fit : Tel → Env → List V → Prop
  | nil {ρ : Env} : Fit [] ρ []
  | cons {t : Env → V} {ts : Tel} {ρ : Env} {a : V} {as : List V} :
      a ∈' t ρ → Fit ts (push a ρ) as → Fit (t :: ts) ρ (a :: as)

def piT : Tel → Env → (List V → V) → V
  | [], _, k => k []
  | t :: ts, ρ, k => piSet (t ρ) fun x => piT ts (push x ρ) fun as => k (x :: as)

def lamT : Tel → Env → (List V → V) → V
  | [], _, h => h []
  | t :: ts, ρ, h => lamSet (t ρ) fun x => lamT ts (push x ρ) fun as => h (x :: as)

def appSets (f : V) (as : List V) : V := as.foldl appSet f

def tup (as : List V) : V := as.foldr pairSet unitVal

def untup : Nat → V → List V
  | 0, _ => []
  | n+1, x => fstSet x :: untup n (sndSet x)

def tupSet : Tel → Env → V
  | [], _ => unitSet
  | t :: ts, ρ => sigmaSet (t ρ) fun x => tupSet ts (push x ρ)

/-- Two telescopes that ask for the same arguments. -/
inductive Same : Tel → Env → Tel → Env → Prop
  | nil {ρ ρ' : Env} : Same [] ρ [] ρ'
  | cons {t t' : Env → V} {ts ts' : Tel} {ρ ρ' : Env} :
      t ρ = t' ρ' → (∀ x, x ∈' t ρ → Same ts (push x ρ) ts' (push x ρ')) →
      Same (t :: ts) ρ (t' :: ts') ρ'

def Small (l : Nat) : Tel → Env → Prop
  | [], _ => True
  | t :: ts, ρ => t ρ ∈' ULevel l ∧ ∀ x, x ∈' t ρ → Small l ts (push x ρ)

variable {S T T' : Tel} {ρ ρ' : Env} {as bs : List V} {x : V} {f g h k k' : List V → V}

theorem pushes_at (as : List V) (ρ : Env) (i : Nat) :
    pushes as ρ i = if h : i < as.length then as[as.length - 1 - i] else ρ (i - as.length) := by
  induction as generalizing ρ with
  | nil => rfl
  | cons a as ih =>
    rw [pushes, ih]
    by_cases lt : i < as.length
    · rw [dif_pos lt, dif_pos (by simp only [List.length_cons]; omega)]
      have e : (a :: as).length - 1 - i = (as.length - 1 - i) + 1 := by
        simp only [List.length_cons]; omega
      simp only [e, List.getElem_cons_succ]
    · rw [dif_neg lt]
      by_cases eq : i = as.length
      · subst eq; simp [push]
      · rw [dif_neg (by simp only [List.length_cons]; omega)]
        obtain ⟨j, rfl⟩ : ∃ j, i = as.length + (j + 1) := ⟨i - as.length - 1, by omega⟩
        rw [Nat.add_sub_cancel_left, push]
        exact congrArg ρ (by simp only [List.length_cons]; omega)

theorem pushes_append (as bs : List V) (ρ : Env) :
    pushes (as ++ bs) ρ = pushes bs (pushes as ρ) := by
  induction as generalizing ρ with
  | nil => rfl
  | cons a as ih => exact ih _

theorem drop_pushes (as : List V) (ρ : Env) : drop as.length (pushes as ρ) = ρ := by
  funext i
  rw [drop, pushes_at, dif_neg (by omega), Nat.add_sub_cancel]

theorem Fit.length (h : Fit T ρ as) : as.length = T.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Fit.append (fit : Fit S ρ as) (fit' : Fit T (pushes as ρ) bs) :
    Fit (S ++ T) ρ (as ++ bs) := by
  induction fit with
  | nil => exact fit'
  | cons ha _ ih => exact .cons ha (ih fit')

theorem Fit.split (h : Fit (S ++ T) ρ as) :
    ∃ bs cs, as = bs ++ cs ∧ Fit S ρ bs ∧ Fit T (pushes bs ρ) cs := by
  induction S generalizing ρ as with
  | nil => exact ⟨[], as, rfl, .nil, h⟩
  | cons s S ih => cases h with
    | cons ha h =>
      obtain ⟨bs, cs, rfl, fit, fit'⟩ := ih h
      exact ⟨_ :: bs, cs, rfl, .cons ha fit, fit'⟩

theorem lamT_mem (hk : ∀ as, Fit T ρ as → h as ∈' k as) : lamT T ρ h ∈' piT T ρ k := by
  induction T generalizing ρ h k with
  | nil => exact hk [] .nil
  | cons t T ih => exact lamSet_mem_piSet fun a ha => ih fun as fit => hk (a :: as) (.cons ha fit)

theorem lamT_beta (fit : Fit T ρ as) : appSets (lamT T ρ h) as = h as := by
  induction fit generalizing h with
  | nil => rfl
  | cons ha _ ih =>
    refine (congrArg (appSets · _) (appSet_lamSet ha)).trans ih

theorem piT_app {f : V} (hf : f ∈' piT T ρ k) (fit : Fit T ρ as) : appSets f as ∈' k as := by
  induction fit generalizing k f with
  | nil => exact hf
  | @cons t ts ρ _ _ ha _ ih =>
    exact ih (appSet_mem (B := fun x => piT ts (push x ρ) fun as => k (x :: as)) hf ha)

theorem piT_eta {f : V} (hf : f ∈' piT T ρ k) : lamT T ρ (appSets f) = f := by
  induction T generalizing ρ k f with
  | nil => rfl
  | cons t T ih =>
    obtain ⟨g, hg, rfl⟩ := mem_piSet.mp hf
    refine lamSet_congr rfl fun a ha => ?_
    refine (congrArg (lamT T (push a ρ)) (funext fun as => ?_)).trans (ih (hg a ha))
    exact congrArg (appSets · as) (appSet_lamSet ha)

theorem piT_ext {f g : V} (hf : f ∈' piT T ρ k) (hg : g ∈' piT T ρ k')
    (h : ∀ as, Fit T ρ as → appSets f as = appSets g as) : f = g := by
  induction T generalizing ρ k k' f g with
  | nil => exact h [] .nil
  | cons t T ih =>
    obtain ⟨f', hf', rfl⟩ := mem_piSet.mp hf
    obtain ⟨g', hg', rfl⟩ := mem_piSet.mp hg
    refine lamSet_congr rfl fun a ha => ih (hf' a ha) (hg' a ha) fun as fit => ?_
    simpa only [appSets, List.foldl_cons, appSet_lamSet ha] using h (a :: as) (.cons ha fit)

theorem Same.refl : (T : Tel) → (ρ : Env) → Same T ρ T ρ
  | [], _ => .nil
  | _ :: T, _ => .cons rfl fun _ _ => .refl T _

theorem Same.symm (s : Same T ρ T' ρ') : Same T' ρ' T ρ := by
  induction s with
  | nil => exact .nil
  | cons e _ ih => exact .cons e.symm fun x hx => ih x (e ▸ hx)

theorem Same.trans {T'' : Tel} {ρ'' : Env} (s : Same T ρ T' ρ') (s' : Same T' ρ' T'' ρ'') :
    Same T ρ T'' ρ'' := by
  induction s generalizing T'' ρ'' with
  | nil => cases s'; exact .nil
  | cons e _ ih => cases s' with
    | cons e' s' => exact .cons (e.trans e') fun x hx => ih x hx (s' x (e ▸ hx))

theorem Same.fit (s : Same T ρ T' ρ') (fit : Fit T ρ as) : Fit T' ρ' as := by
  induction fit generalizing T' ρ' with
  | nil => cases s; exact .nil
  | cons ha _ ih => cases s with
    | cons e s => exact .cons (e ▸ ha) (ih (s _ ha))

theorem Same.lamT (s : Same T ρ T' ρ') (h : ∀ as, Fit T ρ as → f as = g as) :
    lamT T ρ f = lamT T' ρ' g := by
  induction s generalizing f g with
  | nil => exact h [] .nil
  | cons e _ ih => exact lamSet_congr e fun a ha => ih a ha fun as fit => h (a :: as) (.cons ha fit)

theorem Same.piT (s : Same T ρ T' ρ') (h : ∀ as, Fit T ρ as → f as = g as) :
    piT T ρ f = piT T' ρ' g := by
  induction s generalizing f g with
  | nil => exact h [] .nil
  | cons e _ ih => exact piSet_congr e fun a ha => ih a ha fun as fit => h (a :: as) (.cons ha fit)

theorem small_same {l : Nat} (s : Same T ρ T' ρ') (h : Small l T ρ) : Small l T' ρ' := by
  induction s with
  | nil => trivial
  | cons e _ ih => exact ⟨e ▸ h.1, fun x hx => ih x (e ▸ hx) (h.2 x (e ▸ hx))⟩

theorem Same.tupSet (s : Same T ρ T' ρ') : tupSet T ρ = tupSet T' ρ' := by
  induction s with
  | nil => rfl
  | cons e _ ih => exact sigmaSet_congr e ih

/-- A function of several arguments knows its domains. -/
theorem lamT_domain (len : T.length = T'.length) (e : lamT T ρ f = lamT T' ρ' g) :
    Same T ρ T' ρ' ∧ ∀ as, Fit T ρ as → f as = g as := by
  induction T generalizing T' ρ ρ' f g with
  | nil =>
    cases T' with
    | cons => cases len
    | nil => exact ⟨.nil, fun _ fit => by cases fit; exact e⟩
  | cons t T ih => cases T' with
    | nil => cases len
    | cons t' T' =>
      have mem {A : V} {g : V → V} : lamSet A g ∈' piSet A fun x => ZFSet.singleton (g x) :=
        lamSet_mem_piSet fun _ _ => mem_singleton.mpr rfl
      have dom : t ρ = t' ρ' := piSet_domain mem ((congrArg (· ∈' _) e).mpr mem)
      have rest x (hx : x ∈' t ρ) := ih (Nat.succ.inj len) (by
        have := congrArg (appSet · x) e
        simpa only [Model.lamT, appSet_lamSet hx, appSet_lamSet (dom ▸ hx)] using this)
      refine ⟨.cons dom fun x hx => (rest x hx).1, fun as fit => ?_⟩
      cases fit with
      | cons ha fit => exact (rest _ ha).2 _ fit

theorem untup_tup (as : List V) : untup as.length (tup as) = as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    show fstSet (pairSet a (tup as)) :: untup _ (sndSet (pairSet a (tup as))) = _
    rw [fstSet_pairSet, sndSet_pairSet, ih]

theorem tup_inj (len : as.length = bs.length) (e : tup as = tup bs) : as = bs := by
  rw [← untup_tup as, ← untup_tup bs, e, len]

theorem mem_tupSet : x ∈' tupSet T ρ ↔ ∃ as, Fit T ρ as ∧ x = tup as := by
  induction T generalizing ρ x with
  | nil => exact mem_unitSet.trans ⟨fun e => ⟨[], .nil, e⟩, fun ⟨_, fit, e⟩ => by cases fit; exact e⟩
  | cons t T ih =>
    refine mem_sigmaSet.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ?_, fun ⟨as, fit, e⟩ => ?_⟩
    · obtain ⟨as, fit, rfl⟩ := ih.mp hb
      exact ⟨a :: as, .cons ha fit, e⟩
    · cases fit with
      | @cons _ _ _ a as ha fit => exact ⟨a, ha, tup as, ih.mpr ⟨as, fit, rfl⟩, e⟩

theorem tupSet_small {l : Nat} (hl : l ≤ 3) (s : Small l T ρ) : tupSet T ρ ∈' ULevel l := by
  induction T generalizing ρ with
  | nil => exact unitSet_mem_ULevel hl
  | cons t T ih => exact sigmaSet_mem_ULevel hl s.1 fun x hx => ih (s.2 x hx)

/-! ## The values of the generated terms -/

variable {ν : Nat → Nat} {γ : Globals}

def sem (ν : Nat → Nat) (γ : Globals) (ts : List Expr) : Tel := ts.map fun t ρ => eval ν γ ρ t

theorem eval_pis (ts : List Expr) (e : Expr) (ρ : Env) :
    eval ν γ ρ (pis ts e) = piT (sem ν γ ts) ρ fun as => eval ν γ (pushes as ρ) e := by
  induction ts generalizing ρ with
  | nil => rfl
  | cons t ts ih => exact congrArg (piSet _) (funext fun x => ih (push x ρ))

theorem eval_lams (ts : List Expr) (e : Expr) (ρ : Env) :
    eval ν γ ρ (lams ts e) = lamT (sem ν γ ts) ρ fun as => eval ν γ (pushes as ρ) e := by
  induction ts generalizing ρ with
  | nil => rfl
  | cons t ts ih => exact congrArg (lamSet _) (funext fun x => ih (push x ρ))

theorem eval_apps (f : Expr) (as : List Expr) (ρ : Env) :
    eval ν γ ρ (apps f as) = appSets (eval ν γ ρ f) (as.map (eval ν γ ρ)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.App f a)

theorem appSets_append (f : V) (as bs : List V) :
    appSets f (as ++ bs) = appSets (appSets f as) bs := List.foldl_append

theorem eval_slots {n : Nat} (len : as.length = n) (start k : Nat) (h : start + k ≤ n) (ρ : Env) :
    (slots n start k).map (eval ν γ (pushes as ρ)) = (as.drop start).take k := by
  subst len
  apply List.ext_getElem
  · simp [slots]; omega
  · intro i h₁ h₂
    simp only [slots, List.length_map, List.length_range] at h₁
    simp only [slots, List.getElem_map, List.getElem_range, eval, List.getElem_take, List.getElem_drop]
    rw [pushes_at, dif_pos (by omega)]
    congr 1; omega

theorem push_shift {n c : Nat} {r s : Env} (h : ∀ i, s i = r (if i < c then i else i+n)) (a : V)
    (i : Nat) : push a s i = push a r (if i < c+1 then i else i+n) := by
  cases i with
  | zero => simp [push]
  | succ i =>
    simp only [push, h, Nat.succ_lt_succ_iff]
    split
    · rfl
    · rw [Nat.succ_add]

theorem eval_shift {n c : Nat} {r s : Env} (h : ∀ i, s i = r (if i < c then i else i+n)) (e : Expr) :
    eval ν γ r (e.shift n c) = eval ν γ s e := by
  apply map_eval _ (fun c r s => ∀ i, s i = r (if i < c then i else i+n)) _ _ _ _ _ _ h
  · intro c r s h i
    rw [h]; split <;> rfl
  · exact fun c r s h a => push_shift h a

theorem shift_pushes (as bs : List V) (ρ : Env) (i : Nat) :
    pushes bs ρ i = pushes bs (pushes as ρ) (if i < bs.length then i else i + as.length) := by
  by_cases h : i < bs.length
  · simp only [if_pos h, pushes_at, dif_pos h]
  · rw [if_neg h, pushes_at, dif_neg h, pushes_at _ (pushes as ρ), dif_neg (by omega), pushes_at,
      dif_neg (by omega)]
    exact congrArg ρ (by omega)

/-- Leave out the values `as`, which the term doesn't use. -/
theorem eval_shift' {n c : Nat} (hn : as.length = n) (hc : bs.length = c) (ρ : Env) (e : Expr) :
    eval ν γ (pushes bs (pushes as ρ)) (e.shift n c) = eval ν γ (pushes bs ρ) e :=
  eval_shift (by subst hn hc; exact shift_pushes as bs ρ) e

theorem shiftTele_same {n c : Nat} {r s : Env} (h : ∀ i, s i = r (if i < c then i else i+n))
    (ts : List Expr) : Same (sem ν γ (shiftTele n c ts)) r (sem ν γ ts) s := by
  induction ts generalizing c r s with
  | nil => exact .nil
  | cons t ts ih => exact .cons (eval_shift h t) fun x _ => ih (push_shift h x)

/-- `s` has the values of `args` in place of the variables that `replace` removes. -/
def Replaced (ν : Nat → Nat) (γ : Globals) (args : List Expr) (up c : Nat) (r s : Env) : Prop :=
  ∀ i, s i = if i < c then r i else if h : i - c < args.length then
    eval ν γ (drop c r) (args[args.length - 1 - (i - c)]'(by omega)) else r (i - args.length + up)

theorem Replaced.push {args : List Expr} {up c : Nat} {r s : Env}
    (h : Replaced ν γ args up c r s) (a : V) :
    Replaced ν γ args up (c+1) (push a r) (push a s) := by
  intro i
  cases i with
  | zero => simp [Model.push]
  | succ i =>
    simp only [Model.push, h i, Nat.succ_lt_succ_iff, Nat.succ_sub_succ]
    split
    · rfl
    split
    · rfl
    rw [show i + 1 - args.length + up = (i - args.length + up) + 1 by omega]

theorem eval_replace {args : List Expr} {up c : Nat} {r s : Env}
    (h : Replaced ν γ args up c r s) (e : Expr) :
    eval ν γ r (e.replace args up c) = eval ν γ s e := by
  apply map_eval _ (Replaced ν γ args up) _ _ _ _ _ _ h
  · intro c r s h i
    rw [h]
    split
    · rfl
    split
    · exact shift_eval ..
    · rfl
  · exact fun c r s h a => h.push a

theorem replaced_pushes (args : List Expr) (up : Nat) (bs : List V) (ρ : Env) :
    Replaced ν γ args up bs.length (pushes bs ρ)
      (pushes bs (pushes (args.map (eval ν γ ρ)) (drop up ρ))) := by
  intro i
  by_cases h : i < bs.length
  · simp only [if_pos h, pushes_at, dif_pos h]
  · rw [if_neg h, pushes_at, dif_neg h, pushes_at, drop_pushes]
    by_cases h' : i - bs.length < args.length
    · rw [dif_pos (by simpa using h'), dif_pos h']
      simp
    · rw [dif_neg (by simpa using h'), dif_neg h', pushes_at, dif_neg (by omega), drop]
      exact congrArg ρ (by rw [List.length_map]; omega)

theorem replaceTele_same {args : List Expr} {c : Nat} {r s : Env}
    (h : Replaced ν γ args 0 c r s) (ts : List Expr) :
    Same (sem ν γ (replaceTele args c ts)) r (sem ν γ ts) s := by
  induction ts generalizing c r s with
  | nil => exact .nil
  | cons t ts ih => exact .cons (eval_replace h t) fun x _ => ih (h.push x)

/-- Telescopes whose entries don't use one another. -/
theorem stack_same (ts : List Expr) (as : List V) (ρ ρ' : Env) :
    Same (sem ν γ (stack as.length ts)) (pushes as ρ)
      (ts.map fun t _ => eval ν γ ρ t) ρ' := by
  induction ts generalizing as ρ' with
  | nil => exact .nil
  | cons t ts ih =>
    refine .cons ((shift_eval ..).trans (by rw [drop_pushes])) fun x _ => ?_
    have := ih (as ++ [x]) (push x ρ')
    rwa [pushes_append, List.length_append] at this

/-! ## The arguments of a typed application -/

theorem Fits.args {u : Limits} {f : Expr} {args : List Expr} {ρ : Env} (h : Fits u ν γ ρ (apps f args)) :
    Fits u ν γ ρ f ∧ ∀ a ∈ args, Fits u ν γ ρ a := by
  induction args generalizing f with
  | nil => exact ⟨h, nofun⟩
  | cons a as ih =>
    have := ih (f := .App f a) h
    exact ⟨this.1.1, fun b hb => (List.mem_cons.mp hb).elim (· ▸ this.1.2.1) (this.2 b)⟩

/-- They are in the domains of the function's own type, whatever type the term
was given on the way. -/
theorem Fits.fit {u : Limits} {f : Expr} {args : List Expr} {ρ : Env} (h : Fits u ν γ ρ (apps f args))
    (hf : eval ν γ ρ f ∈' piT T ρ' k) (len : args.length = T.length) :
    Fit T ρ' (args.map (eval ν γ ρ)) := by
  induction args generalizing f T ρ' k with
  | nil => cases T with | nil => exact .nil | cons => cases len
  | cons a as ih => cases T with
    | nil => cases len
    | cons t T =>
      obtain ⟨_, _, A, B, hf', ha⟩ := (Fits.args (f := .App f a) h).1
      have ha := piSet_domain hf hf' ▸ ha
      exact .cons ha (ih (f := .App f a) h (k := fun bs => k (eval ν γ ρ a :: bs))
        (appSet_mem (B := fun x => piT T (push x ρ') fun as => k (x :: as)) hf ha)
        (Nat.succ.inj len))

end
end K1.Model
