import K1.Structures

/-! Coinductive records. The observations of a record at one index are a function of the
field number: a plain field has its value, and a recursive field has the shape of its
children, as in `Family.lean`. A child is at a field number with arguments. -/

namespace K1.Model
open ZFSet Nominal Classical
noncomputable section

variable {ν : Nat → Nat} {D : Signature} {g δ : Globals} {ρ : Env} {base k i j n U : Nat}
  {us ls : List Level} {v : Level} {e d : CoIndDecl} {ps as is Gs : List V} {S x w z : V}
  {f : FieldDecl} {ts js : List Expr}

/-! ## The sets -/

section
variable (ν : Nat → Nat) (g : Globals) (e : CoIndDecl) (ps : List V)

def coEnv (is : List V) : Env := pushes is (pushes ps baseEnv)

def coIdx : Tel := sem ν g (e.indices.map Prod.fst)

def fieldAt (n : V) : Option FieldDecl := e.fields[toNatSet n]?.map Prod.fst

/-- What there is to see at index `z`. -/
def obs (z : V) : V := piSet natSet fun n => match fieldAt e n with
  | some (.Plain t) => eval ν g (coEnv ps (untup e.indices.length z)) t
  | some (.Rec _ ts js) => ZFSet.singleton (shape ν g ts js (coEnv ps (untup e.indices.length z)))
  | none => unitSet

def places (z : V) : V := sigmaSet natSet fun n => match fieldAt e n with
  | some (.Rec _ ts _) => tupSet (sem ν g ts) (coEnv ps (untup e.indices.length z))
  | _ => emptySet

def child (z b : V) : V := match fieldAt e (fstSet b) with
  | some (.Rec _ ts js) => tup (js.map (eval ν g
      (pushes (untup ts.length (sndSet b)) (coEnv ps (untup e.indices.length z)))))
  | _ => emptySet

def records (is : List V) : V := recordSet (obs ν g e ps) (places ν g e ps) (child ν g e ps) (tup is)

/-- The type of a field, with `X` for the family. -/
def fieldSet (X : List V → V) (ρ : Env) : FieldDecl → V
  | .Plain t => eval ν g ρ t
  | .Rec _ ts js => piT (sem ν g ts) ρ fun ds => X (js.map (eval ν g (pushes ds ρ)))

def observeAt (is : List V) (j : Nat) (x : V) : V := match fieldAt e (natOfNat j) with
  | some (.Plain _) => appSet (appSet x (natOfNat 0)) (natOfNat j)
  | some (.Rec _ ts _) => lamT (sem ν g ts) (coEnv ps is) fun ds => childSet x (pairSet (natOfNat j) (tup ds))
  | none => emptySet

/-- What the checks give: fields are small, and the indices in them fit. -/
structure CoOk : Prop where
  indices : Small (rank ν e.sort) (coIdx ν g e) (pushes ps baseEnv)
  plain : ∀ {is : List V} {t : Expr} {u : Level}, Fit (coIdx ν g e) (pushes ps baseEnv) is →
    (.Plain t, u) ∈ e.fields → eval ν g (coEnv ps is) t ∈' ULevel (rank ν e.sort)
  child : ∀ {is : List V} {j : Nat} {ts js : List Expr} {u : Level},
    Fit (coIdx ν g e) (pushes ps baseEnv) is → (.Rec j ts js, u) ∈ e.fields →
      Small (rank ν e.sort) (sem ν g ts) (coEnv ps is) ∧ ∀ ds, Fit (sem ν g ts) (coEnv ps is) ds →
        Fit (coIdx ν g e) (pushes ps baseEnv) (js.map (eval ν g (pushes ds (coEnv ps is))))

end

theorem coIdx_length (h : Fit (coIdx ν g e) ρ is) : is.length = e.indices.length := by
  simpa [coIdx, sem] using h.length

theorem fieldAt_nat (h : e.fields[j]? = some (f, v)) : fieldAt e (natOfNat j) = some f := by
  rw [fieldAt, toNatSet_natOfNat, h]; rfl

theorem fieldAt_mem {n : V} (h : fieldAt e n = some f) : ∃ u, (f, u) ∈ e.fields := by
  obtain ⟨⟨f', u⟩, h₀, rfl⟩ := Option.map_eq_some'.mp h
  exact ⟨u, List.mem_of_getElem? h₀⟩

theorem mem_places {b : V} (len : is.length = e.indices.length) :
    b ∈' places ν g e ps (tup is) ↔ ∃ (n : Nat) (j : Nat) (ts js : List Expr) (ds : List V),
      fieldAt e (natOfNat n) = some (.Rec j ts js) ∧ Fit (sem ν g ts) (coEnv ps is) ds ∧
        b = pairSet (natOfNat n) (tup ds) := by
  refine mem_sigmaSet.trans ⟨fun ⟨n, hn, y, hy, eq⟩ => ?_, fun ⟨n, j, ts, js, ds, h, fit, eq⟩ => ?_⟩
  · obtain ⟨n, rfl⟩ := mem_natSet.mp hn
    split at hy
    · next j ts js h =>
      obtain ⟨ds, fit, rfl⟩ := mem_tupSet.mp hy
      rw [← len, untup_tup] at fit
      exact ⟨n, j, ts, js, ds, h, fit, eq⟩
    · exact (mem_emptySet hy).elim
  · refine ⟨_, mem_natSet.mpr ⟨n, rfl⟩, tup ds, ?_, eq⟩
    simp only [h]
    rw [← len, untup_tup]
    exact mem_tupSet.mpr ⟨ds, fit, rfl⟩

theorem child_at {ds : List V} (len : is.length = e.indices.length)
    (h : fieldAt e (natOfNat n) = some (.Rec j ts js)) (ld : ds.length = ts.length) :
    child ν g e ps (tup is) (pairSet (natOfNat n) (tup ds)) =
      tup (js.map (eval ν g (pushes ds (coEnv ps is)))) := by
  simp only [child, fstSet_pairSet, h, sndSet_pairSet, ← ld, ← len, untup_tup]

theorem records_small (ok : CoOk ν g e ps) (hi : Fit (coIdx ν g e) (pushes ps baseEnv) is) :
    records ν g e ps is ∈' ULevel (rank ν e.sort) := by
  have hl := bound ν e.sort
  have nat : natSet ∈' ULevel (rank ν e.sort) := ULevel_sub (Nat.zero_le _) hl natSet_mem_U0
  refine recordSet_mem_ULevel hl (P := fun z => ∃ is, Fit (coIdx ν g e) (pushes ps baseEnv) is ∧
    z = tup is) ?_ ⟨is, hi, rfl⟩
  rintro _ ⟨is, hi, rfl⟩
  have li := coIdx_length hi
  refine ⟨piSet_mem_ULevel hl nat fun n _ => ?_, sigmaSet_mem_ULevel hl nat fun n _ => ?_, fun b hb => ?_⟩
  · rw [← li, untup_tup]
    split
    · next t h => obtain ⟨u, h⟩ := fieldAt_mem h; exact ok.plain hi h
    · next j ts js h =>
      obtain ⟨u, h⟩ := fieldAt_mem h
      obtain ⟨small, fits⟩ := ok.child hi h
      refine sub_mem_ULevel hl (piT_small (k := fun _ => tupSet (coIdx ν g e) (pushes ps baseEnv))
        hl small fun _ _ => tupSet_small hl ok.indices) fun x hx => ?_
      cases mem_singleton.mp hx
      exact lamT_mem fun ds fit => mem_tupSet.mpr ⟨_, fits ds fit, rfl⟩
    · exact unitSet_mem_ULevel hl
  · rw [← li, untup_tup]
    split
    · next j ts js h =>
      obtain ⟨u, h⟩ := fieldAt_mem h
      exact tupSet_small hl (ok.child hi h).1
    · exact emptySet_mem_ULevel hl
  · obtain ⟨n, j, ts, js, ds, h, fit, rfl⟩ := (mem_places li).mp hb
    obtain ⟨u, h'⟩ := fieldAt_mem h
    exact ⟨_, (ok.child hi h').2 ds fit, child_at li h (by simpa [sem] using fit.length)⟩

/-- The type of a projection. -/
theorem observe_mem (hx : x ∈' records ν g e ps is) (li : is.length = e.indices.length)
    (h : fieldAt e (natOfNat j) = some f) :
    observeAt ν g e ps is j x ∈' fieldSet ν g (records ν g e ps) (coEnv ps is) f := by
  obtain ⟨here, there⟩ := record_observe hx
  cases f with
  | Plain t =>
    have := appSet_mem here (mem_natSet.mpr ⟨j, rfl⟩)
    simp only [h] at this
    rw [← li, untup_tup] at this
    simpa only [observeAt, h, fieldSet] using this
  | Rec m ts js =>
    simp only [observeAt, h, fieldSet]
    refine lamT_mem fun ds fit => ?_
    have := there _ ((mem_places li).mpr ⟨j, m, ts, js, ds, h, fit, rfl⟩)
    rwa [child_at li h (by simpa [sem] using fit.length)] at this

/-! ## Corec -/

section
variable (ν : Nat → Nat) (g : Globals) (e : CoIndDecl) (ps : List V)

def stateSet (l : Nat) : V := piT (coIdx ν g e) (pushes ps baseEnv) fun _ => ULevel l

/-- The types of the steps. -/
def stepSets (S : V) : List V := e.fields.map fun f =>
  piT (coIdx ν g e) (pushes ps baseEnv) fun is =>
    piSet (appSets S is) fun _ => fieldSet ν g (appSets S) (coEnv ps is) f.1

/-- A step at an index and a state. -/
def stepAt (Gs : List V) (n z w : V) : V :=
  appSets (Gs.getD (toNatSet n) emptySet) (untup e.indices.length z ++ [w])

def out (Gs : List V) (z w : V) : V := lamSet natSet fun n => match fieldAt e n with
  | some (.Plain _) => stepAt e Gs n z w
  | some (.Rec _ ts js) => shape ν g ts js (coEnv ps (untup e.indices.length z))
  | none => unitVal

def nextState (Gs : List V) (z w b : V) : V := match fieldAt e (fstSet b) with
  | some (.Rec _ ts _) => appSets (stepAt e Gs (fstSet b) z w) (untup ts.length (sndSet b))
  | _ => emptySet

/-- What `record_corec` proves about a corecursor. -/
def IsCorec (Gs : List V) (go : V → V → V) : Prop :=
  (∀ z w, appSet (go z w) (natOfNat 0) = out ν g e ps Gs z w) ∧
  (∀ z w b, b ∈' places ν g e ps z →
    childSet (go z w) b = go (child ν g e ps z b) (nextState e Gs z w b)) ∧
  ∀ St : V → V, (∀ z w, w ∈' St z → out ν g e ps Gs z w ∈' obs ν g e ps z ∧
      ∀ b, b ∈' places ν g e ps z → nextState e Gs z w b ∈' St (child ν g e ps z b)) →
    ∀ z w, w ∈' St z → go z w ∈' recordSet (obs ν g e ps) (places ν g e ps) (child ν g e ps) z

instance : Nonempty (V → V → V) := ⟨fun x _ => x⟩

def corecOf (Gs : List V) : V → V → V := epsilon (IsCorec ν g e ps Gs)

end

theorem corecOf_spec (Gs : List V) : IsCorec ν g e ps Gs (corecOf ν g e ps Gs) := by
  exact epsilon_spec (p := IsCorec ν g e ps Gs) (record_corec _ _)

/-- A step at a fitting index and state. -/
theorem step_mem {u : Level} (h : e.fields[n]? = some (f, u))
    (hG : Fit (constTel (stepSets ν g e ps S)) baseEnv Gs)
    (hi : Fit (coIdx ν g e) (pushes ps baseEnv) is) (hw : w ∈' appSets S is) :
    appSets (Gs.getD n emptySet) (is ++ [w]) ∈' fieldSet ν g (appSets S) (coEnv ps is) f := by
  have := constTel_fit hG (i := n) (T := _) (by rw [stepSets, List.getElem?_map, h]; rfl)
  rw [appSets_snoc]
  exact appSet_mem (B := fun _ => fieldSet ν g (appSets S) (coEnv ps is) f) (piT_app this hi) hw

theorem corec_mem (ok : CoOk ν g e ps) (hG : Fit (constTel (stepSets ν g e ps S)) baseEnv Gs)
    (hi : Fit (coIdx ν g e) (pushes ps baseEnv) is) (hw : w ∈' appSets S is) :
    corecOf ν g e ps Gs (tup is) w ∈' records ν g e ps is := by
  let St : V → V := fun z => if Fit (coIdx ν g e) (pushes ps baseEnv) (untup e.indices.length z) ∧
    z = tup (untup e.indices.length z) then appSets S (untup e.indices.length z) else emptySet
  have at' {is : List V} (hi : Fit (coIdx ν g e) (pushes ps baseEnv) is) : St (tup is) = appSets S is := by
    simp only [St, ← coIdx_length hi, untup_tup, and_true, if_pos hi]
  have step {n : Nat} {f : FieldDecl} (h : fieldAt e (natOfNat n) = some f) {is : List V} {w : V}
      (hi : Fit (coIdx ν g e) (pushes ps baseEnv) is) (hw : w ∈' appSets S is) :
      stepAt e Gs (natOfNat n) (tup is) w ∈' fieldSet ν g (appSets S) (coEnv ps is) f := by
    obtain ⟨⟨f', u⟩, h₀, rfl⟩ := Option.map_eq_some'.mp h
    rw [toNatSet_natOfNat] at h₀
    rw [stepAt, toNatSet_natOfNat, ← coIdx_length hi, untup_tup]
    exact step_mem h₀ hG hi hw
  refine (corecOf_spec Gs).2.2 St (fun z w hw => ?_) _ _ (by rw [at' hi]; exact hw)
  by_cases hz : Fit (coIdx ν g e) (pushes ps baseEnv) (untup e.indices.length z) ∧
    z = tup (untup e.indices.length z)
  · obtain ⟨is, hi, rfl⟩ : ∃ is, Fit (coIdx ν g e) (pushes ps baseEnv) is ∧ z = tup is := ⟨_, hz⟩
    have li := coIdx_length hi
    rw [at' hi] at hw
    refine ⟨lamSet_mem_piSet fun n hn => ?_, fun b hb => ?_⟩
    · obtain ⟨n, rfl⟩ := mem_natSet.mp hn
      split
      · next t h =>
        have := step h hi hw
        rwa [← li, untup_tup]
      · exact mem_singleton.mpr rfl
      · exact mem_unitSet.mpr rfl
    · obtain ⟨n, j, ts, js, ds, h, fit, rfl⟩ := (mem_places li).mp hb
      have ld : ds.length = ts.length := by simpa [sem] using fit.length
      obtain ⟨u, h'⟩ := fieldAt_mem h
      rw [child_at li h ld, at' ((ok.child hi h').2 ds fit)]
      simp only [nextState, fstSet_pairSet, h, sndSet_pairSet, ← ld, untup_tup]
      exact piT_app (step h hi hw) fit
  · simp only [St, if_neg hz] at hw
    exact (mem_emptySet hw).elim

/-- ι. The projection is at `e`, `ps` and `is`, and the `Corec` at `e'`, `ps'` and `is'`. -/
theorem observe_corec {e' : CoIndDecl} {ps' is' : List V} {f' : FieldDecl}
    (hx : corecOf ν g e' ps' Gs (tup is') w ∈' records ν g e ps is)
    (li : is.length = e.indices.length) (li' : is'.length = e'.indices.length)
    (h : fieldAt e (natOfNat j) = some f) (h' : fieldAt e' (natOfNat j) = some f')
    (twin : match f, f' with
      | .Plain _, .Plain _ => True
      | .Rec _ ts _, .Rec _ ts' _ => ts.length = ts'.length
      | _, _ => False) :
    observeAt ν g e ps is j (corecOf ν g e' ps' Gs (tup is') w) =
      match f' with
      | .Plain _ => appSets (Gs.getD j emptySet) (is' ++ [w])
      | .Rec _ ts js => lamT (sem ν g ts) (coEnv ps' is') fun ds =>
          corecOf ν g e' ps' Gs (tup (js.map (eval ν g (pushes ds (coEnv ps' is')))))
            (appSets (appSets (Gs.getD j emptySet) (is' ++ [w])) ds) := by
  obtain ⟨out', next', -⟩ := corecOf_spec (ν := ν) (g := g) (e := e') (ps := ps') Gs
  have hj : natOfNat j ∈' natSet := mem_natSet.mpr ⟨j, rfl⟩
  have stepEq : stepAt e' Gs (natOfNat j) (tup is') w = appSets (Gs.getD j emptySet) (is' ++ [w]) := by
    rw [stepAt, toNatSet_natOfNat, ← li', untup_tup]
  have seen := appSet_mem (record_observe hx).1 hj
  rw [out', out, appSet_lamSet hj] at seen
  simp only [h, h'] at seen
  cases f with
  | Plain t => cases f' with
    | Rec => exact twin.elim
    | Plain t' =>
      simp only [observeAt, h]
      rw [out', out, appSet_lamSet hj]
      simp only [h', stepEq]
  | Rec m ts js => cases f' with
    | Plain => exact twin.elim
    | Rec m' ts' js' =>
      have twin : ts.length = ts'.length := twin
      have eq := mem_singleton.mp seen
      rw [← li, ← li', untup_tup, untup_tup] at eq
      obtain ⟨same, -⟩ := lamT_domain (by simp [sem, twin]) eq.symm
      simp only [observeAt, h]
      refine same.lamT fun ds fit => ?_
      have fit' := same.fit fit
      have ld : ds.length = ts'.length := by simpa [sem] using fit'.length
      rw [next' _ _ _ ((mem_places li').mpr ⟨j, m', ts', js', ds, h', fit', rfl⟩), child_at li' h' ld]
      simp only [nextState, fstSet_pairSet, h', sndSet_pairSet, ← ld, untup_tup, stepEq]

end
end K1.Model
