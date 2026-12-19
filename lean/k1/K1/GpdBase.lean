import K1.Gpd

namespace K1.Gpd.GpdFam
variable {G H : Groupoid}

def constFam (G X : Groupoid) : GpdFam G where
  fibre _ := X
  transport _ := Functor.id X
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev emptyTy (G : Groupoid) := constFam G Univ.codeEmpty
abbrev unitTy (G : Groupoid) := constFam G Univ.codeTriv
abbrev natTy (G : Groupoid) := constFam G Univ.codeNat

def triv (G : Groupoid) : (unitTy G).Section :=
  (unitTy G).strictSection (fun _ => ()) (fun _ => rfl)

def absurd (M : GpdFam (emptyTy G).ext) (e : (emptyTy G).Section) :
    (M.reindex ((emptyTy G).diag e)).Section :=
  strictSection _ (fun x => Empty.elim (e.val x)) (fun {x _} _ => Empty.elim (e.val x))

theorem absurd_subst (M : GpdFam (emptyTy G).ext) (e : (emptyTy G).Section) (F : H ⥤ G) :
    (absurd M e).reindex F = absurd (M.reindex ((emptyTy G).lift F)) (e.reindex F) := rfl

def elimUnit (M : GpdFam (unitTy G).ext) (b : (M.reindex ((unitTy G).diag (triv G))).Section)
    (t : (unitTy G).Section) : (M.reindex ((unitTy G).diag t)).Section := b

theorem elimUnit_beta (M : GpdFam (unitTy G).ext)
    (b : (M.reindex ((unitTy G).diag (triv G))).Section) :
    elimUnit M b (triv G) = b := rfl

theorem elimUnit_subst (M : GpdFam (unitTy G).ext)
    (b : (M.reindex ((unitTy G).diag (triv G))).Section) (t : (unitTy G).Section) (F : H ⥤ G) :
    (elimUnit M b t).reindex F =
      elimUnit (M.reindex ((unitTy G).lift F)) (b.reindex F) (t.reindex F) := rfl

def lit (G : Groupoid) (k : Nat) : (natTy G).Section :=
  (natTy G).strictSection (fun _ => k) (fun _ => rfl)

def succ (n : (natTy G).Section) : (natTy G).Section :=
  (natTy G).strictSection (fun x => Nat.succ (n.val x))
    (fun p => congrArg Nat.succ (n.natural p).down)

abbrev atNat (M : GpdFam (natTy G).ext) (n : (natTy G).Section) :=
  M.reindex ((natTy G).diag n)

abbrev StepTy (M : GpdFam (natTy G).ext) :=
  M.reindex ((natTy G).pair (M.proj.comp (natTy G).proj) (succ ((natTy G).var.reindex M.proj)))

variable (M : GpdFam (natTy G).ext) (b : (atNat M (lit G 0)).Section)
  (s : (StepTy M).Section)

def stepAt (n : (natTy G).Section) (r : (atNat M n).Section) :
    (atNat M (succ n)).Section :=
  s.reindex (M.pair ((natTy G).diag n) r)

def iter : (k : Nat) → (atNat M (lit G k)).Section
  | 0 => b
  | k+1 => stepAt M s (lit G k) (iter k)

private def along {x y : G.Obj} (p : G.Id x y) (i j : Nat) (h : i = j) :
    M.PathOver (G := (natTy G).ext) (x := ⟨x,i⟩) (y := ⟨y,j⟩) ⟨p,⟨h⟩⟩
      ((iter M b s i).val x) ((iter M b s j).val y) := by
  cases h
  exact (iter M b s i).natural p

/-- Glue the numeral sections along the discrete second coordinate. -/
def recNat : M.Section where
  val x := (iter M b s x.2).val x.1
  natural p := along M b s p.1 _ _ p.2.down
  unit x := (iter M b s x.2).unit x.1
  comp := by
    rintro ⟨x,i⟩ ⟨y,j⟩ ⟨z,k⟩ ⟨p,⟨h⟩⟩ ⟨q,⟨g⟩⟩
    change i = j at h
    change j = k at g
    subst j k
    exact (iter M b s i).comp p q

def elimNat (n : (natTy G).Section) : (atNat M n).Section :=
  (recNat M b s).reindex ((natTy G).diag n)

theorem elimNat_zero : elimNat M b s (lit G 0) = b := rfl

private theorem secEq {A : GpdFam G} {a c : A.Section} (e : a.val = c.val)
    (h : ∀ {x y} (p : G.Id x y), HEq (a.natural p) (c.natural p)) : a = c := by
  cases a
  cases c
  cases e
  congr
  funext x y p
  exact eq_of_heq (h p)

theorem elimNat_succ (n : (natTy G).Section) :
    elimNat M b s (succ n) = stepAt M s n (elimNat M b s n) := by
  refine secEq rfl ?_
  intro x y p
  have aux (i j : Nat) (h : i = j) :
      HEq (along M b s p (i+1) (j+1) (congrArg Nat.succ h))
        (s.natural (x := ⟨⟨x,i⟩,(iter M b s i).val x⟩)
          (y := ⟨⟨y,j⟩,(iter M b s j).val y⟩) ⟨⟨p,⟨h⟩⟩,along M b s p i j h⟩) := by
    cases h
    rfl
  exact aux _ _ (n.natural p).down

private theorem byNumerals {a c : M.Section}
    (h : ∀ k, a.reindex ((natTy G).diag (lit G k)) =
      c.reindex ((natTy G).diag (lit G k))) : a = c := by
  refine secEq (funext fun x => congrArg (fun t => t.val x.1) (h x.2)) ?_
  rintro ⟨x,i⟩ ⟨y,j⟩ ⟨p,⟨e⟩⟩
  change i = j at e
  subst j
  have aux {A : GpdFam G} {r t : A.Section} (d : r = t) :
      HEq (r.natural p) (t.natural p) := by cases d; rfl
  exact aux (h i)

theorem iter_subst (F : H ⥤ G) (k : Nat) :
    (iter M b s k).reindex F =
      iter (M.reindex ((natTy G).lift F)) (b.reindex F)
        (s.reindex (M.lift ((natTy G).lift F))) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (stepAt (M.reindex ((natTy G).lift F))
      (s.reindex (M.lift ((natTy G).lift F))) (lit H k)) ih

theorem elimNat_subst (n : (natTy G).Section) (F : H ⥤ G) :
    (elimNat M b s n).reindex F =
      elimNat (M.reindex ((natTy G).lift F)) (b.reindex F)
        (s.reindex (M.lift ((natTy G).lift F))) (n.reindex F) := by
  have e : (recNat M b s).reindex ((natTy G).lift F) =
      recNat (M.reindex ((natTy G).lift F)) (b.reindex F)
        (s.reindex (M.lift ((natTy G).lift F))) :=
    byNumerals _ (iter_subst M b s F)
  exact congrArg (fun t => t.reindex ((natTy H).diag (n.reindex F))) e

end K1.Gpd.GpdFam
