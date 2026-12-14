import CoreKernel.FastArena

/-!
Arena-backed DAG-memoized de Bruijn lifting, single substitution, and batched
multi-argument substitution (`liftFast`, `substAtFast`, `substManyFast`), plus
arena constructors for derived `Fin`, `Vec`, `nth`.

Every operation short-circuits in O(1) using `arena.looseAt` when a sub-DAG has
no free variables at or above the cutoff/depth, memoizes visited `(NodeId, Nat)`
pairs per call, and reuses original `NodeId`s when no child changes.
-/

namespace CoreKernel

namespace Arena

/-- Apply a monadic child transformer across the `0..4` children of node `n`
    (respecting `tagArity` and `tagBinders`), reusing `id` when no child changes. -/
@[inline] def rebuildIfChanged (a : Arena) (id : NodeId) (n : FastNode)
    (c0' c1' c2' c3' : NodeId) : Except Error (Arena × NodeId) :=
  if c0' == n.c0 && c1' == n.c1 && c2' == n.c2 && c3' == n.c3 then
    .ok (a, id)
  else
    a.pushNode { n with c0 := c0', c1 := c1', c2 := c2', c3 := c3' }

/-- Memoized DAG lifting (`lift e by_ cutoff`). -/
def liftFastAux (a : Arena) (id : NodeId) (by_ cutoff : Nat)
    (memo : Std.HashMap (UInt32 × Nat) UInt32) :
    Except Error (Arena × NodeId × Std.HashMap (UInt32 × Nat) UInt32) :=
  if by_ == 0 then
    .ok (a, id, memo)
  else
    let l := a.looseAt id.toNat
    if l != looseUnknown && l.toNat ≤ cutoff then
      .ok (a, id, memo)
    else
      match memo[(id, cutoff)]? with
      | some res => .ok (a, res, memo)
      | none =>
        let n := a.nodeAt id.toNat
        if n.tag == tagVar then
          let i := n.aux.toNat
          if i ≥ cutoff then
            match a.mkVar (i + by_) with
            | .error e => .error e
            | .ok (a', res) => .ok (a', res, memo.insert (id, cutoff) res)
          else
            .ok (a, id, memo.insert (id, cutoff) id)
        else
          let ar := tagArity n.tag
          if ar == 0 then
            .ok (a, id, memo.insert (id, cutoff) id)
          else
            let (b0, b1, b2, b3) := tagBinders n.tag
            if _h0 : n.c0.toNat < id.toNat then
              match liftFastAux a n.c0 by_ (cutoff + b0) memo with
              | .error e => .error e
              | .ok (a1, c0', m1) =>
                if ar == 1 then
                  match rebuildIfChanged a1 id n c0' n.c1 n.c2 n.c3 with
                  | .error e => .error e
                  | .ok (a', res) => .ok (a', res, m1.insert (id, cutoff) res)
                else if _h1 : n.c1.toNat < id.toNat then
                  match liftFastAux a1 n.c1 by_ (cutoff + b1) m1 with
                  | .error e => .error e
                  | .ok (a2, c1', m2) =>
                    if ar == 2 then
                      match rebuildIfChanged a2 id n c0' c1' n.c2 n.c3 with
                      | .error e => .error e
                      | .ok (a', res) => .ok (a', res, m2.insert (id, cutoff) res)
                    else if _h2 : n.c2.toNat < id.toNat then
                      match liftFastAux a2 n.c2 by_ (cutoff + b2) m2 with
                      | .error e => .error e
                      | .ok (a3, c2', m3) =>
                        if ar == 3 then
                          match rebuildIfChanged a3 id n c0' c1' c2' n.c3 with
                          | .error e => .error e
                          | .ok (a', res) => .ok (a', res, m3.insert (id, cutoff) res)
                        else if _h3 : n.c3.toNat < id.toNat then
                          match liftFastAux a3 n.c3 by_ (cutoff + b3) m3 with
                          | .error e => .error e
                          | .ok (a4, c3', m4) =>
                            match rebuildIfChanged a4 id n c0' c1' c2' c3' with
                            | .error e => .error e
                            | .ok (a', res) => .ok (a', res, m4.insert (id, cutoff) res)
                        else .error .outOfFuel
                    else .error .outOfFuel
                else .error .outOfFuel
            else .error .outOfFuel
termination_by id.toNat

/-- Zero-HashMap-allocation fast path for lifting small subtrees (`≤ 16` open nodes).
    Returns `some res` when completed within `budget`, or `none` to fall back to `liftFastAux`. -/
def liftFastSmall (a : Arena) (id : NodeId) (by_ cutoff budget : Nat) :
    Except Error (Arena × Nat × Option NodeId) :=
  if by_ == 0 then
    .ok (a, budget, some id)
  else
    let l := a.looseAt id.toNat
    if l != looseUnknown && l.toNat ≤ cutoff then
      .ok (a, budget, some id)
    else if budget == 0 then
      .ok (a, 0, none)
    else
      let bRem := budget - 1
      let n := a.nodeAt id.toNat
      if n.tag == tagVar then
        let i := n.aux.toNat
        if i ≥ cutoff then
          match a.mkVar (i + by_) with
          | .error e => .error e
          | .ok (a', res) => .ok (a', bRem, some res)
        else
          .ok (a, bRem, some id)
      else
        let ar := tagArity n.tag
        if ar == 0 then
          .ok (a, bRem, some id)
        else
          let (b0, b1, b2, b3) := tagBinders n.tag
          if _h0 : n.c0.toNat < id.toNat then
            match liftFastSmall a n.c0 by_ (cutoff + b0) bRem with
            | .error e => .error e
            | .ok (a1, _, none) => .ok (a1, 0, none)
            | .ok (a1, r1, some c0') =>
              if ar == 1 then
                match rebuildIfChanged a1 id n c0' n.c1 n.c2 n.c3 with
                | .error e => .error e
                | .ok (a', res) => .ok (a', r1, some res)
              else if _h1 : n.c1.toNat < id.toNat then
                match liftFastSmall a1 n.c1 by_ (cutoff + b1) r1 with
                | .error e => .error e
                | .ok (a2, _, none) => .ok (a2, 0, none)
                | .ok (a2, r2, some c1') =>
                  if ar == 2 then
                    match rebuildIfChanged a2 id n c0' c1' n.c2 n.c3 with
                    | .error e => .error e
                    | .ok (a', res) => .ok (a', r2, some res)
                  else if _h2 : n.c2.toNat < id.toNat then
                    match liftFastSmall a2 n.c2 by_ (cutoff + b2) r2 with
                    | .error e => .error e
                    | .ok (a3, _, none) => .ok (a3, 0, none)
                    | .ok (a3, r3, some c2') =>
                      if ar == 3 then
                        match rebuildIfChanged a3 id n c0' c1' c2' n.c3 with
                        | .error e => .error e
                        | .ok (a', res) => .ok (a', r3, some res)
                      else if _h3 : n.c3.toNat < id.toNat then
                        match liftFastSmall a3 n.c3 by_ (cutoff + b3) r3 with
                        | .error e => .error e
                        | .ok (a4, _, none) => .ok (a4, 0, none)
                        | .ok (a4, r4, some c3') =>
                          match rebuildIfChanged a4 id n c0' c1' c2' c3' with
                          | .error e => .error e
                          | .ok (a', res) => .ok (a', r4, some res)
                      else .error .outOfFuel
                  else .error .outOfFuel
              else .error .outOfFuel
          else .error .outOfFuel
termination_by id.toNat

/-- Read-only budget check: returns remaining budget (`> 0`) iff `id` has fewer
    than `budget` open sub-nodes with `loose > cutoff`. Performs zero arena
    mutations, ensuring `*FastSmall` never leaves abandoned nodes in `Arena`. -/
def openSizeWithin (a : Arena) (id : NodeId) (cutoff budget : Nat) : Nat :=
  let l := a.looseAt id.toNat
  if l != looseUnknown && l.toNat ≤ cutoff then budget
  else if budget == 0 then 0
  else
    let bRem := budget - 1
    let n := a.nodeAt id.toNat
    let ar := tagArity n.tag
    if ar == 0 then bRem
    else
      let (b0, b1, b2, b3) := tagBinders n.tag
      if _h0 : n.c0.toNat < id.toNat then
        let r1 := openSizeWithin a n.c0 (cutoff + b0) bRem
        if r1 == 0 || ar == 1 then r1
        else if _h1 : n.c1.toNat < id.toNat then
          let r2 := openSizeWithin a n.c1 (cutoff + b1) r1
          if r2 == 0 || ar == 2 then r2
          else if _h2 : n.c2.toNat < id.toNat then
            let r3 := openSizeWithin a n.c2 (cutoff + b2) r2
            if r3 == 0 || ar == 3 then r3
            else if _h3 : n.c3.toNat < id.toNat then
              openSizeWithin a n.c3 (cutoff + b3) r3
            else 0
          else 0
        else 0
      else 0
termination_by id.toNat

/-- Lift every free variable `≥ cutoff` in `id` up by `by_`. -/
def liftFast (a : Arena) (id : NodeId) (by_ : Nat) (cutoff : Nat := 0) :
    Except Error (Arena × NodeId) :=
  if by_ == 0 then .ok (a, id)
  else
    let l := a.looseAt id.toNat
    if l != looseUnknown && l.toNat ≤ cutoff then .ok (a, id)
    else if openSizeWithin a id cutoff 16 > 0 then
      match liftFastSmall a id by_ cutoff 16 with
      | .error e => .error e
      | .ok (a1, _, some res) => .ok (a1, res)
      | .ok (a1, _, none) =>
        match liftFastAux a1 id by_ cutoff {} with
        | .error e => .error e
        | .ok (a', res, _) => .ok (a', res)
    else
      match liftFastAux a id by_ cutoff {} with
      | .error e => .error e
      | .ok (a', res, _) => .ok (a', res)

/-- Memoized DAG single substitution (`substAt e val depth`), caching lifted
    copies of `val` per binder depth in `lifted`. -/
def substAtFastAux (a : Arena) (id val : NodeId) (depth : Nat)
    (memo : Std.HashMap (UInt32 × Nat) UInt32)
    (lifted : Std.HashMap Nat UInt32) :
    Except Error (Arena × NodeId × Std.HashMap (UInt32 × Nat) UInt32 × Std.HashMap Nat UInt32) :=
  let l := a.looseAt id.toNat
  if l != looseUnknown && l.toNat ≤ depth then
    .ok (a, id, memo, lifted)
  else
    match memo[(id, depth)]? with
    | some res => .ok (a, res, memo, lifted)
    | none =>
      let n := a.nodeAt id.toNat
      if n.tag == tagVar then
        let i := n.aux.toNat
        if i == depth then
          if depth == 0 || a.isClosed val then
            .ok (a, val, memo.insert (id, depth) val, lifted)
          else
            match lifted[depth]? with
            | some lv => .ok (a, lv, memo.insert (id, depth) lv, lifted)
            | none =>
              match liftFast a val depth 0 with
              | .error e => .error e
              | .ok (a', lv) =>
                .ok (a', lv, memo.insert (id, depth) lv, lifted.insert depth lv)
        else if i > depth then
          match a.mkVar (i - 1) with
          | .error e => .error e
          | .ok (a', res) => .ok (a', res, memo.insert (id, depth) res, lifted)
        else
          .ok (a, id, memo.insert (id, depth) id, lifted)
      else
        let ar := tagArity n.tag
        if ar == 0 then
          .ok (a, id, memo.insert (id, depth) id, lifted)
        else
          let (b0, b1, b2, b3) := tagBinders n.tag
          if _h0 : n.c0.toNat < id.toNat then
            match substAtFastAux a n.c0 val (depth + b0) memo lifted with
            | .error e => .error e
            | .ok (a1, c0', m1, l1) =>
              if ar == 1 then
                match rebuildIfChanged a1 id n c0' n.c1 n.c2 n.c3 with
                | .error e => .error e
                | .ok (a', res) => .ok (a', res, m1.insert (id, depth) res, l1)
              else if _h1 : n.c1.toNat < id.toNat then
                match substAtFastAux a1 n.c1 val (depth + b1) m1 l1 with
                | .error e => .error e
                | .ok (a2, c1', m2, l2) =>
                  if ar == 2 then
                    match rebuildIfChanged a2 id n c0' c1' n.c2 n.c3 with
                    | .error e => .error e
                    | .ok (a', res) => .ok (a', res, m2.insert (id, depth) res, l2)
                  else if _h2 : n.c2.toNat < id.toNat then
                    match substAtFastAux a2 n.c2 val (depth + b2) m2 l2 with
                    | .error e => .error e
                    | .ok (a3, c2', m3, l3) =>
                      if ar == 3 then
                        match rebuildIfChanged a3 id n c0' c1' c2' n.c3 with
                        | .error e => .error e
                        | .ok (a', res) => .ok (a', res, m3.insert (id, depth) res, l3)
                      else if _h3 : n.c3.toNat < id.toNat then
                        match substAtFastAux a3 n.c3 val (depth + b3) m3 l3 with
                        | .error e => .error e
                        | .ok (a4, c3', m4, l4) =>
                          match rebuildIfChanged a4 id n c0' c1' c2' c3' with
                          | .error e => .error e
                          | .ok (a', res) => .ok (a', res, m4.insert (id, depth) res, l4)
                      else .error .outOfFuel
                  else .error .outOfFuel
              else .error .outOfFuel
          else .error .outOfFuel
termination_by id.toNat

/-- Zero-HashMap-allocation fast path for single substitution on small subtrees (`≤ 16` open nodes). -/
def substAtFastSmall (a : Arena) (id val : NodeId) (depth budget : Nat) :
    Except Error (Arena × Nat × Option NodeId) :=
  let l := a.looseAt id.toNat
  if l != looseUnknown && l.toNat ≤ depth then
    .ok (a, budget, some id)
  else if budget == 0 then
    .ok (a, 0, none)
  else
    let bRem := budget - 1
    let n := a.nodeAt id.toNat
    if n.tag == tagVar then
      let i := n.aux.toNat
      if i == depth then
        if depth == 0 || a.isClosed val then
          .ok (a, bRem, some val)
        else
          match liftFast a val depth 0 with
          | .error e => .error e
          | .ok (a', lv) => .ok (a', bRem, some lv)
      else if i > depth then
        match a.mkVar (i - 1) with
        | .error e => .error e
        | .ok (a', res) => .ok (a', bRem, some res)
      else
        .ok (a, bRem, some id)
    else
      let ar := tagArity n.tag
      if ar == 0 then
        .ok (a, bRem, some id)
      else
        let (b0, b1, b2, b3) := tagBinders n.tag
        if _h0 : n.c0.toNat < id.toNat then
          match substAtFastSmall a n.c0 val (depth + b0) bRem with
          | .error e => .error e
          | .ok (a1, _, none) => .ok (a1, 0, none)
          | .ok (a1, r1, some c0') =>
            if ar == 1 then
              match rebuildIfChanged a1 id n c0' n.c1 n.c2 n.c3 with
              | .error e => .error e
              | .ok (a', res) => .ok (a', r1, some res)
            else if _h1 : n.c1.toNat < id.toNat then
              match substAtFastSmall a1 n.c1 val (depth + b1) r1 with
              | .error e => .error e
              | .ok (a2, _, none) => .ok (a2, 0, none)
              | .ok (a2, r2, some c1') =>
                if ar == 2 then
                  match rebuildIfChanged a2 id n c0' c1' n.c2 n.c3 with
                  | .error e => .error e
                  | .ok (a', res) => .ok (a', r2, some res)
                else if _h2 : n.c2.toNat < id.toNat then
                  match substAtFastSmall a2 n.c2 val (depth + b2) r2 with
                  | .error e => .error e
                  | .ok (a3, _, none) => .ok (a3, 0, none)
                  | .ok (a3, r3, some c2') =>
                    if ar == 3 then
                      match rebuildIfChanged a3 id n c0' c1' c2' n.c3 with
                      | .error e => .error e
                      | .ok (a', res) => .ok (a', r3, some res)
                    else if _h3 : n.c3.toNat < id.toNat then
                      match substAtFastSmall a3 n.c3 val (depth + b3) r3 with
                      | .error e => .error e
                      | .ok (a4, _, none) => .ok (a4, 0, none)
                      | .ok (a4, r4, some c3') =>
                        match rebuildIfChanged a4 id n c0' c1' c2' c3' with
                        | .error e => .error e
                        | .ok (a', res) => .ok (a', r4, some res)
                    else .error .outOfFuel
                else .error .outOfFuel
            else .error .outOfFuel
        else .error .outOfFuel
termination_by id.toNat

/-- Substitute `var depth` with `lift val depth 0` and decrement `var i` for `i > depth`. -/
def substAtFast (a : Arena) (id val : NodeId) (depth : Nat := 0) :
    Except Error (Arena × NodeId) :=
  let l := a.looseAt id.toNat
  if l != looseUnknown && l.toNat ≤ depth then .ok (a, id)
  else if a.isClosed val && openSizeWithin a id depth 16 > 0 then
    match substAtFastSmall a id val depth 16 with
    | .error e => .error e
    | .ok (a1, _, some res) => .ok (a1, res)
    | .ok (a1, _, none) =>
      match substAtFastAux a1 id val depth {} {} with
      | .error e => .error e
      | .ok (a', res, _, _) => .ok (a', res)
  else
    match substAtFastAux a id val depth {} {} with
    | .error e => .error e
    | .ok (a', res, _, _) => .ok (a', res)

@[inline] def substFast (a : Arena) (id val : NodeId) : Except Error (Arena × NodeId) :=
  substAtFast a id val 0

/-- Memoized simultaneous substitution of `vals = #[v_0, ..., v_{m-1}]` at binder
    offset `depth`: replaces `var (depth + k)` (`k < m`) with
    `lift vals[m - 1 - k] depth 0` and shifts `var i` (`i ≥ depth + m`) down by `m`. -/
def substManyFastAux (a : Arena) (id : NodeId) (vals : Array NodeId) (depth : Nat)
    (memo : Std.HashMap (UInt32 × Nat) UInt32)
    (lifted : Std.HashMap (Nat × Nat) UInt32) :
    Except Error (Arena × NodeId × Std.HashMap (UInt32 × Nat) UInt32 × Std.HashMap (Nat × Nat) UInt32) :=
  let m := vals.size
  if m == 0 then
    .ok (a, id, memo, lifted)
  else
    let l := a.looseAt id.toNat
    if l != looseUnknown && l.toNat ≤ depth then
      .ok (a, id, memo, lifted)
    else
      match memo[(id, depth)]? with
      | some res => .ok (a, res, memo, lifted)
      | none =>
        let n := a.nodeAt id.toNat
        if n.tag == tagVar then
          let i := n.aux.toNat
          if i < depth then
            .ok (a, id, memo.insert (id, depth) id, lifted)
          else if hlt : i - depth < m then
            let valIdx := m - 1 - (i - depth)
            let v := vals[valIdx]'(by omega)
            if depth == 0 || a.isClosed v then
              .ok (a, v, memo.insert (id, depth) v, lifted)
            else
              match lifted[(valIdx, depth)]? with
              | some lv => .ok (a, lv, memo.insert (id, depth) lv, lifted)
              | none =>
                match liftFast a v depth 0 with
                | .error e => .error e
                | .ok (a', lv) =>
                  .ok (a', lv, memo.insert (id, depth) lv, lifted.insert (valIdx, depth) lv)
          else
            match a.mkVar (i - m) with
            | .error e => .error e
            | .ok (a', res) => .ok (a', res, memo.insert (id, depth) res, lifted)
        else
          let ar := tagArity n.tag
          if ar == 0 then
            .ok (a, id, memo.insert (id, depth) id, lifted)
          else
            let (b0, b1, b2, b3) := tagBinders n.tag
            if _h0 : n.c0.toNat < id.toNat then
              match substManyFastAux a n.c0 vals (depth + b0) memo lifted with
              | .error e => .error e
              | .ok (a1, c0', m1, l1) =>
                if ar == 1 then
                  match rebuildIfChanged a1 id n c0' n.c1 n.c2 n.c3 with
                  | .error e => .error e
                  | .ok (a', res) => .ok (a', res, m1.insert (id, depth) res, l1)
                else if _h1 : n.c1.toNat < id.toNat then
                  match substManyFastAux a1 n.c1 vals (depth + b1) m1 l1 with
                  | .error e => .error e
                  | .ok (a2, c1', m2, l2) =>
                    if ar == 2 then
                      match rebuildIfChanged a2 id n c0' c1' n.c2 n.c3 with
                      | .error e => .error e
                      | .ok (a', res) => .ok (a', res, m2.insert (id, depth) res, l2)
                    else if _h2 : n.c2.toNat < id.toNat then
                      match substManyFastAux a2 n.c2 vals (depth + b2) m2 l2 with
                      | .error e => .error e
                      | .ok (a3, c2', m3, l3) =>
                        if ar == 3 then
                          match rebuildIfChanged a3 id n c0' c1' c2' n.c3 with
                          | .error e => .error e
                          | .ok (a', res) => .ok (a', res, m3.insert (id, depth) res, l3)
                        else if _h3 : n.c3.toNat < id.toNat then
                          match substManyFastAux a3 n.c3 vals (depth + b3) m3 l3 with
                          | .error e => .error e
                          | .ok (a4, c3', m4, l4) =>
                            match rebuildIfChanged a4 id n c0' c1' c2' c3' with
                            | .error e => .error e
                            | .ok (a', res) => .ok (a', res, m4.insert (id, depth) res, l4)
                        else .error .outOfFuel
                    else .error .outOfFuel
                else .error .outOfFuel
            else .error .outOfFuel
termination_by id.toNat

/-- Zero-HashMap-allocation fast path for simultaneous substitution on small subtrees (`≤ 16` open nodes). -/
def substManyFastSmall (a : Arena) (id : NodeId) (vals : Array NodeId) (depth budget : Nat) :
    Except Error (Arena × Nat × Option NodeId) :=
  let m := vals.size
  if m == 0 then
    .ok (a, budget, some id)
  else
    let l := a.looseAt id.toNat
    if l != looseUnknown && l.toNat ≤ depth then
      .ok (a, budget, some id)
    else if budget == 0 then
      .ok (a, 0, none)
    else
      let bRem := budget - 1
      let n := a.nodeAt id.toNat
      if n.tag == tagVar then
        let i := n.aux.toNat
        if i < depth then
          .ok (a, bRem, some id)
        else if hlt : i - depth < m then
          let valIdx := m - 1 - (i - depth)
          let v := vals[valIdx]'(by omega)
          if depth == 0 || a.isClosed v then
            .ok (a, bRem, some v)
          else
            match liftFast a v depth 0 with
            | .error e => .error e
            | .ok (a', lv) => .ok (a', bRem, some lv)
        else
          match a.mkVar (i - m) with
          | .error e => .error e
          | .ok (a', res) => .ok (a', bRem, some res)
      else
        let ar := tagArity n.tag
        if ar == 0 then
          .ok (a, bRem, some id)
        else
          let (b0, b1, b2, b3) := tagBinders n.tag
          if _h0 : n.c0.toNat < id.toNat then
            match substManyFastSmall a n.c0 vals (depth + b0) bRem with
            | .error e => .error e
            | .ok (a1, _, none) => .ok (a1, 0, none)
            | .ok (a1, r1, some c0') =>
              if ar == 1 then
                match rebuildIfChanged a1 id n c0' n.c1 n.c2 n.c3 with
                | .error e => .error e
                | .ok (a', res) => .ok (a', r1, some res)
              else if _h1 : n.c1.toNat < id.toNat then
                match substManyFastSmall a1 n.c1 vals (depth + b1) r1 with
                | .error e => .error e
                | .ok (a2, _, none) => .ok (a2, 0, none)
                | .ok (a2, r2, some c1') =>
                  if ar == 2 then
                    match rebuildIfChanged a2 id n c0' c1' n.c2 n.c3 with
                    | .error e => .error e
                    | .ok (a', res) => .ok (a', r2, some res)
                  else if _h2 : n.c2.toNat < id.toNat then
                    match substManyFastSmall a2 n.c2 vals (depth + b2) r2 with
                    | .error e => .error e
                    | .ok (a3, _, none) => .ok (a3, 0, none)
                    | .ok (a3, r3, some c2') =>
                      if ar == 3 then
                        match rebuildIfChanged a3 id n c0' c1' c2' n.c3 with
                        | .error e => .error e
                        | .ok (a', res) => .ok (a', r3, some res)
                      else if _h3 : n.c3.toNat < id.toNat then
                        match substManyFastSmall a3 n.c3 vals (depth + b3) r3 with
                        | .error e => .error e
                        | .ok (a4, _, none) => .ok (a4, 0, none)
                        | .ok (a4, r4, some c3') =>
                          match rebuildIfChanged a4 id n c0' c1' c2' c3' with
                          | .error e => .error e
                          | .ok (a', res) => .ok (a', r4, some res)
                      else .error .outOfFuel
                  else .error .outOfFuel
              else .error .outOfFuel
          else .error .outOfFuel
termination_by id.toNat

/-- Batched simultaneous substitution of `vals` (outermost-first) at depth 0. -/
def substManyFast (a : Arena) (id : NodeId) (vals : Array NodeId) :
    Except Error (Arena × NodeId) :=
  if vals.isEmpty then .ok (a, id)
  else if h1 : vals.size == 1 then
    substFast a id (vals[0]'(by simp at h1; omega))
  else
    let l := a.looseAt id.toNat
    if l != looseUnknown && l.toNat == 0 then .ok (a, id)
    else if vals.all (fun v => a.isClosed v) && openSizeWithin a id 0 16 > 0 then
      match substManyFastSmall a id vals 0 16 with
      | .error e => .error e
      | .ok (a1, _, some res) => .ok (a1, res)
      | .ok (a1, _, none) =>
        match substManyFastAux a1 id vals 0 {} {} with
        | .error e => .error e
        | .ok (a', res, _, _) => .ok (a', res)
    else
      match substManyFastAux a id vals 0 {} {} with
      | .error e => .error e
      | .ok (a', res, _, _) => .ok (a', res)

@[inline] def subst2Fast (a : Arena) (id v1 v0 : NodeId) : Except Error (Arena × NodeId) :=
  substManyFast a id #[v1, v0]

@[inline] def subst3Fast (a : Arena) (id v2 v1 v0 : NodeId) : Except Error (Arena × NodeId) :=
  substManyFast a id #[v2, v1, v0]

-- ---- Derived formers in the arena: `mkVecFast`, `mkFinFast`, `mkNthFast` ----

def mkVecFast (a : Arena) (l : Level) (elem len : NodeId) : Except Error (Arena × NodeId) := do
  let (a, s) ← a.mkSort l
  let (a, u) ← a.mkUnit l
  let (a, el2) ← liftFast a elem 2 0
  let (a, v1) ← a.mkVar 1
  let (a, sig) ← a.mkSigma el2 v1
  a.mkElimNat s u sig len

def mkFinFast (a : Arena) (len : NodeId) : Except Error (Arena × NodeId) := do
  let (a, s0) ← a.mkSort 0
  let (a, e0) ← a.mkEmpty 0
  let (a, u0) ← a.mkUnit 0
  let (a, v0) ← a.mkVar 0
  let (a, sm) ← a.mkSum u0 v0
  a.mkElimNat s0 e0 sm len

def mkNthFast (a : Arena) (l : Level) (elem len cs idx : NodeId) : Except Error (Arena × NodeId) := do
  let (a, v0) ← a.mkVar 0
  let (a, v1) ← a.mkVar 1
  let (a, v2) ← a.mkVar 2
  let (a, v3) ← a.mkVar 3
  let (a, z) ← a.mkZero
  let (a, el1) ← liftFast a elem 1 0
  let (a, el2) ← liftFast a elem 2 0
  let (a, el3) ← liftFast a elem 3 0
  let (a, el5) ← liftFast a elem 5 0
  -- motive
  let (a, mv1) ← mkVecFast a l el1 v0
  let (a, mf1) ← mkFinFast a v1
  let (a, mp1) ← a.mkPi mf1 el3
  let (a, motive) ← a.mkPi mv1 mp1
  -- base
  let (a, bv1) ← mkVecFast a l elem z
  let (a, bf1) ← mkFinFast a z
  let (a, bee) ← a.mkElimEmpty el3 v0
  let (a, bl1) ← a.mkLam bf1 bee
  let (a, base) ← a.mkLam bv1 bl1
  -- step
  let (a, sv1) ← a.mkSucc v1
  let (a, sv2) ← a.mkSucc v2
  let (a, stv) ← mkVecFast a l el2 sv1
  let (a, stf) ← mkFinFast a sv2
  let (a, fv2) ← a.mkFst v2
  let (a, snv2) ← a.mkSnd v2
  let (a, ap1) ← a.mkApp v3 snv2
  let (a, ap2) ← a.mkApp ap1 v0
  let (a, cs') ← a.mkCase el5 fv2 ap2 v0
  let (a, sl1) ← a.mkLam stf cs'
  let (a, step) ← a.mkLam stv sl1
  -- app (app (elimNat motive base step len) cs) idx
  let (a, en) ← a.mkElimNat motive base step len
  let (a, r1) ← a.mkApp en cs
  a.mkApp r1 idx

end Arena

end CoreKernel
