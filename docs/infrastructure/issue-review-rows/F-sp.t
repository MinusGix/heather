%% rw_binder
theorem t(f: Nat → Nat, a, b: Nat, h: a = b): (λ (x: Nat) => f(x) + a) = (λ (x: Nat) => f(x) + b) { by rw(h) }
%% rw_binder_ground
theorem t(f: Nat → Nat, a, b: Nat, h: a = b): (λ (x: Nat) => f(x) + a) = (λ (x: Nat) => f(x) + b) { by ground() }
%% simp_named_lam
fn idn(x: Nat) → Nat { x }
theorem idl(x: Nat): idn(x) = x { Refl() }
theorem t(xs: List<Nat>): map(|x| idn(x), xs) = map(|x| x, xs) { by simp(idl) }
%% simp_named_cond
fn cap(x: Nat) → Nat { if x < 5 { x } else { 5 } }
theorem capl(x: Nat, h: x < 5): cap(x) = x { by ground(cap) }
theorem t(a: Nat, l: a < 5): cap(a) + 1 = a + 1 { by simp(capl) }
%% cases_opt
fn run(n: Nat, x: Option<Nat>) → Option<Nat> { match x { None => None, Some(k) => if k < n { Some(k) } else { None } } }
theorem t(n: Nat, x: Option<Nat>, c: Nat, h: run(n, x) = Some(c)): c < n { by ground(run) }
%% cases_opt2
fn run(n: Nat, x: Option<Nat>) → Option<Nat> { match x { None => None, Some(k) => if k < n { Some(k) } else { None } } }
theorem t(n: Nat, x: Option<Nat>, c: Nat, h: run(n, x) = Some(c)): x = Some(c) { by ground(run) }
%% pipeline
struct Out { code: Nat, names: Nat }
inductive St { Leaf(w: Nat), Seq(a: St, b: St) }
fn emits(s: St, p, n: Nat) → Option<Out> { match s { Leaf(w) => if w <= 7 { Some(Out::mk(p + 1, n)) } else { None }, Seq(a, b) => match emits(a, p, n) { None => None, Some(c) => emits(b, c.code, c.names) } } }
theorem grows(s: St, p, n: Nat, c: Out, h: emits(s, p, n) = Some(c)): p <= c.code {
  match s { Leaf(w) => by ground(emits), Seq(a, b) => match one: emits(a, p, n) { None => by ground(emits), Some(c1) => by ground(emits, grows(a, p, n, c1), grows(b, c1.code, c1.names, c)) } } }
%% pipeline2
struct Out { code: Nat, names: Nat }
inductive St { Leaf(w: Nat), Seq(a: St, b: St) }
fn emits(s: St, p, n: Nat) → Option<Out> { match s { Leaf(w) => if w <= 7 { Some(Out::mk(p + 1, n)) } else { None }, Seq(a, b) => match emits(a, p, n) { None => None, Some(c) => emits(b, c.code, c.names) } } }
theorem grows(s: St, p, n: Nat, c: Out, h: emits(s, p, n) = Some(c)): p <= c.code {
  match s { Leaf(w) => by ground(emits), Seq(a, b) => by ground(emits, λ c1 => grows(a, p, n, c1), λ c1 => grows(b, c1.code, c1.names, c)) } }
%% wcl
fn wcl(xs: List<Nat>) → Nat { match xs { Nil => 0, Cons(b, r) => if b = 10 { wcl(r) + 1 } else { wcl(r) } } }
theorem t(b: Nat, r: List<Nat>): wcl(Cons(b, r)) <= wcl(r) + 1 { by ground(wcl) }
%% ends_into
theorem ends_into(ra, rb, lo, hi, r: u64, ends: (ra = lo ∧ rb = hi) ∨ (ra = hi ∧ rb = lo), m: r = ra ∨ r = rb): r = lo ∨ r = hi { by ground() }
%% ends_into_nat
theorem ends_into(ra, rb, lo, hi, r: Nat, ends: (ra = lo ∧ rb = hi) ∨ (ra = hi ∧ rb = lo), m: r = ra ∨ r = rb): r = lo ∨ r = hi { by ground() }
%% injsubst
theorem t(P: Nat → Sort, x, c: Nat, same: Some(x) = Some(c), p: P(x)): P(c) { by ground() }
%% some_none_known
theorem t(P: Sort, c: Nat, same: (None: Option<Nat>) = Some(c)): P { match same {} }
%% bmask
theorem t(j: u64, h: j.toNat() < 4): ((j + 1) & 3).toNat() = (j.toNat() + 1) % 4 { by omega }
%% bmask_g
theorem t(j: u64, h: j.toNat() < 4): ((j + 1) & 3).toNat() = (j.toNat() + 1) % 4 { by ground() }
%% bmask_bv
theorem t(j: u64): ((j + 1) & 3) = (j + 1) % 4 { by bv_decide }
%% bsub
theorem t(i, j: u64, h: j.toNat() < 4, g: i.toNat() < 4): ((j - i) & 3).toNat() = (j.toNat() + 4 - i.toNat()) % 4 { by omega }
