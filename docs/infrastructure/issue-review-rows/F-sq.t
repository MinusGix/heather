%% simp_named_lam
fn idn(x: Nat) → Nat { x }
theorem idl(x: Nat): idn(x) = x { Refl() }
theorem t(xs: List<Nat>): map(xs, |x| idn(x)) = map(xs, |x| x) { by simp(idl) }
%% simp_exists
fn idn(x: Nat) → Nat { match x { Zero => 0, Succ(k) => Succ(k) } }
theorem idl(x: Nat): idn(x) = x { match x { Zero => Refl(), Succ(k) => Refl() } }
theorem t(xs: List<Nat>): map(xs, |x| idn(x) + 1) = map(xs, |x| x + 1) { by simp(idl) }
%% simp_goalform
fn idn(x: Nat) → Nat { match x { Zero => 0, Succ(k) => Succ(k) } }
theorem idl(x: Nat): idn(x) = x { match x { Zero => Refl(), Succ(k) => Refl() } }
theorem t(a, b: Nat, p: a < b): idn(a) < idn(b) { by simp(idl) }
%% pipeline
struct Out { code: Nat, names: Nat }
inductive St { Leaf(w: Nat), Seq(a: St, b: St) }
fn emits(s: St, p, n: Nat) → Option<Out> { match s { Leaf(w) => if w <= 7 { Some(Out::mk(p + 1, n)) } else { None }, Seq(a, b) => match emits(a, p, n) { None => None, Some(c) => emits(b, c.code, c.names) } } }
theorem grows(s: St, p, n: Nat, c: Out, h: emits(s, p, n) = Some(c)): p <= c.code {
  match s { Leaf(w) => by ground(emits), Seq(a, b) => {
    have first: ∀ c: Out, emits(a, p, n) = Some(c) → p <= c.code := λ c h => grows(a, p, n, c, h);
    have second: ∀ q, m: Nat, ∀ c: Out, emits(b, q, m) = Some(c) → q <= c.code := λ q m c h => grows(b, q, m, c, h);
    by ground(emits, first, second) } } }
%% pipeline3
struct Out { code: Nat, names: Nat }
inductive St { Leaf(w: Nat), Seq(a: St, b: St) }
fn emits(s: St, p, n: Nat) → Option<Out> { match s { Leaf(w) => if w <= 7 { Some(Out::mk(p + 1, n)) } else { None }, Seq(a, b) => match emits(a, p, n) { None => None, Some(c) => emits(b, c.code, c.names) } } }
theorem grows(s: St, p, n: Nat): ∀ c: Out, emits(s, p, n) = Some(c) → p <= c.code {
  match s { Leaf(w) => λ c h => by ground(emits), Seq(a, b) => λ c h => {
    match emits(a, p, n) generalizing (h) { None => λ h => by ground(emits), Some(c1) => λ h => by ground(emits, grows(a, p, n, c1), grows(b, c1.code, c1.names, c)) } } } }
%% bv_shape
theorem t(x: u64, h: x < 8): x <= 7 { by bv_decide }
%% bv_eq
theorem t(x, y: u8): x & y = y & x { by bv_decide }
%% bv_mulcomm
theorem t(x, y: u64): x * y = y * x { by bv_decide }
%% bv_dist
theorem t(x, y, z: u64): x * (y + z) = x * y + x * z { by bv_decide }
%% bv_dist_ring
theorem t(x, y, z: u64): x * (y + z) = x * y + x * z { by ring }
%% bv_ring_mask
theorem t(x, y: u64): ((x * (y + 1)) & 255) = ((x * y + x) & 255) { by bv_decide }
%% bv_generic
theorem t(n: Nat, x, y: BitVec(n)): x & y = y & x { by bv_decide }
%% bv_mux
theorem t(c, a, b: u8): ((c & a) | (!c & b)) = (b ^ (c & (a ^ b))) { by bv_decide }
%% bv_shift
theorem t(x, k: u64): ((x >> k) << k) >> k = x >> k { by bv_decide }
%% bv_shift32
theorem t(x, k: u32): ((x >> k) << k) >> k = x >> k { by bv_decide }
%% bv_int
theorem t(x, y: u64, h: x < y): x.toNat() < y.toNat() { by bv_decide }
%% omega_word
theorem t(x, y: u64, h: x < y): (x + 1).toNat() <= y.toNat() { by omega }
%% omega_overflow
theorem t(x: u64): x < x + 1 { by omega }
%% bv_overflow
theorem t(x: u64): x < x + 1 { by bv_decide }
%% omega_shift
theorem t(g, l: u64, h: g.toNat() < 100, k: l.toNat() < 8): ((g << 3) | l).toNat() = 8 * g.toNat() + l.toNat() { by omega }
%% raise
fn double(x: u64) → u64 { x + x }
fn times256(x: u64) → u64 { double(double(double(double(double(double(double(double(x)))))))) }
theorem t(x: u64, h: x.toNat() < 256): times256(x).toNat() = 256 * x.toNat() { by omega }
%% raise_bv
fn double(x: u64) → u64 { x + x }
fn times256(x: u64) → u64 { double(double(double(double(double(double(double(double(x)))))))) }
theorem t(x: u64): times256(x) = x << 8 { by bv_decide }
