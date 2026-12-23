%% rw_pred
theorem t(P: Nat → Sort, a, b: Nat, h: a = b, p: P(a)): P(b) { by rw(h) }
%% rw_then_pred
theorem t(P: Nat → Sort, a, b: Nat, h: a = b, p: P(a)): P(b) { by rw_then(-h, p) }
%% rw_then_le
theorem t(a, b, c: Nat, h: a = b, p: a <= c): b <= c { by rw_then(-h, p) }
%% rw_every
theorem t(f, g: Nat → Nat, a: Nat, h: ∀ x: Nat, f(x) = x): g(f(f(f(a)))) = g(a) { by rw(h) }
%% rw_every3
theorem t(f, g: Nat → Nat, a: Nat, h: ∀ x: Nat, f(x) = x): g(f(f(f(a)))) = g(a) { by rw(h, h, h) }
%% simp_every
theorem t(f, g: Nat → Nat, a: Nat, h: ∀ x: Nat, f(x) = x): g(f(f(f(a)))) = g(a) { by simp(h) }
%% rw_occ
theorem t(f: Nat → Nat → Nat, a, b: Nat, h: a = b, p: f(a, b) = 0): f(a, a) = 0 { by rw_then((h, 2), p) }
%% rw_binder
theorem t(f, g: Nat → Nat, a, b: Nat, h: a = b): (λ x: Nat => f(x) + a) = (λ x: Nat => f(x) + b) { by rw(h) }
%% rw_ih
inductive T { L, N(a: T, b: T) }
fn idr(t: T) → T { match t { L => L, N(a, b) => N(idr(a), idr(b)) } }
theorem ok(t: T): idr(t) = t { match t { L => Refl(), N(a, b) => by rw(ok(a), ok(b)) } }
%% ground_ih
inductive T { L, N(a: T, b: T) }
fn idr(t: T) → T { match t { L => L, N(a, b) => N(idr(a), idr(b)) } }
theorem ok(t: T): idr(t) = t { match t { L => Refl(), N(a, b) => by ground(idr, ok(a), ok(b)) } }
%% rw_words
fn widened(x: BitVec(64)) → BitVec(64) { BitVec::ofNat(BitVec::toNat(x)) }
theorem self(x: BitVec(64)): widened(x) = x { by bv_decide }
theorem t(a, b: BitVec(64)): widened(widened(a) + widened(b)) = a + b { by rw(self(widened(a) + widened(b)), self(a), self(b)) }
%% simp_cond
theorem t(f: Nat → Nat, h: ∀ x: Nat, x < 5 → f(x) = x, a: Nat, l: a < 5): f(a) + 1 = a + 1 { by simp(h) }
%% ground_cond
theorem t(f: Nat → Nat, h: ∀ x: Nat, x < 5 → f(x) = x, a: Nat, l: a < 5): f(a) + 1 = a + 1 { by ground(h) }
%% ground_cond2
theorem t(f: Nat → Nat, h: ∀ x: Nat, x < 5 → f(x) = x, a: Nat, l: a < 4): f(a + 1) = a + 1 { by ground(h) }
%% simp_reg
fn dbl(x: Nat) → Nat { x + x }
theorem dbl0: dbl(0) = 0 { Refl() }
theorem lawy(f: Nat → Nat, x: Nat): dbl(0) + f(x) = f(x) { by simp }
%% simp_under_lambda
theorem t(xs: List<Nat>, f: Nat → Nat, h: ∀ x: Nat, f(x) = x): map(λ x => f(x), xs) = map(λ x => x, xs) { by simp(h) }
%% simp_unfold
fn sq(x: Nat) → Nat { x * x }
theorem t(a: Nat): sq(a) = a * a { by simp(sq) }
%% simp_goal_ne_eq
theorem t(f: Nat → Nat, h: ∀ x: Nat, f(x) = x, a: Nat, p: a < 3): f(a) < 3 { by simp(h) }
%% ground_goal_lt
theorem t(f: Nat → Nat, h: ∀ x: Nat, f(x) = x, a: Nat, p: a < 3): f(a) < 3 { by ground(h) }
%% ground_then
theorem t(P: Nat → Sort, a, b: Nat, h: a = b, p: P(a)): P(b) { by ground(then = p) }
%% ground_pred
theorem t(P: Nat → Sort, a, b: Nat, h: a = b, p: P(a)): P(b) { by ground() }
%% rw_setoid
import std::algebra;
theorem t<K: CommRing>(a, b, c: K, h: a ≈ b): a + c ≈ b + c { by rw(h) }
