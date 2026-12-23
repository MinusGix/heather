%% ring_opaque
theorem t(f: Nat → Nat, k: Nat): 2 * (f(k) + 1) = 2 * f(k) + 2 { by ring }
%% ring_opaque_rec
fn tri(n: Nat) → Nat { match n { Zero => 0, Succ(k) => tri(k) + Succ(k) } }
theorem t(k: Nat): 2 * (tri(k) + 1) = 2 * tri(k) + 2 { by ring }
%% ring_word
theorem t(x, y: u64): (x + y) * (x + y) = x * x + (x * y + x * y) + y * y { by ring }
%% ring_word_n
theorem t(n: Nat, x, y: BitVec(n)): x + y = y + x { by ring }
%% ring_hyp_nat
theorem t(a, b: Nat, h: a = b): a * a = b * b { by ring(h) }
%% ring_int_hyp
theorem t(a, b, c: Int, h: a = b): a * c = c * b { by ring(h) }
%% int_ring_atoms
theorem t(f: Int → Int, a: Int): f(a) + a = a + f(a) { by ring }
%% lin_nat
theorem t(a, b, c: Nat, h: a <= b, g: b <= c): a <= c { by linarith }
%% lin_rat
theorem t(a, b, c: Rat, h: a <= b, g: b < c): a < c { by linarith }
%% lin_order_only
theorem t<K: Order>(a, b, c: K, h: a <= b, g: b <= c): a <= c { by linarith }
%% lin_absurd
theorem t<K: OrderedRing>(a, b: K, P: Prop, h: a < b, g: b < a): P { by linarith }
%% lin_absurd2
theorem t<K: OrderedRing>(a, b: K, h: a < b, g: b < a): Empty { by linarith }
%% nlin
theorem t<K: OrderedRing>(x, y: K): x * y + x * y <= x * x + y * y { by linarith }
%% nlin_hint
theorem t<K: OrderedRing>(x, y: K): x * y + x * y <= x * x + y * y { by linarith(K.square_nonneg(x - y)) }
%% prodpos
theorem t<K: OrderedRing>(x, y: K, h: 0 <= x, g: 0 <= y): 0 <= x * y { by linarith }
%% denom
theorem t<K: OrderedField>(x, d: K, h: 0 < d, g: x * d <= d): x <= 1 { by linarith }
%% grind_basic
theorem t(f: Nat → Nat, a, b: Nat, h: a = b): f(a) = f(b) { by grind }
%% grind_chain
theorem t(f: Nat → Nat, a, b, c: Nat, h: f(a) = b, g: f(b) = c): f(f(a)) = c { by grind }
%% grind_inj
theorem t(x, y: Nat, h: Some(x) = Some(y)): x = y { by grind }
%% grind_clash
theorem t(x: Nat, P: Prop, h: Some(x) = None): P { by grind }
%% grind_lemma
theorem t(f: Nat → Nat, h: ∀ n: Nat, f(f(n)) = f(n), a: Nat): f(f(f(a))) = f(a) { by grind }
%% grind_or
theorem t(f: Nat → Nat, a, b, c: Nat, h: a = b ∨ a = c, g: a ≠ b): f(c) = f(a) { by grind }
%% grind_and
theorem t(a, b, c: Nat, h: a = b ∧ b = c): a = c { by grind }
%% grind_ne
theorem t(a, b, c: Nat, h: a ≠ b, g: b = c): a ≠ c { by grind }
%% grind_named
theorem t(xs, ys, zs: List<Nat>, h: append(ys, zs) = xs): append(append(xs, ys), zs) = append(xs, xs) { by grind(append_assoc) }
%% grind_fnsym
theorem t(f, g: Nat → Nat, a: Nat, h: f = g): f(a) = g(a) { by grind }
%% grind_false
theorem t(a, b: Nat, h: a = b, g: a ≠ b): Empty { by grind }
%% ground_inj
theorem t(x, y: Nat, h: Some(x) = Some(y)): x = y { by ground() }
%% ground_clash
theorem t(x: Nat, P: Prop, h: Some(x) = None): P { by ground() }
%% ground_or
theorem t(f: Nat → Nat, a, b, c: Nat, h: a = b ∨ a = c, g: a ≠ b): f(c) = f(a) { by ground() }
%% ground_lemma
theorem t(f: Nat → Nat, h: ∀ n: Nat, f(f(n)) = f(n), a: Nat): f(f(f(a))) = f(a) { by ground(h) }
%% ground_if
theorem t(b: Bool): 1 <= (if b { 1 } else { 2 }) { by ground() }
%% ground_append
theorem t(xs, ys, zs: List<Nat>, h: append(ys, zs) = xs): append(append(xs, ys), zs) = append(xs, xs) { by ground(append_assoc) }
%% ground_absurd_nat
theorem t(a, b: Nat, xs: List<Nat>, h: a < b, g: b < a): xs = Nil { by ground() }
%% ground_disj
theorem t(a, b: Nat): a < b ∨ b <= a { by ground() }
%% ground_iff
theorem t(a, b: Nat): a < b ↔ a + 1 <= b { by ground() }
%% ground_impl
theorem t(a, b: Nat, h: a < 3 → b < 5, g: a = 2): b < 6 { by ground() }
%% ground_conj
theorem t(a, b: Nat, h: a < b ∧ b < 5): a < 4 ∧ a <= b { by ground() }
%% ground_pickarg
fn pick(n: Nat, a, b: Nat) → Nat { if n <= 3 { a } else { b } }
theorem t(n, a, k: Nat, h: k <= pick(n, a, a)): k <= a { by ground(pick) }
