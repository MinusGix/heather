%% ground_inj
theorem t(x, y: Nat, h: Some(x) = Some(y)): x = y { by ground() }
%% ground_clash
theorem t(x: Nat, P: Sort, h: Some(x) = None): P { by ground() }
%% grind_clash
theorem t(x: Nat, P: Sort, h: Some(x) = None): P { by grind }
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
%% ground_max
theorem t(a, b: Nat): a <= max(a, b) { by ground(max) }
%% omega_max
theorem t(a, b: Nat): a <= max(a, b) { by omega }
%% omega_maxmin
theorem t(a, b, c: Nat, h: max(a, b) <= c): min(a, b) <= c { by omega }
%% omega_leb
theorem t(a, b: Nat, h: (leb(a, 8) && leb(b, 8)) = true): a <= 8 { by omega }
%% omega_leb1
theorem t(a, b: Nat, h: leb(a, 8) = true): a <= 8 { by omega }
%% ground_leb
theorem t(a, b: Nat, h: (leb(a, 8) && leb(b, 8)) = true): a <= 8 { by ground() }
%% omega_bool
theorem t(a, b: Nat, h: (a <= 8 && b <= 8) = true): a <= 8 { by omega }
