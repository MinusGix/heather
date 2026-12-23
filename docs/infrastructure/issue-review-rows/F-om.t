%% absurd
theorem t(a, b: Nat, xs: List<Nat>, h: a < b, g: b < a): xs = Nil { by omega }
%% disjgoal
theorem t(a, b: Nat): a < b ∨ b <= a { by omega }
%% disjhyp
theorem t(x, y, z: Nat, h: x < y ∨ x < z): x < y + z { by omega }
%% max
theorem t(a, b: Nat): a <= Nat::max(a, b) { by omega }
%% min
theorem t(a, b, c: Nat, h: c <= Nat::min(a, b)): c <= a { by omega }
%% divdiv
theorem t(n: Nat): n / 10 / 10 = n / 100 { by omega }
%% divmod
theorem t(n: Nat): n / 10 % 10 = n % 100 / 10 { by omega }
%% modmod
theorem t(n: Nat): n % 1000 % 100 % 10 / 1 = n % 10 { by omega }
%% ne
theorem t(a, b: Nat, h: a != b, g: a <= b): a < b { by omega }
%% ne2
theorem t(a, b: Nat, h: a ≠ b, g: a <= b): a < b { by omega }
%% goalne
theorem t(a, b: Nat, h: a < b): a ≠ b { by omega }
%% impl
theorem t(a, b: Nat, h: a < 3 → b < 5, g: a = 2): b < 6 { by omega }
%% iff
theorem t(a, b: Nat): a < b ↔ a + 1 <= b { by omega }
%% sub
theorem t(a, b: Nat, h: b <= a): a - b + b = a { by omega }
%% ex
theorem t(a: Nat, h: ∃ k: Nat, a = k + 3): 2 < a { by omega }
%% conj
theorem t(a, b: Nat, h: a < b ∧ b < 5): a < 4 ∧ a <= b { by omega }
%% not
theorem t(a, b: Nat, h: ¬(a < b)): b <= a { by omega }
%% lenlist
theorem t(xs: List<Nat>, w: Nat): w <= w + len(xs) { match xs { Nil => by omega, Cons(_, _) => by omega } }
%% def_open
fn dist(a, b: Nat) → Nat { (b + 4 - a) % 4 }
theorem t(a, b: Nat): dist(a, b) < 4 { by omega }
%% dvd
theorem t(a: Nat, h: a % 6 = 0): a % 3 = 0 { by omega }
%% parity
theorem t(a, b: Nat): 2 * a ≠ 2 * b + 1 { by omega }
%% nightmare
theorem t(x, y: Nat, a: 27 <= 11 * x + 13 * y, b: 11 * x + 13 * y <= 45, c: 7 * x <= 4 + 9 * y, d: 9 * y <= 7 * x + 10): Empty { by omega }
%% gap
theorem t(x, y: Nat, a: 3 * x = 5 * y + 1, b: x < 7, c: 2 < x): Empty { by omega }
%% args
theorem t(a, b: Nat, h: a < b): a <= b { by omega(h) }
%% prodatom
theorem t(a, b, k: Nat, h: a = k * (k + 1)): a + 1 = k * (k + 1) + 1 { by omega }
%% fnatom
theorem t(f: Nat → Nat, k: Nat, h: f(k) < 3): f(k) + 1 < 4 { by omega }
%% guard
theorem t(a, b: Nat, h: (a.leb(8) && b.leb(8)) = true): a <= 8 { by omega }
%% guard2
theorem t(a, b: Nat, h: Nat::leb(a, 8) = true): a <= 8 { by omega }
%% intt
theorem t(a, b: Int, h: a <= b): a <= b + 1 { by omega }
%% intsub
theorem t(a, b: Int): a - b + b = a { by omega }
%% intiLe
theorem t(a, b: Int, h: iLe(a, b)): iLe(a, b) { by omega }
%% intring
theorem t(a, b: Int): a + b = b + a { by ring }
%% counterex
theorem t(a, b: Nat, h: a <= b): a < b { by omega }
%% lambda
theorem t: ∀ a, b: Nat, a < b → a <= b { λ a b h => by omega }
%% matchpat
theorem t(n: Nat, h: (match n { Zero => true, Succ(_) => false }) = true): n = 0 { by omega }
%% natmatchguard
theorem t(n, half, mag: Nat, nz: 0 < n, ok: (match n { Zero => true, Succ(_) => Nat::leb(half, mag) }) = true): half <= mag { by omega }
%% ifgoal
theorem t(b: Bool): (if b { 1 } else { 2 }) < 3 { by omega }
%% bigcoef
theorem t(a: Nat, h: a < 18446744073709551616): (a + 18446744073709551616) % 18446744073709551616 = a { by omega }
