# What makes a line long

Minus, 25 December: "Many of the long calls are due to questionable design, lack of automation, and so on. So yeah find what makes it very long etc."

After [the layout](layout-design.md), 10,892 lines are still longer than 200 characters. 4,296 are in `lib/x86`, translated from Rattle, and 722 in `lib/c0`. This page is about the other 5,874, the ones written in Heather. Below is what makes them long, the most frequent first.

**How it was counted.** A small script reads the calls and brackets of each line. A reason counts for a line if it covers a good part of it, mostly 40%. A line can have several. 622 have none of these. Most of them are calls in calls. The numbers are good for an order, and not to the last digit. Where it says *tried*, the shorter form checks.

## What to do first

These three need no thought about any single proof, so a script can do them, and the checker says where one was wrong:

1. **Take the types off lambdas.** 15,498 lambdas in 900 files have them. In 40 random long lines, 37 checked without.
2. **Braces for parameters that nobody fills in.** 76 parameters get `_` in nine of ten calls, 4,987 times together. `both_true(_, _, h)` alone stands there 443 times.
3. **`(a, b, c)` for `(a, (b, c))`.** It is the same term, 2,103 times in 234 files.

Then the proofs with `trans`, `along` and `mapped` (1, 2 and 8). They are the largest group, and five of the seven that I tried became one `by rw(…)` or `by ground(…)`.

## The twenty reasons

### 1. Steps of an equation inside of each other: 1,077

`p.trans(q.trans(r))`, with nothing that says what stands between the steps. [ring.hthr](../../lib/std/data/bitvec/ring.hthr), 209 characters:

```heather
nchain(BitVec::toNat_add_mod(a, b), nchain(nunder(λ(v: ℕ) => mod(v, pow(2, n)), binary(add, a.toNat(), mod(x, pow(2, n)), b.toNat(), mod(y, pow(2, n)), p, q)), nflip(add_mod(x, y, pow(2, n), pow_two_pos(n)))))
```

*Tried,* 82 characters. Where a reader wants to see the steps, `calc`.

```heather
by rw(BitVec::toNat_add_mod(a, b), p, q, add_mod(x, y, pow(2, n), pow_two_pos(n)))
```

### 2. A fact moved along an equation by hand: 969

`along`, `carry`, `eq_subst_l`, `eq_subst_r`, `J`: the place that changes is written as a function. [right.hthr](../../lib/std/memory/heap/right.hthr):

```heather
eq_subst_l(λ(n: ℕ) => P < n, s.region.rows_is, s.page_low(p, k))
```

*Tried:* `by ground(s.region.rows_is, s.page_low(p, k))`. In a block, `rw(h) in p;`.

### 3. Types on lambdas: 959

As `λ(n: ℕ) =>` above. What stands around the lambda nearly always says the type. A script can take them off.

### 4. A call with eight or more arguments: 947

[walk.hthr](../../lib/native/optimize/walk.hthr):

```heather
made_allowed_is(p, t, w, new.vals, works(new.vals), o, ns, vs, g, G2, holds_later(p, g, e2.vals, new.vals, grows_with(e2, gives(o), compute(o)(vs)), G2, h2), held, old.fst);
```

*Tried* on 15 long lines: the checker finds 47 of their 201 arguments by itself, and with `_` for those the lines are 15% shorter. So a part of it is missing braces, and most is design: what always goes together, such as `p`, `g`, `G2` and `held` here, can be a structure with a name, or the parameters of a namespace.

### 5. A constructor with many fields and no names: 693

[select.hthr](../../lib/native/machine/select.hthr). Which one is the code?

```heather
Sent::mk(and_then(and_then(Spread::whole(m, answer_width(m)), has_answers(m, at_(0), n)), r.ok), c.code ++ r.code, Spread::lane_moves(c.at_, base, count)(0) ++ r.moves, r.next)
```

`Sent { ok: …, code: …, moves: …, next: … }`, which can have a line for each field.

### 6. Four or more lambdas in one another: 689

Mostly a proof by cases that is written as a function, with what it proves as its first lambda. [built_in_right.hthr](../../lib/native/owning/proofs/built_in_right.hthr):

```heather
λ _ => by_path([i, ..c], [0], λ x => on_side(x, Cell::node(last), Cell::none) = built(last)([i, ..c]) → Built(last, at_, b, [i, ..c]), λ e _ => Built::root(e), λ _ h => Built::gone(h)),
```

`match h: … { … }` finds what it proves by itself, and each case has a line.

### 7. `_` for an argument: 670

[finished.hthr](../../lib/native/machine/finished.hthr):

```heather
both_hold(_, _, a.fst, both_hold(_, _, untouched_both(p, _, _, from_word_untouched(p, ps)(n, Succ(k), c.fst), from_word_untouched(p, qs)(l, j, c.snd)), ih(n, Succ(k), l, j, b.snd)))
```

`{ a, b: Bool }` in the theorem, and it is `both_hold(a.fst, …)` everywhere. In `lib/` without x86, `_` is an argument 42,522 times.

### 8. An equation inside of a function: 603

`map_eq`, `mapped`, `cong`, `cong_fn`, `under`: the function around the place is written out, though it stands in the goal. [linked.hthr](../../lib/native/object/linked.hthr), 184 characters:

```heather
map_eq(λ(b: Bool) => if b { la.add(BitVec::ofNat(z.value)) } else { address_in(la, ys)(y.name) }, _, _, not_among(z.name, ys)(not_true(_, t.fst), y, later)).trans(ih(t.snd, y, later)),
```

*Tried,* 96 characters:

```heather
by ground(address_in, not_among(z.name, ys)(not_true(_, t.fst), y, later), ih(t.snd, y, later)),
```

### 9. A table of numbers: 532

517 of them are the lexer's table in [steps.hthr](../../lib/heather/syntax/steps.hthr), which nobody reads. But 55 lists of numbers in `lib/` are texts, for example in [solver.hthr](../../lib/std/tactic/arith/cutsat/solver.hthr):

```heather
Unknown([99, 117, 116, 115, 97, 116, 58, 32, 115, 112, 108, 105, 116, …])      // b"cutsat: split budget exhausted on integer gap"
```

### 10. Long paths of names: 487

[outline.hthr](../../lib/native/owning/outline.hthr), where 48 of 182 characters are paths:

```heather
λ ways n j => on_side(is_ref(u), [does(Places::Op::lend(n, j, Places::at_or(ways, Places::Way::write)(0))), ..ih(Places::Short::tail(ways), Succ(n), Succ(j))], ih(ways, Succ(n), j)),
```

A function on the type itself has no path, `ways.tail()` ([[names-into-namespaces]]). In `lib/x86` this is the first reason, in 2,378 of its lines and those of `lib/c0`.

### 11. Laws of arithmetic by name: 444

[rat.hthr](../../lib/std/num/rat.hthr), 205 characters:

```heather
scale_unit(pow(2, b), pow(2, n + b).pred(), pow(2, n).pred(), nchain(nunder(mul(pow(2, b)), power_den(n)), nchain(mul_comm(pow(2, b), pow(2, n)), nchain(nflip(pow_add(2, n, b)), nflip(power_den(n + b))))))
```

*Tried,* 120 characters. For others, `omega`, `ring` or `linarith` may be enough.

```heather
scale_unit(pow(2, b), pow(2, n + b).pred(), pow(2, n).pred(), by rw(power_den, power_den, pow_add, mul_comm(pow(2, b))))
```

### 12. Parts without a name: 383

[loops_right.hthr](../../lib/native/owning/proofs/loops_right.hthr):

```heather
not_both(_, code_few(A.does_, A.asks, A.one, A.few, [us, ..outs], Table::push_all(us)(ts), body)(push_vals(us)(ts, e, v), _, _, _, r.proof.fst, out.proof.proof.snd), out.proof.proof.fst),
```

`have ⟨_, _, stops, few⟩ := out;` before it, or a structure whose fields have names.

### 13. Operators and `if` as functions: 315

`rmul(radd(x, y), z)` for numbers that have `+` and `*`, `one_of(c, x, y)` for `if c { x } else { y }`, `leb(a, b)` for `a <= b`. [range.hthr](../../lib/native/optimize/range.hthr):

```heather
one_of(leb(a.hi + b.hi, sub(pow(2, n), 1)), Range::mk(a.lo + b.lo, a.hi + b.hi), one_of(leb(pow(2, n), a.lo + b.lo), Range::mk(sub(a.lo + b.lo, pow(2, n)), sub(a.hi + b.hi, pow(2, n))), all(n)))
```

As I'd write it (not tried, and the proofs about it speak of `one_of`):

```heather
if a.hi + b.hi <= 2 ^ n - 1 {
    Range { lo: a.lo + b.lo, hi: a.hi + b.hi }
} else if 2 ^ n <= a.lo + b.lo {
    Range { lo: a.lo + b.lo - 2 ^ n, hi: a.hi + b.hi - 2 ^ n }
} else {
    all(n)
}
```

### 14. The terms of a step written out: 301

`rle_trans(x, y, z, p, q)` where `p` and `q` say what `x`, `y` and `z` are. This line in [creal_lipschitz.hthr](../../lib/std/num/creal_lipschitz.hthr) has 416 characters, and the proofs in it are the four short ones at its end:

```heather
rle_trans(rmul(l, rsub(a, b).abs()), rmul(l, errsum(i, j)), errsum(m, n), rmul_le_mono_l(rsub(a, b).abs(), errsum(i, j), l, d, p), le_of_same_of_le(rmul(l, errsum(i, j)), …
```

`p.trans(q)`, or a `calc`, which shows the same terms once each and below each other.

### 15. A step that is a theorem of its own: 177

A `have` or `let` that takes a value `c` and `… = c`, only to `match` on it. [thin.hthr](../../lib/native/optimize/thin.hthr):

```heather
let on: (c: Bool) → one_of(same(m, k), true, same(m, n)) = c → At(g, one_of(c, Some(n), None), Value::mk(u, v.fst)) → At(g, one_of(c, Some(n), None), to) := λ c => match c {
```

`match e: same(m, k) || same(m, n) { … }` keeps the equation, so nothing has to be said before (not tried).

### 16. The same term again and again: 166

[table_right.hthr](../../lib/native/owning/proofs/table_right.hthr) has `near_of(row_at(t, up(k, r)))` three times in one claim, and gives it a name just below:

```heather
Home(all_of_one(near_of(row_at(t, up(k, r))), homes(k, near_of(row_at(t, up(k, r))))), homes(k, near_of(row_at(t, up(k, r)))), i, is_all_of(k, facts(k, t), r, i), not_in(facts(k, t), r, i))
```

A claim can begin with `let xs := …;` too.

### 17. Tuples in tuples: 133

[growing_in_program.hthr](../../lib/native/owning/growing_in_program.hthr):

```heather
(has_growing_grow(parts, h), (has_growing_at(parts, h), (has_space_new(parts, h), (has_growing_put(parts, h), ()))))
```

*Tried:* `(has_growing_grow(parts, h), has_growing_at(parts, h), has_space_new(parts, h), has_growing_put(parts, h), ())` is the same term. A script can write it.

### 18. `Refl()` for what computes: 133

[parse_numbers.hthr](../../examples/compiler-sketch/parse_numbers.hthr):

```heather
⟨b"[", n.decimal() ++ others_written(rest), b"]", Refl(), ⟨[], Refl(), Refl()⟩, Inr(⟨n.decimal(), others_written(rest), Refl(), written_number(n), written_others(rest)⟩), ⟨[], Refl(), Refl()⟩⟩,
```

`by ground` finds the witnesses of an `∃` by now, where a fact speaks of them. A parameter that is always `Refl()` can have that as its default.

### 19. A field or a parameter that is a long statement: 115

[control_drawn.hthr](../../lib/native/owning/proofs/control_drawn.hthr):

```heather
one: (vs: Vals(us)) → (t: Places::State) → (x: Vals(us) ∨ Left(outs)) → head(vs, t) → Reached(Places::Runs(L, b), t0, t) → round(vs, x) → Round(L, b, ls, ends, g, s, outs, us, head, t)(x),
```

The formatter breaks a claim like this at its arrows, but only below the head of a theorem.

### 20. A statement in a definition: 98

`lib/std/sys/os/linux/x86_64/io.hthr` (now retired; preserved at `legacy-final-2026-12`):

```heather
(read_gpr(Rax, at.gprs) = BitVec::ofNat(1)) ∧ (read_gpr(Rdi, at.gprs) = fd) ∧ (read_gpr(Rdx, at.gprs).toNat() = bytes.len()) ∧ LinuxWritesFrom(io, at.memory, read_gpr(Rsi, at.gprs), bytes),
```

The same as 19.

## For the formatter

19 and 20, and the types of the steps in 15, could follow the rule for claims: a line for each part from 120 characters on. That is about 390 of the 5,874 lines. For the others a break wouldn't help a reader.
