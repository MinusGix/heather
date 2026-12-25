# How code is laid out

Minus, after reading [hgrep.hthr](../../examples/world/hgrep.hthr): "I will eventually make the formatting consistent!!!!" And on these rules, on 25 December: "Formatter can be more important than custom positioning of code, as most code is read."

So `heather fmt` decides, and not whoever wrote the code. All rules are in `crates/syntax-v2/src/next.rs`. `library_round_trip` tests them on all of `lib/`: they change no program and no comment, and a second pass changes nothing.

**What an author still decides:** blank lines, and breaks inside of a type, a claim or an expression, such as a list with an instruction on each line. A head with a comment in it stays as it is.

120 characters is the longest line that the formatter leaves alone.

## Heads

**A head that fits is one line,** also if its author broke it. If it doesn't fit, what is longer breaks first: the parameters, or the claim.

**In a theorem** the parameters break by what they are. Values share a line, and so do plain facts about one of them. Every other fact has its own line. The order stays ([chinese.hthr](../../lib/std/number/chinese.hthr)):

```heather
theorem chinese_unique(
    { m, n: ℕ },
    h: Coprime(m, n),
    { x, y: ℕ },
    left: x % m = y % m,
    right: x % n = y % n,
): x % (m * n) = y % (m * n) {
```

**In a function** each parameter has a line, since its result says too little about which ones belong together. `x, y: ℕ` is one parameter ([main.hthr](../../lib/std/world/main.hthr)):

```heather
fn run<R: Fetch, W: Write, E: Write, X: Type>(
    program: Program<Input<R>, Buffered<W>, E, X>,
    name: Text,
    input: R,
    out: &mut W,
    errors: &mut E,
    others: &mut X,
) → u8 {
```

**The `{` ends the line of what the head gives or claims,** as in both above. If that has several lines, or stands below the head, the `{` has a line of its own, so that the body doesn't run into it ([sums.hthr](../../lib/std/algebra/ring/sums.hthr)):

```heather
theorem sum_swap(m, n: ℕ, f: (i: ℕ) → i < m → (j: ℕ) → j < n → K):
    ∑ i < m, ∑ j < n, f(i, _, j, _) ≈ ∑ j < n, ∑ i < m, f(i, _, j, _)
{
```

A block in a claim doesn't count, so `theorem t: { let n := two(); n = 2 } {` ends with `} {` if the block is open.

## Chains

**A claim that is still too long below its head has a line for each of its parts.** It breaks at the sign that binds most loosely, so never `P ↔ Q` and `∧ R` on two lines. What stands under a `∀` stays with it. The parts after the first one are one step further in ([things_later.hthr](../../lib/native/owning/proofs/things_later.hthr)):

```heather
theorem linux_since(k: Lent, a: Value, c: LinuxCall):
    (v: Vals(c.params()))
        → All_since(k, a, listed(c.params())(v))
        → All_since(k, a, returned(c.ways())(c.done()(v)).snd)
{
```

**So has any other statement that is too long for its line,** in the type of a field, a parameter or a step, and in a definition. Its first part stays on the line ([thin.hthr](../../lib/native/optimize/thin.hthr)):

```heather
thin: (cs: Table<Line>)
    → (w: Choices(outs))
    → LooseIs(D, outs, us, InLine(outs, us, cs, old), w, s.thin(cs)(w)),
```

After a step's statement of several lines, `:=` begins a line, as `{` does after a claim. So the proof is no further in than any other ([steps.hthr](../../lib/std/memory/store/steps.hthr)):

```heather
have parts: ¬(r.home(i + 1, inside) = 0)
    ∧ r.home(i + 1, inside) <= i + 1
:= match r.goes_back_or_not(i, inside) {
    Inl(yes) => yes.right,
    Inr(no) => false_elim(clash(Eq::trans(no.left, back))),
};
```

Not between the brackets of a call. The signs are `→`, `↔`, `∨`, `||`, `∧`, `&&` and `×`. If an author breaks a chain of them at one place, it breaks at each, with the sign in front.

## Bodies

**A body leaves the line of its head** if both together are too long, or if the head has several lines ([chinese.hthr](../../lib/std/number/chinese.hthr)):

```heather
theorem moduli_product_cons(x: ℕ × ℕ, rest: List<ℕ × ℕ>): moduli_product([x, ..rest]) = x.snd * moduli_product(rest) {
    Refl()
}
```

**A step that is too long goes on below its `:=`,** and an arm below its `=>`. If it fits, it is one line, also if its author broke it there ([terminal.hthr](../../lib/std/world/terminal.hthr)):

```heather
have says: T.said(ask(terminal, question).snd) = T.said(terminal) ++ [Said::shown(question)] ++ Said::answer(ask(terminal, question).fst) :=
    ask_says(terminal, question);
```

**If one branch of an `if` is open, all are.**

## Brackets

**If something follows a block, everything in these brackets has its own line.** A block that comes last stays where it is, `f(x, λ y => {` ([copy_lines.hthr](../../lib/std/world/copy_lines.hthr)):

```heather
(Source::induct(
    Prints,
    λ found later out => {
        …
    },
    found,
))(out)
```

Minus: "Ideally we shouldn't be doing this weird wrapped function invocation anyway."

**A comma after the last item** if each has a line of its own, and none otherwise. Never one after `..rest`.

## Small ones

- A blank line below the heading of a section, `// # …`. Without it, the next comment looks like a part of the heading.
- `f(x).left`, and not `(f(x)).left`.
- `_ = b := h` in a `calc`, and not `= b := h`.

## What no rule changes

A long call with calls in it stays long:

```heather
chinese_unique(coprime_moduli_product(y.snd, rest, first), same(y, mem_head(y, rest)), chinese_list_unique(rest, others, λ x later => same(x, mem_cons(x, y, rest, later))))
```

A formatter can cut this anywhere, and it won't read better. [What makes a line long](long-lines.md) has the twenty most frequent reasons, with what would help.
