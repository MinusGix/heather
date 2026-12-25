# How code is laid out: rules to choose from

Minus, after reading [hgrep.hthr](../../examples/world/hgrep.hthr): "I will eventually make the formatting consistent!!!!"

**Why it isn't today.** `heather fmt` keeps every line break that the author made, and never makes one. So the same thing looks as its author left it. In `lib/std` and `lib/native`, 31,286 of 269,198 lines are longer than 120 characters, and 12,414 longer than 200. Of about 21,500 theorems, 87 have their parameters on several lines.

**What is here.** Eight rules to choose from, each with code from a real file. All are built, and tested on the whole library: they change no program, and a second pass changes nothing. `heather fmt` doesn't follow them yet, because `lib/` has to be written again in the same commit. To try them on a file:

```bash
cargo run --release -p heather-syntax-v2 --example next -- all /tmp/next examples/world/cat.hthr
```

`all` can also be names, such as `heads,blocks`. The results are below `/tmp/next`.

**Answer by number,** such as "1 yes, 2 b, 8 no". What nobody objects to goes the recommended way.

## Agreed already

These wait only for the moment. They are in [the issue](../../issues/formatter-keeps-line-breaks.md), decided on 22 and 24 December.

| Rule | Files that change |
| --- | --- |
| A comma after the last item if each has a line of its own, and none otherwise | 754 |
| `f(x).left` for `(f(x)).left` | 462 |
| `_ = b := h` in a `calc`, never `= b := h` | 137 |
| If one branch of an `if` is open, all are | 195 |
| A broken chain of `∧`, `∨` or `→` has a line for each part, with the sign in front | 95 |
| If a head is broken, its body has lines of its own | 98 |
| Five mistakes: `⟩` one step too deep, `λ n(h: P)` that looks like a call, `for i in(n: T)`, a claim after `let`, a list after a comment | 91 |

The last row is in each of the others too, so a number says how many files change with both.

## To choose

### 1. Who decides whether a head is broken, and at what length?

Today only an author does. Agreed is *how* a theorem's head breaks: by what its parameters are. Values share a line, and so do plain facts about one of them. Every other fact has its own line. The order stays.

[chinese.hthr](../../lib/std/number/chinese.hthr), 138 characters:

```heather
theorem chinese_unique({ m, n: ℕ }, h: Coprime(m, n), { x, y: ℕ }, left: x % m = y % m, right: x % n = y % n): x % (m * n) = y % (m * n) {
```

```heather
theorem chinese_unique(
    { m, n: ℕ },
    h: Coprime(m, n),
    { x, y: ℕ },
    left: x % m = y % m,
    right: x % n = y % n,
): x % (m * n) = y % (m * n)
{
```

If the claim is longer than the parameters, it goes below them, and they stay. The other breaks too if that isn't enough. [sums.hthr](../../lib/std/algebra/ring/sums.hthr) is written like this already:

```heather
theorem sum_swap(m, n: ℕ, f: (i: ℕ) → i < m → (j: ℕ) → j < n → K):
    ∑ i < m, ∑ j < n, f(i, _, j, _) ≈ ∑ j < n, ∑ i < m, f(i, _, j, _)
{
```

- (a) The formatter breaks a head of more than 120 characters. One that an author broke stays as it is. 910 of 1,101 files change.
- (b) The same from 100 on.
- (c) The formatter decides in both directions. A head that fits into 120 is one line, any other is broken by the rule, and it doesn't matter how it was written. *Recommended:* only this is consistent. 913 files change.

**What (c) does beyond (a).** 234 places in 106 files come out differently, also counting `examples` and `bench`. 156 of them get shorter, since they fit after all. No line gets longer than 120 by it.

**What is lost.** An author can't group parameters any more. In [read.hthr](../../lib/std/world/read.hthr) `runs`, `sees`, `ends` and `breaks` have a line each, and would share one:

```heather
    runs: R → S → T, sees: S → Text → S, ends: R → S → T, breaks: R → Error → T,
```

In [kept.hthr](../../examples/compiler-sketch/kept.hthr) one loop has a line and the other one has the next, with the same names in the same order. Both lines are longer than 200, so they'd break anyway. I found nothing else that reads worse.

**What an author still decides:** breaks *inside* of a type or a claim, such as a list with an instruction on each line. A head with a comment in it stays as it is, too.

### 2. Does the head of a function break by the same rule?

A function mostly has only values, so they stand together. `run` in [main.hthr](../../lib/std/world/main.hthr) is one line of 166, and `main` in [hgrep.hthr](../../examples/world/hgrep.hthr) was broken by hand:

```heather
fn run<R: Fetch, W: Write, E: Write, X: Type>(
    program: Program<Input<R>, Buffered<W>, E, X>, name: Text, input: R, out: &mut W, errors: &mut E, others: &mut X,
) → u8
{
```

```heather
fn main<R: WholeLines, D: Files<R>, O: Write, E: Write>(
    args: List<Text>,
    out: &mut O,
    errors: &mut E,
    disk: &mut D,
) → Result<u8, Error>
{
```

- (a) By the same rule, and a break of an author stays. Then both forms go on to exist.
- (b) As in the second one, always: one parameter on each line, as in Rust.
- (c) As in the first one, always, with rule 1 (c). `main` then has its four parameters on one line. *Recommended.*

### 3. Where does the `{` go after a broken head?

You decided on 22 December that it stands alone, and it looks odd in hgrep, where most heads are one line. With rule 1 there will be many more.

```heather
) → Result<u8, Error>                    ) → Result<u8, Error> {
{                                            match args {
    match args {
```

- (a) Alone, as decided. The head and the body are far apart, also where a claim ends with a block of its own, which now has `} {`. *Recommended.*
- (b) At the end of the head, as in Rust. One line less for each.

### 4. What comes after a block inside of brackets?

This is the end of a proof in [copy_lines.hthr](../../lib/std/world/copy_lines.hthr). `found` is an argument of `Source::induct`, 12 lines further up, and hard to see:

```heather
    (Source::induct(Prints, λ found later out => {
        …
    }, found))(out)
```

```heather
    (Source::induct(
        Prints,
        λ found later out => {
            …
        },
        found,
    ))(out)
```

The two directions of an `↔` come apart in the same way. [utf8.hthr](../../lib/std/text/utf8.hthr), where the second one begins in the middle of a line, and how it would be:

```heather
        ⟨λ h => {
            let ⟨cs, same⟩ := h;
            ⟨String::mk(cs), (decode_iff(bs, String::mk(cs))).mpr(same)⟩
        }, λ h => {
            let ⟨s, found⟩ := h;
            ⟨s.chars, encode_decode(found)⟩
        }⟩
```

```heather
        ⟨
            λ h => {
                let ⟨cs, same⟩ := h;
                ⟨String::mk(cs), decode_iff(bs, String::mk(cs)).mpr(same)⟩
            },
            λ h => {
                let ⟨s, found⟩ := h;
                ⟨s.chars, encode_decode(found)⟩
            },
        ⟩
```

- (a) If something follows a block, everything in these brackets has its own line. A block that comes last stays as it is, `f(x, λ y => {`. *Recommended.* 363 files.
- (b) As it is.

### 5. When does a body leave the line of its head?

[chinese.hthr](../../lib/std/number/chinese.hthr), 139 characters, and the proof is hard to find at its end:

```heather
theorem moduli_product_cons(x: Pair<ℕ, ℕ>, rest: List<Pair<ℕ, ℕ>>): moduli_product(Cons(x, rest)) = x.snd * moduli_product(rest) { Refl() }
```

```heather
theorem moduli_product_cons(x: Pair<ℕ, ℕ>, rest: List<Pair<ℕ, ℕ>>): moduli_product(Cons(x, rest)) = x.snd * moduli_product(rest) {
    Refl()
}
```

- (a) If both together are longer than 120. *Recommended.* 885 files.
- (b) Only where the author does.

### 6. Does a long step go on below its `:=`, and a long arm below its `=>`?

One step in [terminal.hthr](../../lib/std/world/terminal.hthr), 174 characters:

```heather
have says: T.said((ask(terminal, question)).snd) = T.said(terminal) ++ [Said::shown(question)] ++ Said::answer((ask(terminal, question)).fst) := ask_says(terminal, question);
```

```heather
have says: T.said(ask(terminal, question).snd) = T.said(terminal) ++ [Said::shown(question)] ++ Said::answer(ask(terminal, question).fst) :=
    ask_says(terminal, question);
```

- (a) From 120 characters on. *Recommended,* though it helps less than the others: what is long is often the claim or the proof by itself. 681 files.
- (b) Only where the author does.

### 7. Does a long claim get a line for each of its parts?

By rule 1 a claim that is too long goes below its head. This one, in [guard.hthr](../../lib/native/guard.hthr), is still too long there:

```heather
theorem small_joined(us, ps: List<Ty>):
    (v: Vals(us))
    → (w: Vals(ps))
    → small_all(us)(v)
    → small_all(ps)(w)
    → small_all(append(us, ps))(joined(us, ps)(v, w))
{
```

It breaks at the sign that binds most loosely, so never `P ↔ Q` and `∧ R` on two lines. What stands under a `∀` stays with it.

- (a) If it is longer than 120 on a line of its own. *Recommended.* You had this for later, "where such a statement is longer than 120 characters".
- (b) Only where the author does.

### 8. Is there a blank line below the heading of a section?

Now 1,807 headings have none and 44 have one. Without it, a second line looks like a part of the heading, though it is about what stands below. [clock.hthr](../../lib/std/world/clock.hthr):

```heather
// # A clock for a test
// It shows these times one after the other, and then stays at the last one.
struct Times {
```

```heather
// # A clock for a test

// It shows these times one after the other, and then stays at the last one.
struct Times {
```

- (a) Yes. *Recommended.* 467 files.
- (b) No, and the 44 lose theirs.

## What no rule here changes

With all of them, 17,514 lines are still longer than 120, and 5,752 longer than 200. Most are one call with calls in it:

```heather
chinese_unique(coprime_moduli_product(y.snd, rest, first), same(y, mem_head(y, rest)), chinese_list_unique(rest, others, λ x later => same(x, mem_cons(x, y, rest, later))))
```

A formatter can cut this anywhere, and it won't read better. A `have` with a name would help, or a tactic. The style guide says it: "When a line gets very long, look for what makes it long."

An experiment that cuts them at a width is in `crates/syntax-v2/src/wrap.rs`. I'd remove it once these rules are in.

## When

`lib/` changes in nearly every file, 1,033 of 1,101 in `lib/std` and `lib/native`. So it should be a moment without open branches, in one commit with nothing else in it. Whoever has a branch then runs the new `heather fmt` on their files before they merge.
