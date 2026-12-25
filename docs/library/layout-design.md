# How code is laid out: rules to choose from

Minus, after reading [hgrep](https://github.com/MinusGix/heather/blob/claude/outside-world/examples/world/hgrep.hthr): "I will eventually make the formatting consistent!!!!"

**Why it isn't today.** `heather fmt` keeps every line break that the author made, and never makes one. So the same thing looks as its author left it. In `lib/std` and `lib/native`, 31,097 of 266,869 lines are longer than 120 characters, and 12,331 longer than 200. Of 19,391 theorems, 87 have their parameters on several lines.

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
| A comma after the last item if each has a line of its own, and none otherwise | 743 |
| `f(x).left` for `(f(x)).left` | 452 |
| `_ = b := h` in a `calc`, never `= b := h` | 133 |
| If one branch of an `if` is open, all are | 189 |
| A broken chain of `∧`, `∨` or `→` has a line for each part, with the sign in front | 91 |
| If a head is broken, its body has lines of its own | 95 |
| Five mistakes: `⟩` one step too deep, `λ n(h: P)` that looks like a call, `for i in(n: T)`, a claim after `let`, a list after a comment | 88 |

The last row is in each of the others too, so a number says how many files change with both.

## To choose

### 1. May the formatter break a head that is too long, and at what length?

Today only an author does. Agreed is *how* a theorem's head breaks: by what its parameters are. Values share a line, and so do plain facts about one of them. Every other fact has its own line. The order stays.

[chinese.hthr](../../lib/std/number/chinese.hthr), 140 characters:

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

- (a) From 120 characters on. *Recommended.* 66,000 lines are new, and the lines over 200 go from 12,331 to 7,279.
- (b) From 100 on.
- (c) Only where the author does.

### 2. Does the head of a function break by the same rule?

A function mostly has only values, so they stand together. `main` in hgrep was broken by hand, and `grep_file` above it is one line of 150:

```heather
fn grep_file<R: Read, D: Files<R>, W: Write>(
    { fits: Text → Bool }, search: LineSearch(fits), disk: &mut D, name: Text, out: &mut W,
) → Result<Bool, CopyError>
{
```

```heather
fn main<R: Read, D: Files<R>, O: Write, E: Write>(
    args: List<Text>,
    out: &mut O,
    errors: &mut E,
    disk: &mut D,
) → Result<u8, Error>
{
```

- (a) As in the first one: on one line below, or on several if that is too long. A break that an author made stays, so both forms go on to exist. *Recommended:* it is shorter, and an author can group what belongs together.
- (b) As in the second one, always: one parameter on each line, as in Rust.

### 3. Where does the `{` go after a broken head?

You decided on 22 December that it stands alone, and it looked odd in hgrep, where most heads are one line. With rule 1 there will be many more.

```heather
) → Result<u8, Error>                    ) → Result<u8, Error> {
{                                            match args {
    match args {
```

- (a) Alone, as decided. The head and the body are far apart, also where a claim ends with a block of its own, which now has `} {`. *Recommended.*
- (b) At the end of the head, as in Rust. One line less for each.

### 4. What comes after a block inside of brackets?

This is the end of a proof in hgrep. `found` is an argument of `Source::induct`, 17 lines further up, and hard to see:

```heather
    (Source::induct(Tells, λ found later out some => {
        rw(print_lines_next(found, out, some), Finds::coming_is(found));
        …
    }, found))(out, some)
```

```heather
    (Source::induct(
        Tells,
        λ found later out some => {
            rw(print_lines_next(found, out, some), Finds::coming_is(found));
            …
        },
        found,
    ))(out, some)
```

The two directions of an `↔` come apart in the same way. Today the second one begins in the middle of a line, `}, λ h => {`:

```heather
        [] => ⟨
            λ h => {
                let ⟨after, is⟩ := starts_iff(word, []).mp(h);
                ⟨[], after, is⟩
            },
            λ h => {
                let ⟨before, after, is⟩ := h;
                …
            },
        ⟩,
```

- (a) If something follows a block, everything in these brackets has its own line. A block that comes last stays as it is, `f(x, λ y => {`. *Recommended.* 353 files.
- (b) As it is.

### 5. When does a body leave the line of its head?

[chinese.hthr](../../lib/std/number/chinese.hthr), 141 characters, and the proof is hard to find at its end:

```heather
theorem moduli_product_cons(x: Pair<ℕ, ℕ>, rest: List<Pair<ℕ, ℕ>>): moduli_product(Cons(x, rest)) = x.snd * moduli_product(rest) { Refl() }
```

```heather
theorem moduli_product_cons(x: Pair<ℕ, ℕ>, rest: List<Pair<ℕ, ℕ>>): moduli_product(Cons(x, rest)) = x.snd * moduli_product(rest) {
    Refl()
}
```

- (a) If both together are longer than 120. *Recommended.* 874 files.
- (b) Only where the author does.

### 6. Does a long step go on below its `:=`, and a long arm below its `=>`?

One step in hgrep, 168 characters:

```heather
have parts: filter(text.lines() ++ rest.flat_map(Text::lines), fits) = text.fitting(fits) ++ filter(rest.flat_map(Text::lines), fits) := filter_append(_, _, _);
```

```heather
have parts: filter(text.lines() ++ rest.flat_map(Text::lines), fits) = text.fitting(fits) ++ filter(rest.flat_map(Text::lines), fits) :=
    filter_append(_, _, _);
```

- (a) From 120 characters on. *Recommended,* though it helps less than the others: what is long is often the claim or the proof by itself. 673 files.
- (b) Only where the author does.

### 7. Does a long claim get a line for each of its parts?

[guard.hthr](../../lib/native/guard.hthr), a claim of 122 characters below a head that is broken already:

```heather
theorem small_joined(
    us, ps: List<Ty>,
):
    (v: Vals(us))
    → (w: Vals(ps))
    → small_all(us)(v)
    → small_all(ps)(w)
    → small_all(append(us, ps))(joined(us, ps)(v, w))
{
```

It breaks at the sign that binds most loosely, so never `P ↔ Q` and `∧ R` on two lines. What stands under a `∀` stays with it.

- (a) From 120 characters on. *Recommended.* You had this for later, "where such a statement is longer than 120 characters".
- (b) Only where the author does.

### 8. Is there a blank line below the heading of a section?

Now 1,761 headings have none and 44 have one. Without it, a second line looks like a part of the heading, though it is about the function below:

```heather
// # The search                          // # The search
// The word is somewhere in the line.
fn Has(word, line: Text) → Sort …        // The word is somewhere in the line.
                                         fn Has(word, line: Text) → Sort …
```

- (a) Yes. *Recommended.* 456 files.
- (b) No, and the 44 lose theirs.

## What no rule here changes

With all of them, 17,559 lines are still longer than 120. Most are one call with calls in it:

```heather
chinese_unique(coprime_moduli_product(y.snd, rest, first), same(y, mem_head(y, rest)), chinese_list_unique(rest, others, λ x later => same(x, mem_cons(x, y, rest, later))))
```

A formatter can cut this anywhere, and it won't read better. A `have` with a name would help, or a tactic. The style guide says it: "When a line gets very long, look for what makes it long."

An experiment that cuts them at a width is in `crates/syntax-v2/src/wrap.rs`. I'd remove it once these rules are in.

## When

`lib/` changes in nearly every file, 1,015 of 1,083. So it should be a moment without open branches, in one commit with nothing else in it. Whoever has a branch then runs the new `heather fmt` on their files before they merge.
