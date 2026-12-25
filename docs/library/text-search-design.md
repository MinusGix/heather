# Searching text for a pattern

A design for the middle part of [the grep](../../issues/grep-in-heather.md): from a pattern to the lines that have it in them, fast, and with a theorem about
the program's bytes. The program around it (arguments, files, output) is the files session's.

[search.hthr](../../examples/compiler-sketch/search.hthr) is the first sketch of all of it, and its functions run. Functions of lists are written `xs.drop(n)` here, as they will be after their move.
[Section 5](#5-the-order-of-work) says what is in the library, and [section 6](#6-what-was-decided) what was decided.

## 1. The theorem

What a grep prints is one line of Heather, and it uses nothing that is made for speed:

```heather
fn Pattern::grep(p: Pattern, text: Text) → List<Text> { text.lines().filter(λ line => p.within(line.letters())) }
```

The fast search looks for one line at a time in a buffer. This says all there is to say about it, in one equation:

```heather
// The lines from `from` on that have the pattern in them are the one that was found, and those after it.
p.grep(xs.drop(from)) = match next_line(…, xs, from) {
    None => [],
    Some(l) => [xs.window(l.start, l.stop), ..p.grep(xs.drop(l.stop))]
}
```

`line.letters()` are the line's bytes without the newline, so that `$` stands at the end of what one sees.

A program that prints lines goes round with `from := l.stop`, and the equation is what its loop keeps. So the slow search, the one with a table and the one with vector registers
all have the same statement, and the program can change from one to another in the middle of a file.

As a value it is a [`LineSearch`](../../lib/std/text/search.hthr): `fits` says which lines are meant, `next` finds one, and `right` is this equation. [`hgrep`](../../examples/world/hgrep.hthr) takes any of them.

## 2. What a pattern means

`^`, `$` and `\b` take no letter. They look at what stands on both sides of a place. So **a pattern goes from one place of a text to another**, and an anchor stays where it is:

```heather
struct Place { behind: List<ℕ>, ahead: List<ℕ> }

inductive Pattern { Plain(r: Regex), At(a: Anchor), Seq(p, q: Pattern), Alt(p, q: Pattern), Star(p: Pattern) }

fn Goes(p: Pattern) → Place → Place → Type {
    match p {
        // Over a word of `r`, as a lexer means it.
        Plain(r) => λ a b => ∃ w: List<ℕ>, a.ahead = w ++ b.ahead ∧ b.behind = w.reverse() ++ a.behind ∧ r.Denotes(w),
        At(anchor) => λ a b => a = b ∧ anchor.holds(first(a.behind), first(a.ahead)),
        Seq(p, q) => λ a b => ∃ m: Place, p.Goes(a, m) ∧ q.Goes(m, b),
        Alt(p, q) => λ a b => p.Goes(a, b) ∨ q.Goes(a, b),
        // Any number of steps, as for every relation in the library.
        Star(p) => Star(p.Goes()),
    }
}

// `p` is somewhere in the line.
fn Within(p: Pattern, line: List<ℕ>) → Type { ∃ a, b: Place, a.behind.reverse() ++ a.ahead = line ∧ p.Goes(a, b) }
```

`p.within(line)` decides this by derivatives, as `r.matches(w)` does. A way from a place either stays there or takes the letter ahead, and one theorem says so for both (`follow_iff` in [within.hthr](../../lib/std/text/regex/within.hthr)). `p.in_line()` is the automaton for a whole line, with `in_line_iff`.

**Why a type around `Regex`** (question 164). The meaning is that of [places.hthr](../../examples/compiler-sketch/places.hthr), where one type has letters and anchors. I tried that one too, and two things get worse:

- There a letter is a test, `One(is: A → Bool)`, and an anchor is a function. Tests can't be compared. But the table is made by comparing patterns: each row is one, and it is finished when no new one appears. So letters and anchors have to be data.
- `r.Denotes(w)`, the algebra of languages and `Regex::utf8` hold only for a pattern without anchors, since a word has no neighbours. With one type, each of their theorems would begin with "if there is no anchor in it".

With the type around it, a lexer never sees an anchor, and `Plain(r)` takes over all that is proved about `r`. The doubled `Seq`, `Alt` and `Star` cost three lines in each function. The table and `next_line` are the same either way, since they are for any `Dfa`.

**The rest of what is missing is only spelling.** `.`, `\d` and `[^a]` are ranges, `a{2,5}` is `aaa?a?a?`, and `-i` makes two ranges of one. The parser writes these with what `Regex` has, and no theorem changes. Which letters `\w` has is asked in one place, so that [Unicode](../../issues/unicode-in-patterns.md) can come in there.

## 3. The table

A search needs an automaton that knows what a line is. At a newline it knows whether the line had the pattern in it. If so, it stops, and if not, it starts again. So nobody has to look for the ends of lines first.
`d.search()` makes one of any `Dfa` that reads a line, and `p.in_line()` is the one for "somewhere in it", with `p.in_line().run(line) ↔ p.Within(line)`.

```heather
struct ByteTable { class: List<u8>, next: List<u16>, width: ℕ }

row := next[row + class[xs[i]]]
```

Letters that no state tells apart are one class. `next` has the place where the next row starts, so there is no multiplication. Row 0 means "found".

**All of this is in the library**: [bytes.hthr](../../lib/std/text/regex/bytes.hthr), [search.hthr](../../lib/std/text/regex/search.hthr), [within.hthr](../../lib/std/text/regex/within.hthr) and [grep.hthr](../../lib/std/text/regex/grep.hthr). The loop is

```heather
fn find_line(class: List<u8>, next: List<u16>, start: u64, xs: List<u8>, n, from: u64, fits: …) → u64     // where the line stops, or `from` if there is none
```

and with `line_start`, which goes back to the newline before, this is proved of it (`next_line`):

```heather
let stop = find_line(t.class, t.next, start, xs, n, from, fits);
d.wanted(window(xs, from, n)) = if stop = from { [] } else { [window(xs, line_start(xs, from, stop), stop), ..d.wanted(window(xs, stop, n))] }
```

`d.wanted(text)` are the lines whose letters `d` accepts. The proof has a structure for each thing that is true in the middle of the loop: `Part` (the text so far is lines that aren't wanted, and a piece of the next one), `Found`, and `Walked` (which row the program is at).

**That a table is right is a theorem, and nobody tests its entries.** `Dfa::table_is` says that the table that `Dfa::table` makes goes where the automaton goes. It is made from its first row on, and takes a new row for each state that it hasn't seen.
So for a pattern that is known when compiling, this is a whole program ([`grep_count`](../../bench/programs/grep_count/grep_count.hthr) in the race). The compiler works out the table and puts it beside the code:

```heather
fn number → Regex { … }                              // [0-9]+\.[0-9]+
fn class → List<u8> { number().table().class }
fn next → List<u16> { number().table().next }

fn grep_count(xs: List<u8>, n: u64, fits: …) → u64 { count_lines(class(), next(), 4, xs, n, fits) }

theorem counts(…): grep_count(xs, n, fits).toNat() = len(number().grep(take(xs, n.toNat()))) { number().count_is(Refl(), 4, Refl(), xs, n, fits) }
```

It takes the time of one load for each byte, since each load needs the one before. C with the same table takes as long.

**For a pattern that is given when the program runs**, `r.table()` is computed there. That needs memory that grows, and it is the same function with the same theorem. The rows should be made when they are first reached,
since a pattern can have very many. What is shown about a row doesn't depend on when it is made.

## 4. Faster than the table

`rg` uses its table only where a match may be, and [the race beside it](../../bench/README.md) says what that is worth. [Measured in whole programs](../../bench/search/results.md), a search for a word takes 0.6 to 1.1 times as long as `rg`, and two thirds of that are for reading. For a pattern, the table alone takes up to six times as long. So, in this order:

**1. A word that every match has.** [`find_word`](../../lib/std/text/find_word.hthr) finds the next place of a word. In a round it looks at 64 places, whether the first and the last letter are right there, and compares the whole word only where both are:

```heather
Lanes::both(λ(a, b: Bool) => a && b, Lanes::each(λ x => x == first, Lanes::load(xs, i, 64, …)), Lanes::each(λ x => x == last, Lanes::load(xs, i + gap, 64, …)))
```

It takes half as long as `memmem` of the C library. Then [`line_around`](../../lib/std/text/lines.hthr) says which line that place is in, and [`next_line_with`](../../lib/std/text/word_lines.hthr) is the equation of section 1 for it. As a value it is `LineSearch::word(word)`.

**2. Only around the word.** A pattern with a word in it is [`Around`](../../lib/std/text/regex/around.hthr): something before the word, the word, and something after it. This is all that a program has to say ([`grep_word`](../../bench/programs/grep_word/grep_word.hthr) in the race):

```heather
fn cat → Around { Around { before: At(WordEdge), word: b"cat", after: At(WordEdge) } }

fn grep_word(xs: List<u8>, n: u64, fits: …) → u64 { cat().count(Refl(), xs, n, fits) }

theorem grep_word_is(…): grep_word(xs, n, fits).toNat() = len(cat().pattern().grep(take(xs, n.toNat()))) { cat().count_is(Refl(), xs, n, fits) }
```

Where the word is found, two short walks are enough: one forwards for `after`, and one backwards for `before`, turned around (`p.back()`). Each stops as soon as it knows, which is after one letter for `[0-9]+` and for `\b`. Then the search goes to the end of the line. If a walk fails, it goes on behind this place, since the word may stand in the line a second time. The theorem has three parts:

- `Pattern::back_iff`: `p.back()` goes from `b` to `a` exactly if `p` goes from `a` to `b`, seen from behind.
- `Around::within_iff`: a line has a match exactly if the word stands in it at a place from where both sides go on.
- `next_line_near`: the equation of section 1. The lines from a place on that have a match are the one that is found, and those after it.

`\bcat\b` takes half as long as C with `memmem`, `memchr` and tests that were written by hand.

**What is missing** is to read an `Around` off a pattern, so that nobody writes one: `cat` for `\bcat\b`, and `.` for `[0-9]+\.[0-9]+`, since one letter is a word too.
And a line with the word at very many places, where the walks go far each time, takes time with the square of its length. After too many letters the search has to go over to the table for the whole line.

**3. A loop for the start of the table,** for patterns without such a word, like `[A-Z][0-9][A-Z]`. While nothing has begun, the next row is the one that it is at, and no load has to wait.

**4. Several words at once,** for `cat|dog`. A table of 16 bytes for each half of a letter (`pshufb`) says to which of eight groups of words the letter can belong. The theorem is the same as for one word: where a word starts, the answer is yes. A yes too much only costs time.

## 5. The order of work

| | Step | Done when |
| --- | --- | --- |
| 1 | The meaning of `^`, `$` and `\b`, and that derivatives decide it: **done** | `p.within(line) ↔ p.Within(line)` |
| 2 | The table of bytes for any `Dfa`, and the walk over a buffer: **done** | one program in the race, whose table the compiler makes |
| 3 | The spelling: `.`, `\d`, `\w`, `\b`, `[^a]`, `^`, `$`, `{2,5}`, `-i` | the parser reads them, each with an example |
| 4 | Words by vector registers: one word, and a pattern only around its word, are **done**. Then `Around` read off a pattern, a loop for the start, and several words | each is a `LineSearch`, and a program in the race beside `rg` |
| 5 | The table when the program runs, row by row | after memory that grows. Then `hgrep PATTERN FILE` |

Step 4 goes on first, since it brings the most.

## 6. What was decided

**164. `^`, `$` and `\b` are a type around `Regex`.** [Section 2](#2-what-a-pattern-means) has the reasons, and what became of the third way.

**165. `.` and `[^a]` are whole characters,** so `b.r` finds `bär`. The way from characters to bytes is in the library with its proof (`Regex::utf8`). `\d`, `\w` and `\b` know only ASCII for now, as in `rg` with `--no-unicode`, and [Unicode for all of them](../../issues/unicode-in-patterns.md) comes later.

## 7. What I wanted to write and couldn't

| What I wanted | What happens | Instead |
| --- | --- | --- |
| `fn next → List<u16> { number().table().next }`, and the compiler computes it | "elaboration exceeded its limit (fuel)", since it compared terms that were known to agree ([issue](../../issues/computed-table-runs-out-of-steps.md)) | it works now, up to about 20 states with 15 columns |
| to see the table | `heather run` only calls functions on machine words | a script outside, and Heather compares |
| `t.next[row + t.class[b]]` for any `Table` | nothing shows that the place is in range. It is, for each table that is `closed` | a test in the loop, which costs nothing here |
| `Lanes::load(xs, i.toNat() + gap.toNat(), 64)`, and `xs[i.toNat() + j.toNat()]` | "a match on a number, which no word holds" ([issue](../../issues/place-that-is-a-sum-of-two-words.md)) | `(i + gap).toNat()`, and a proof that the sum fits |
| `λ a b => a && b` for two lanes of `Bool` | `a` and `b` are taken for propositions | `λ (a, b: Bool) => a && b` |
