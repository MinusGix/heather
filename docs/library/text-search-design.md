# Searching text for a pattern

A design for the middle part of [the grep](../../issues/grep-in-heather.md): from a pattern to the lines that have it in them, fast, and with a theorem about
the program's bytes. The program around it (arguments, files, output) is the files session's.

[search.hthr](../../examples/compiler-sketch/search.hthr) is the first sketch of all of it, and its functions run.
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
fn class → List<u8> { number.table().class }
fn next → List<u16> { number.table().next }

fn grep_count(xs: List<u8>, n: u64, fits: …) → u64 { count_lines(class, next, 4, xs, n, fits) }

theorem counts(…): grep_count(xs, n, fits).toNat() = number.grep(xs.take(n.toNat())).len() { number.count_is(Refl(), 4, Refl(), xs, n, fits) }
```

It takes the time of one load for each byte, since each load needs the one before. C with the same table takes as long.

**For a pattern that is given when the program runs**, the program has to make the table itself. [Section 8](#8-a-pattern-from-the-command-line) says how. What is shown about a table doesn't depend on when it is made.

## 4. Faster than the table

`rg` uses its table only where a match may be, and [the race beside it](../../bench/README.md) says what that is worth. [Measured in whole programs](../../bench/search/results.md), a search for a word takes 0.6 to 1.1 times as long as `rg`, and two thirds of that are for reading. For a pattern, the table alone takes up to six times as long. So, in this order:

**1. A word that every match has.** [`find_word`](../../lib/std/text/find_word.hthr) finds the next place of a word. In a round it looks at 64 places, whether the first and the last letter are right there, and compares the whole word only where both are:

```heather
Lanes::both(λ(a, b: Bool) => a && b, Lanes::each(λ x => x == first, Lanes::load(xs, i, 64, …)), Lanes::each(λ x => x == last, Lanes::load(xs, i + gap, 64, …)))
```

It takes half as long as `memmem` of the C library. Then [`line_around`](../../lib/std/text/lines.hthr) says which line that place is in, and [`next_line_with`](../../lib/std/text/word_lines.hthr) is the equation of section 1 for it. As a value it is `LineSearch::word(word)`.

**2. For a pattern: two of its letters, and two short walks there.** This is all that a program has to say. `p.search(Refl())` is a [`LineSearch`](../../lib/std/text/search.hthr), like the one for a word, so it fits wherever that does:

```heather
fn wanted → Pattern { Pattern::of("\\btheorem\\b").utf8() }

copy_lines(wanted.search(Refl()), &mut file, &mut out)
```

What the compiler works out for it, with `p` in three patterns:

| | `\btheorem\b` | `[0-9]+\.[0-9]+` | `[A-Z][0-9][A-Z]` |
| --- | --- | --- | --- |
| cut in two | `\bt` · `heorem\b` | `[0-9]+` · `\.[0-9]+` | nothing · all of it |
| two letters to look for | `h`, and `m` five places on | `.`, and a digit right after it | a capital, and a digit right after it |

1. **Which letters.** [`p.begins()`](../../lib/std/text/regex/begins.hthr) says for the first few places of a match which letters can stand there. `begins_right` says that every match begins like this. It works for any pattern, and the longest word of an earlier version is only one case of it.
2. **Which place to cut at.** [`p.plan()`](../../lib/std/text/regex/marks.hthr) tries each place between two parts of the pattern, and each two places behind it, and takes the letters that are the rarest together. How often a letter is comes from a list for texts and programs. Nothing rests on that list: another one makes the search slower or faster, and it finds the same.
3. **A test for vector registers.** [`LetterTest`](../../lib/std/text/letter_test.hthr) is `(x & mask) + shift < limit`, which is one letter, a range of them, or a letter in both cases. It may say yes too often, and `m.fits(…)` tests that it never says no where a match can be. So a round looks at 64 places at once, as for a word.
4. **Two short walks** where both letters are right: forwards for what is after the cut, and backwards for what is before it, turned around (`p.back()`). Each stops as soon as it knows, which is after one letter for `[0-9]+` and for `\b`. If a walk fails, the search goes on behind this place, since the line may have a match further on.

The theorem has these parts:

- `Pattern::back_iff`: `p.back()` goes from `b` to `a` exactly if `p` goes from `a` to `b`, seen from behind.
- `Cut::within_iff`: a line has a match exactly if there is a place in it from where both sides go on.
- `Marks::seen`: at such a place both letters are right, so the search doesn't miss it.
- `line_has_is`: the table says yes for a line exactly if there is such a place in it.
- `next_line_near`: the equation of section 1. The lines from a place on that have a match are the one that is found, and those after it.

`\b` depends on the letter behind the place. So a table has a first row for each of the 256 letters that can stand there, and [Unicode](../../issues/unicode-in-patterns.md) will only change what is in these rows.

In the frame of [the race](../../bench/search/README.md), `\btheorem\b` takes as long as `rg` with this, `[0-9]+\.[0-9]+` half as long, and `[A-Z][0-9][A-Z]` a sixth, for which `rg` walks its table over every byte.
One thing isn't the same: `rg` makes its table when it starts, and here the compiler has made it.

**No line is read again and again.** In a long line of `theorem theorem …`, `x.*theorem` finds its two letters everywhere, and each walk backwards for the `x` goes to the start of the line. So the search has *patience* for 64 walks that fail. Then the table for whole lines says whether the line that it is in has a match.
If so, that is the next line, and if not, the search goes on after it. So the time grows with the length of the text, whatever stands in it. For a line of 512 KB that is 1.3 ms, where it was half a minute without this. `few_walks_find` and `line_has_is` say why nothing is missed.

**3. A loop for the start of the table,** for patterns whose letters are all common, like `\w+\s+\w+`. There a search for two letters stops at every fourth place, and the table is better. While nothing has begun, the next row is the one that it is at, and no load has to wait. `p.plan().rate` says how common the letters are, so the compiler can choose.

**4. Several words at once,** for `cat|dog`. A table of 16 bytes for each half of a letter (`pshufb`) says to which of eight groups of words the letter can belong. The theorem is the same as for one word: where a word starts, the answer is yes. A yes too much only costs time.

## 5. The order of work

| | Step | Done when |
| --- | --- | --- |
| 1 | The meaning of `^`, `$` and `\b`, and that derivatives decide it: **done** | `p.within(line) ↔ p.Within(line)` |
| 2 | The table of bytes for any `Dfa`, and the walk over a buffer: **done** | one program in the race, whose table the compiler makes |
| 3 | The spelling: `.`, `\d`, `\w`, `\b`, `[^a]`, `^`, `$`, `{2,5}`: **done** (`Pattern::of`). Then `-i` | the parser reads them, each with an example |
| 4 | Vector registers: one word, and a pattern by two of its letters, are **done**. Then a loop for the start of the table, and several words | each is a `LineSearch`, and a program in the race beside `rg` |
| 5 | The table when the program runs ([section 8](#8-a-pattern-from-the-command-line)) | `hgrep PATTERN FILE` |

Step 4 goes on first, since it brings the most.

## 6. What was decided

**164. `^`, `$` and `\b` are a type around `Regex`.** [Section 2](#2-what-a-pattern-means) has the reasons, and what became of the third way.

**165. `.` and `[^a]` are whole characters,** so `b.r` finds `bär`. The way from characters to bytes is in the library with its proof (`Regex::utf8`). `\d`, `\w` and `\b` know only ASCII for now, as in `rg` with `--no-unicode`, and [Unicode for all of them](../../issues/unicode-in-patterns.md) comes later.

## 7. What I wanted to write and couldn't

| What I wanted | What happens | Instead |
| --- | --- | --- |
| `fn next → List<u16> { number.table().next }`, and the compiler computes it | "elaboration exceeded its limit (fuel)", since it compared terms that were known to agree ([issue](../../issues/computed-table-runs-out-of-steps.md)) | it works now, up to about 20 states with 15 columns |
| to see the table | `heather run` only calls functions on machine words | a script outside, and Heather compares |
| `t.next[row + t.class[b]]` for any `Table` | nothing shows that the place is in range. It is, for each table that is `closed` | a test in the loop, which costs nothing here |
| `Lanes::load(xs, i.toNat() + gap.toNat(), 64)`, and `xs[i.toNat() + j.toNat()]` | "a match on a number, which no word holds" ([issue](../../issues/place-that-is-a-sum-of-two-words.md)) | `(i + gap).toNat()`, and a proof that the sum fits |
| `λ a b => a && b` for two lanes of `Bool` | `a` and `b` are taken for propositions | `λ (a, b: Bool) => a && b` |
| `copy_lines(wanted.search(Refl()), …)` in `main`, and nothing else | the proof about `main` takes too many steps, since the loop over the lines is written into it. `heather build` can't cut the loop out, as it takes a function ([issue](../../issues/loop-that-takes-a-search-as-its-own-routine.md)) | a function `copy_wanted` without the search as an argument, the equation that they are the same, and both registered |

## 8. A pattern from the command line

In `hgrep '\btheorem\b' FILE`, nobody has seen the pattern before the program runs. So the program itself does what the compiler does for a fixed pattern: read the spelling, and make the table. The loop over the text stays as it is, with its theorem. It only wants to know that the table is right (`table.Searches(d)`).

**What a state is.** For a fixed pattern a state is a list of patterns, since a derivative is a new pattern each time. That is short to say and to prove, but a program would build and compare trees. So at run time a state is something flatter: *marks* on the letters of the pattern. A mark says that this letter was just read.

```
\bcat\b     after "a ca"      \b c a t \b
                                    ^           one mark: `a` was read
```

The pattern never changes, so a state is one bit for each letter, and what stands behind the place if the pattern has a `\b` or a `^`. Two functions are all that is needed ([`Marked`](../../lib/std/text/regex/marked.hthr)):

- `t.ends(behind, ahead)`: whether a match that is under way can end here.
- `t.read(behind, c)(enters)`: the marks after the letter `c`. `enters` says whether a match can begin in front of it, which is always so for a search.

`marked_iff` is the theorem: `p.marked().in_line()` accepts a line exactly if the pattern is somewhere in it. Its proof says what a set of marks means (`t.From(a, b)`: what is left of the pattern after one of its marks goes from `a` to `b`), and that `read` keeps this (`read_iff`).

**How a program holds it.** The compiler has buffers and loops, and no trees. So the pattern is a [*row*](../../lib/std/text/regex/row.hthr), in which each part comes after the parts that it is made of, as on a calculator:

```
a(b|c)*d      a   b   c   |   *   d   ·   ·          `·` puts the two parts before it one after the other
```

A letter is two walks over the row, and each has a stack:

- **Up,** for `ends` and `stays`. A letter puts on the stack what it says. `|`, `*` and `·` take what their parts said, and put there what they say themselves. For each of them the walk writes down what its first part said, since the way down asks for that.
- **Down,** for `read`. On the stack is whether a match can enter the part that comes next. A letter takes that, and is marked if it is the letter that was read.

So a step is two plain loops, which look at one item and the top of a stack. The proof is the one for calculators: whatever was on the stack, after a part there is one more item on it, which is what the part says (`up_is`, `down_is`). `row_iff` is the theorem for lines again, now without any tree.
The parser writes this order anyway, and `x{2,5}` copies a piece of the row.

**The table** ([`make_table`](../../lib/std/text/regex/row_table.hthr)) is made in four steps:

1. *Cut the letters.* A range `a-f` tells `a` from the letter before it, and `g` from `f`. The newline is on its own. If the pattern has a `\b` or a `^`, the letters of a word are cut off as well.
2. *Number the pieces.* All letters between two cuts are one class, and a row of the table has one entry for each class.
3. *Fill the rows.* The states are in a buffer, one byte for each part of the pattern and one for what stands behind. The first two are "a line was found" and "a line begins". For each entry the program steps with the first letter of the class, writes the new state behind the others, and looks where it stands first. If that is not where it was written, the place is used for the next one.
4. *Stop* when each state has its row, or when there is no room for one more. Then `make_table` gives 0.

`make_table_is` is the theorem: if the result isn't 0, the table `Searches` for `Row::in_line(row)`, so the loop over the text can use it as if the compiler had made it. The proof has the same parts as the program. For the letters it only needs that "all states step the same on `c` and `e`" goes from neighbour to neighbour, so a cut too many costs a column and never the theorem.
What if there are too many states? Then the marks can still walk over the text without a table, slowly. Making rows only when they are first reached, as `rg` does, comes after that.

**Where it lies.** All that `make_table` works on is one block of the memory from Linux, 1.2 MB, with fixed places in it ([pattern_table.hthr](../../lib/native/pattern_table.hthr)). So the program asks for memory once and tests once whether it is there.
`make_table` and `find_line` know nothing of that memory. They work on buffers, and are called on parts of it ([entrances](../native/compiler-design.md#more-memory-while-the-program-runs)): seven parts for the first, and two beside the page of the file for the second.

```
write the row into the block
let width := make_table_at(&mut memory, block, n);
if made: width != 0 {
    let table := table_at(before, block, n)(made);
    copy_lines_of(table.search(), label, &mut disk, name, &mut out)
}
```

`table_at` is the theorem that the program needs: if the width isn't 0, the memory has a table for the pattern, and `table.search()` is a search like any other, for the lines that fit.

**In this order,** and each can be used by itself:

| | Piece | Done when |
| --- | --- | --- |
| 1 | Marks on a pattern: **done** | `p.marked().in_line().run(line) ↔ p.Within(line)` |
| 2 | The row, and the two walks on lists: **done** | `Row::in_line(p.marked().row()).run(line) ↔ p.Within(line)` |
| 3 | The two walks on words and buffers, and the table: **done** | the compiler makes them, and the table `Searches` (`make_table_is`) |
| 4 | The parser on bytes | it writes the row of a pattern with the same matches as `Pattern::parse(…).utf8()` (`Pattern::Writes`). The pieces of a class are done (`put_piece`, `piece_takes`, `look`), the loop over the class and over the text is open |
| 5 | `hgrep PATTERN FILE` | a program with its theorem, beside `rg` |
| 6 | The two letters to look for, chosen when the program runs | as fast as with a fixed pattern |
