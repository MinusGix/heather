# Searching text for a pattern

A design for the middle part of [the grep](../../issues/grep-in-heather.md): from a pattern to the lines that have it in them, fast, and with a theorem about
the program's bytes. The program around it (arguments, files, output) is the files session's.

All code here is from [search.hthr](../../examples/compiler-sketch/search.hthr), which checks today. Its functions run. What is still to be proved stands there as a type,
and [questions 164 and 165](#6-questions) are for Minus.

## 1. The theorem

What a grep prints is one line of Heather, and it uses nothing that is made for speed:

```heather
fn Pattern::grep(p: Pattern, text: Text) → List<Text> { filter(text.lines, λ line => p.within(letters(line))) }
```

The fast search looks for one line at a time in a buffer. This says all there is to say about it, in one equation:

```heather
// The lines from `from` on that have the pattern in them are the one that was found, and those after it.
p.grep(drop(xs, from)) = match next_line(…, xs, from) {
    None => [],
    Some(l) => [piece(xs, l), ..p.grep(drop(xs, l.stop))]
}
```

`letters(line)` are the line's bytes without the newline, so that `$` stands at the end of what one sees.

A program that prints lines goes round with `from := l.stop`, and the equation is what its loop keeps. So the slow search, the one with a table and the one with vector registers
all have the same statement, and the program can change from one to another in the middle of a file.

## 2. What a pattern means

`^`, `$` and `\b` take no letter. They look at what stands beside a place: nothing, a letter of a word, or something else. So a pattern doesn't match a word, but a word between two neighbours:

```heather
inductive Pattern { Plain(r: Regex), At(a: Anchor), Seq(a, b: Pattern), Alt(a, b: Pattern), Star(p: Pattern) }

fn Matches(p: Pattern) → Side → List<ℕ> → Side → Type {
    match p {
        Plain(r) => λ _ w _ => r.Denotes(w),
        At(a) => λ before w after => w = [] ∧ a.holds(before, after),
        Seq(a, b) => λ before w after => ∃ u, ∃ v, w = u ++ v ∧ a.Matches(before, u, after.ahead(v)) ∧ b.Matches(before.past(u), v, after),
        …
    }
}

// `p` is somewhere in the line.
fn Within(p: Pattern, line: List<ℕ>) → Type {
    ∃ before, ∃ part, ∃ after, line = before ++ part ++ after ∧ p.Matches(Nothing.past(before), part, Nothing.ahead(after))
}
```

`Regex` is the library's, with `r.Denotes(w)` and `r.matches_iff(w)`, and nobody who writes a lexer has to think of neighbours. The function `p.within(line)` decides `p.Within(line)` by derivatives, as `r.matches(w)` does.
They get one more argument, the letter before.

**The rest of what is missing is only spelling.** `.`, `\d` and `[^a]` are ranges, `a{2,5}` is `aaa?a?a?`, and `-i` makes two ranges of one. The parser writes these with what `Regex` has, and no theorem changes.

## 3. The table

The library has a table for a lexer already, `RegexTable`, which is checked against its expression and gives the longest match. A search needs an automaton that knows a little more: what stands before a place, and where a line starts.
Both are a `Dfa`, so the step to bytes is written once, for any `Dfa<S>`.

`p.text` is the automaton that goes through a whole text. At a newline it knows whether the line had the pattern in it. If so, it stops. If not, it starts again. So nobody has to look for the ends of lines first.

```heather
struct Table { class: List<u8>, next: List<u16>, width: ℕ }

row := next[row + class[xs[i]]]
```

```heather
// The table goes where `d` goes. `states` says which state each row is for.
struct Table::Follows<S>(t: Table, d: Dfa<S>, states: List<S>) {
    start: nth(states, 1) = Some(d.start),
    step: ∀ i: ℕ, ∀ s: S, nth(states, i) = Some(s) → ∀ row: u64, row.toNat() = i * t.width → ∀ b: u8,
        ∃ j: ℕ, nth(states, j) = Some(d.step(s, b.toNat())) ∧ (t.step(row, b)).toNat() = j * t.width
}
```

`Follows` for `RegexTable.dfa` gives a lexer on bytes, and for `p.text` the search.

Letters that no state tells apart are one class. `next` has the place where the next row starts, so there is no multiplication. Row 0 means "found".

**This is in the library**, for any `Dfa<S>` that reads one line: [bytes.hthr](../../lib/std/text/regex/bytes.hthr) and [search.hthr](../../lib/std/text/regex/search.hthr).
Nothing is assumed of the table but that a test passes, `t.searches(d, cuts, even, others)`. So a table may come from anywhere, also from a program outside of Heather. The loop is

```heather
fn find_line(class: List<u8>, next: List<u16>, start: u64, xs: List<u8>, n, from: u64, fits: …) → u64     // where the line stops, or `from` if there is none
```

and with `line_start`, which goes back to the newline before, this is proved of it (`next_line`):

```heather
let stop = find_line(t.class, t.next, start, xs, n, from, fits);
d.wanted(window(xs, from, n)) = if stop = from { [] } else { [window(xs, line_start(xs, from, stop), stop), ..d.wanted(window(xs, stop, n))] }
```

**A program takes it as a value:** [`SearchTable::search`](../../lib/std/text/regex/line_search.hthr) is a [`LineSearch`](../../lib/std/text/search.hthr), which has this equation as its field `right`, and [`hgrep`](../../examples/world/hgrep.hthr) works with any of them.

`d.wanted(text)` are the lines whose letters `d` accepts, so this is the equation of section 1 with `d.accept(run(line))` for `p.within(line)`. The proof has a structure for each thing that is true in the middle of
the loop: `Part` (the text so far is lines that aren't wanted, and a piece of the next one), `Found`, and `Walked` (which row the program is at).

**For a pattern that is known when compiling**, the table stands in the program as numbers, and one theorem says whose it is. For `\bcat\b` it has 7 rows of 16, and this takes a few seconds:

```heather
theorem right: Table(class := classes(), next := nexts(), width := 16) = cat_alone.table { Refl() }
```

`heather build` compiles that loop today, with proof. It takes **5.0 cycles a byte**, which is the time of one load, since each load needs the one before. C with the same table takes as long, and
[`automaton`](../../bench/programs/automaton/automaton.hthr) in the race 7, since it multiplies.

**For a pattern that is given when the program runs**, `p.table` is computed there. That needs memory that grows, and it is the same function with the same theorem. The rows are made when they are first reached,
since a pattern can have very many. What is shown about a row doesn't depend on when it is made.

## 4. Faster than the table

On 42 MB of Heather's own files, `rg -j1` takes 0.7 to 1.1 cycles a byte for most patterns, with reading the file, and 2.3 for `[0-9]+\.[0-9]+`. A table alone is five times too slow. `rg` is fast because it uses its table only for the few lines that may match. We do the same:

1. **Words that each match has one of.** `p.words` reads them off the pattern: `cat` for `\bcat\b`, `cat` and `dog` for `(cat|dog)s?`. The theorem is `p.Matches(before, w, after) → ∃ word ∈ p.words, …` ("`word` is inside of `w`").
2. **Places where one may start,** 64 at a time. For one word its first and its last letter are compared, which takes two loads and two comparisons for 16 places:

   ```heather
   Lanes::both(λ (a, b: Bool) => a && b, Lanes::each(λ x => x == first, Lanes::load(xs, i, 64, …)), Lanes::each(λ x => x == last, Lanes::load(xs, i + gap, 64, …)))
   ```

   For several words a table of 16 bytes for each half of a letter (`pshufb`) says to which of eight groups of words the letter can belong. The theorem is the same for both: where a word starts, the answer is yes. A yes too much only costs time.
3. **At such a place,** the word is compared. If it is there, the table goes over this one line.

The theorem for `next_line` comes from the one in 1: a line without any of the words can't have the pattern in it.

**One word is done,** as [`find_word`](../../bench/programs/find_word/find_word.hthr) in the race, with the theorem that it gives the first place where the word stands. In cycles a byte:

| | 16 KB | 512 KB | 16 MB |
| --- | --: | --: | --: |
| `find_word` | 0.16 | 0.16 | 0.34 |
| `memmem` of the C library | 0.41 | 0.47 | 0.65 |

So most of the time will be reading the file. [Measured in whole programs](../../bench/search/results.md), a search for a word takes 0.6 to 1.1 times as long as `rg`, and two thirds of that are for reading.

A pattern without a word, such as `[0-9]+\.[0-9]+`, has a letter that every match has (`.`), which is a word of length one. Only patterns such as `\w+\s+\w+` are left for the table alone.

## 5. The order of work

| | Step | Done when |
| --- | --- | --- |
| 1 | The meaning, and that derivatives decide it | `p.within(line) ↔ p.Within(line)` |
| 2 | The table of bytes for any `Dfa`, and the walk over a buffer: **proved** | one program in the race, with a table that stands in it as numbers |
| 3 | The spelling: `.`, `\d`, `\w`, `\b`, `[^a]`, `^`, `$`, `{2,5}`, `-i` | the parser reads them, each with an example |
| 4 | Words by vector registers: one (done), then several | `IsNext` for the fast search, a program in the race beside `rg` |
| 5 | The table when the program runs, row by row | after memory that grows. Then `hgrep PATTERN FILE` |

Step 2 is for any `Dfa` and depends on no question, so it goes on now. Step 1 waits for question 164. The new files go beside `lib/std/text/regex` and use its `Regex`, `Denotes`, `Dfa` and the parser.

## 6. Questions

**164. Are `^`, `$` and `\b` a type around `Regex`, or part of it?**

- (a) Around it, as in section 2. `Plain(r)` takes over all that is proved about `Regex`, and a lexer never sees a neighbour. `Seq`, `Alt` and `Star` exist twice. *Recommended.*
- (b) One more constructor in `Regex`. One type, but `(a ++ b).Denotes(w)` is then no longer "a part for `a` and one for `b`" by itself. Each theorem about a lexer would have to say that there is no `^` in it.

**165. What is a letter in a text that isn't ASCII?** For example, does `b.r` find `bär`, and `\w+` all of `bär`?

- (a) `.` and `[^a]` are whole characters, so `b.r` finds `bär`. `\d`, `\w` and `\b` know only ASCII, as in `rg` with `--no-unicode`. The way from characters to bytes is in the library with its proof (`Regex::utf8`). *Recommended for now.*
- (b) All as in `rg`, where `ä` is a letter of a word too. This needs Unicode's tables, and larger automata.
- (c) Only bytes. `b.r` wouldn't find `bär`, and that surprises people.

## 7. What I wanted to write and couldn't

| What I wanted | What happens | Instead |
| --- | --- | --- |
| `fn nexts → List<u16> { cat_alone.table.next }`, and the compiler computes it, as it does for `crc_table` | it checks, but `heather build` stops: "elaboration exceeded its limit (fuel)" ([issue](../../issues/computed-table-runs-out-of-steps.md)) | the numbers in the source, and `Refl()` for whose they are |
| to see the table | `heather run` only calls functions on machine words | a script outside, and Heather compares |
| `t.next[row + t.class[b]]` for any `Table` | nothing shows that the place is in range. It is, for each table that is `closed` | a test in the loop, which costs nothing here |
| `Lanes::load(xs, i.toNat() + gap.toNat(), 64)`, and `xs[i.toNat() + j.toNat()]` | "a match on a number, which no word holds" ([issue](../../issues/place-that-is-a-sum-of-two-words.md)) | `(i + gap).toNat()`, and a proof that the sum fits |
| `λ a b => a && b` for two lanes of `Bool` | `a` and `b` are taken for propositions | `λ (a, b: Bool) => a && b` |
