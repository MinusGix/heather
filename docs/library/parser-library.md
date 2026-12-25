# Parsers

`lib/std/parse` has parsers that are made of smaller ones. What a parser reads is found by itself, and one theorem says it.

```heather
import std::parse;

fn numbers() → Parser<u8, List<ℕ>> {
    let _ <- open();
    let ns <- number().separated(comma());
    let _ <- close();
    Parser::pure(ns)
}

theorem numbers_whole(t: Text, ns: List<ℕ>): numbers().whole(t) = Ok(ns) ↔ IsList(t, ns)
```

[parse_numbers.hthr](../../examples/compiler-sketch/parse_numbers.hthr) is this grammar as a whole. `IsList` says in a few lines which texts are a list, and nothing in it speaks of a parser.

## The parts

| | |
| --- | --- |
| `Parser::one_of(takes, "a digit")`, `Parser::any("a letter")`, `Parser::recognize(pick, …)` | the next item, if it is one of these |
| `let a <- p; q`, `p.then(q)`, `p.before(q)`, `p.map(f)`, `Parser::pure(a)` | one after the other |
| `p.or(q)`, `p.optional()` | the one or the other |
| `p.many()`, `p.some()`, `p.separated(comma)`, `p.times(n)` | again and again |
| `Parser::recursive(λ inner => …)` | a parser that uses itself, as for brackets |
| `Parser::end()`, `Parser::here()`, `p.lookahead()` | a look at where one is, which reads nothing |
| `p.whole(text)`, `p.parse(text)` | run it: on the whole text, or on its beginning |

A parser works on lists of anything, so also on tokens.

**When a choice goes on.** `p.or(q)` tries `q` only if `p` failed and hadn't read anything. So one item tells which way to go, and a message speaks of the right branch. For two that begin alike, write `p.attempt().or(q)`. `p.commit()` is the opposite.

**What a message says.** A failure has a place, and what could have stood there. `[1 2]` says "`,` or `]`" at place 3: `many` remembers why it stopped. Of several failures the one furthest on counts, and at the same place all of them. `p.called("a number")` gives a name to what `p` begins with, and `p.quiet()` keeps `p` out of messages, as for spaces.

## What it reads

The class [`Reader`](../../lib/std/parse/reader.hthr) is what there is to know of a parser: its words with their values, the items with which a word begins, and those that would make it go on. Each part above has a rule but `lookahead`, `commit`, `end`, `here`, `times` and `recursive`. The search for instances puts the rules together.

- `Parser::whole_iff`: `p.whole(text) = Ok(a) ↔ r.Word(text, a)`.
- `Parser::reads_only(clear, same)`: the same with the words said in your own way. `same` is a proof that both ways are one.
- `clear` is what has to be true of the grammar: what goes on with a word is apart from what can come next. `by ground(Reader::Apart, Reader::either_of, Reader::only_if, Reader::nothing, …)` proves it, with the names of your own tests at the end.
- `p.Word(t, a)` asks for the words of any part, so a proof can go part by part. Such a proof is `by ground(…)` with the names of your own words, since both sides only say the same parts in another order:

  ```heather
  theorem number_words({ t: Text }, { n: ℕ }): number().Word(t, n) ↔ IsNumber(t, n) { by ground(IsNumber, Spaced) }
  ```
- For a list of parts, give `ground` what is known of one, as `Parser::Each::iff(V := (comma().then(number())).Word, λ _ _ => next_words)`.

**By hand.** Where there is no rule, [contracts.hthr](../../lib/std/parse/contracts.hthr) has the three promises that `Reader` is made of: `p.Only(W)`, `p.Reads(word, a, more)` and `p.Refuses(more)`. For a parser that uses itself, `recursive_only` says that it reads only words of `W` if one step does. `times_only` is the same for `p.times(n)`.

## Limits

- A grammar in which one item doesn't tell which way to go has no `Clear`. `attempt` helps at run time, and not with the theorem.
- `recursive` has no rule for *what* is read, only for what isn't.
- Parsers can't be compiled yet, since they are functions that are passed on.
- By evaluation the time grows with the length of the text. 6400 letters are no trouble.
