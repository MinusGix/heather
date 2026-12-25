# The parser of Heather in Heather: a plan

Status, 25 December 2026: nothing is written yet. [The lexer](../../lib/heather/syntax/token.hthr) is there, proved and [twice as fast as the Rust one](../../bench/lexer/README.md). This page says how the parser could follow.

**In short:** three passes in place of one, each with a theorem of its own. The first says what `<`, `=` and `(` are where that isn't clear. The second builds the tree of what is written, with a loop and a stack. The third rewrites the many forms into few. The Rust parser does all three at once in 3,300 lines, and that is what makes it hard to say what it does.

## What there is to read

All of `lib/`: 26 MB, 7.9 million tokens. The Rust parser makes 3.8 million expressions of them, in 0.43 s without the lexer, which is 55 ns for a token.

| Expressions | |
| --- | --: |
| names | 2,005,000 |
| calls | 777,000 |
| `x.f` | 229,000 |
| `_` | 146,000 |
| operators with two sides | 139,000 |
| numbers | 135,000 |
| **these six together** | **91%** |
| `λ`, blocks, `f<A>`, `match`, `(…)`, tuples | 295,000 |
| all others | 40,000 |

There are 88,000 declarations, 30,000 of them theorems and 25,000 imports, and 36,000 statements, nearly all of them `let` and `have`. Brackets are at most 89 deep.

## What is simple, and what isn't

**Simple:**

- names, calls, `x.f`, numbers, lists, tuples: one token says what comes
- operators: a table with a number for each side (`infix` in `parser.rs`, 20 rows)
- imports, and the head of a declaration: a fixed order of parts

**Not simple, since one token doesn't say it:**

| Text | What it can be | How the Rust parser finds out |
| --- | --- | --- |
| `f<` | `f<A>(x)`, or `f < x` | looks at up to 1,024 tokens for a `>` that fits, and at what comes behind it. No space before the `<` is one of the signs |
| `=` in a statement or a claim | an equality, `x = e;`, or the older `theorem t: P = proof` | looks as far as the end of the statement or of the declaration |
| `(x: A` | the parameters of a function type or of `λ`, or a value with its type | looks for the `)` and at what comes behind it |
| `{` | a block, a record, `{ x with a := 1 }`, or the body behind a claim | the two or three tokens after it, and what it is inside of |
| words such as `decreases` and `with` | a name, or a word of the language | where it stands |

**More work than it looks:** the Rust parser also rewrites. `∀ i < n, P` becomes `∀ i: _, i < n → P`, `[x, ..xs]` becomes `Cons` and `Nil`, `?goal := …` moves to where the goal is, `f(<- read())` becomes a statement before. There are about 60 such forms (`Surface` in `lib.rs`), and most rules about places in the file are there for them.

## Three passes

**1. Marks.** One walk over the tokens with a stack of open brackets. It writes for each unclear token what it is: this `<` opens, this one compares. What a mark means is a definition on the list of tokens, so it can be read and argued about without a parser.

**2. The tree of what is written.** Every token is in it, and nothing is rewritten. For operators, calls and brackets this is one loop with a stack of what isn't finished, as `Frame` in the Rust parser is already. So there is no recursion, which the compiler refuses for a program, since no number says how much stack it needs.

**3. Fewer forms.** From tree to tree, one function for each form, each with an example that computes. An editor and `heather fmt` want the tree before this step, and the elaborator the one after it.

## The theorem

The same as for the lexer: **there is exactly one right tree, and the parser finds it.** "Right" is said without a parser:

- the leaves of the tree, from left to right, are the tokens
- each node has the parts that the grammar gives it, which is a table like the one in `token.hthr`
- a part of an operator that is an operator itself binds more strongly, or as strongly on the side to which it groups: in `a - b - c` the left part may be `a - b`, and in `a → b → c` the right part `b → c`

That there is only one such tree is a theorem about the table, and the third rule is what makes it true. That the parser finds it is a claim about its loop: what is on the stack is the beginning of the tree. For a text without a right tree there is an error, and the claim is that there is none.

## How the tree lies in memory

One word for each node, the parts before the whole. `f(x, 2) + 1`:

| Place | Node | Token | Nodes in it |
| --: | --- | --- | --: |
| 0 | name | `f` | 1 |
| 1 | name | `x` | 1 |
| 2 | number | `2` | 1 |
| 3 | call, 3 parts | `(` | 4 |
| 4 | number | `1` | 1 |
| 5 | operator, 2 parts | `+` | 6 |

- **It is only ever written at the end,** in the order in which the parser finishes things. The operator is known after its left side, so the other order would have to move what is there already.
- **From a node to its parts:** the last one is the place before, and each other one is found by the number of nodes in the one behind it. No addresses are kept.
- **A word is enough:** 8 bits for the kind, 28 for the token and 28 for the number of nodes, so 268 million tokens. Names stay places in the text until somebody needs them.
- **The theorem about it:** `written(tree)` is the list above, and reading it back gives the tree. All others speak of trees and not of memory.

This is also what the compiler can do today: buffers of words, and loops.

## What "the same as the Rust one" means

Both write the tree after the third pass as such a list, with the kind, the place in the text and the number of parts of each node, and the lists have to be equal. For the Rust tree that is a walk of some 200 lines in the test. What it keeps beside the tree (`Surface`, `defaults`, `labels`) comes in as kinds of nodes.

It won't be all at once. So the test counts **how many of the 88,000 declarations are read the same**, and says which form most of the others need next. An error has to be at the same place; the same words can come later.

## How far `lib/std/parse` carries

- Its theorem is what one wants: `p.whole(text) = Ok(a) ↔ Word(text, a)`, found by itself.
- But a parser for expressions uses itself, and [for `recursive` there is only the half of it](parser-library.md#limits): that nothing wrong is read, and not that everything right is.
- It chooses by the next token alone. After the first pass that is enough nearly everywhere, and this is one more reason for it.
- Its parsers can't be compiled, since they are functions that are passed on. So there is no number yet for what it costs beside a loop.

**So I would take it for the parts without recursion,** imports first: 25,000 of them, a small grammar, and useful alone, since `heather check` reads the imports of all files before anything else. And the same imports once by hand, compiled. Then we know both prices.

## Steps

1. Imports, in both ways, compared with `parse_imports` on every file.
2. The marks, with `<` first: 75,000 of them in `lib/`.
3. The tree for the six kinds of expressions, with the theorem about one right tree.
4. The other expressions, then patterns, statements and declarations. The count of declarations that are read the same says what comes next.
5. The third pass, form by form.
6. Compiled, and beside the Rust one: `scripts/lexer-race` with one more line.

Step 3 is the one that can go wrong: if the proof about the loop is hard for six kinds, it won't get easier with sixty.

## A question for Minus

**136. May `f<` always mean a generic, and `a < b` need its spaces?** Today `a<b` can be both, and the parser looks up to 1,024 tokens ahead to find out. With the rule "a `<` without a space before it opens, and one with a space compares" one character decides, for the parser and for a reader. Half of it holds already: `List <Nat>` is refused. `heather fmt` writes `a < b`, and I found no comparison without spaces in the repository. I recommend yes. It isn't needed to begin, since the first pass can do what the Rust parser does.
