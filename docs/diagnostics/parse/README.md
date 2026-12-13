# parse: the source does not parse

`parse/syntax` is the only code of this family: the lexer or parser stopped
at the position shown, and nothing after it in the file was checked.

## What to do

- Read the token the message names and the one the parser wanted; the caret
  points at the first token it could not use, which is often one past the
  real mistake (a missing `)` or `;` on the line before).
- Equality annotations in a `let` need parentheses: `let p: (a = b) = …;`
  (`docs/proof-guide.md` §7).
- `scripts/fmt` formats a file that parses; it does not repair one that
  does not.
