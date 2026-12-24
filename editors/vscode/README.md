# Heather for VS Code

Syntax highlighting for `.hthr` files: a TextMate grammar
(`syntaxes/heather.tmLanguage.json`) plus comment toggling, bracket matching
and auto-closing for `( ) [ ] { } ⟨ ⟩ ⟦ ⟧`.

The Zed extension (`editors/zed`) highlights from the Tree-sitter grammar;
VS Code cannot, so this grammar is lexical. It follows the same conventions:

- Keywords are those of `tree-sitter-heather/syntax-inventory.json`. Heather's
  keywords are contextual, so a word used as a field, named argument or
  member (`within: …`, `prefix.written`) is left as a name.
- Capitalized names are types and constructors; a name before `(` is a call.
- `rule theorem`, `register def`, … colour the prefix as the generator.
- `// expect-error: …` lines mark the directive.

## Typing the signs

`heather lsp` offers a sign when you type a backslash and its name: `\dvd` gives `∣`, `\fun` gives `λ`, and `\` alone lists them
all. This extension only colours, so in VS Code it takes a client that starts the server. Zed's extension does.

## Install

From the repository root, link the folder into VS Code's extensions and
reload the window:

```sh
ln -s "$PWD/editors/vscode" ~/.vscode/extensions/heather.heather-0.1.0
```

Forks keep their own directory: `~/.vscode-oss/extensions` for VSCodium,
`~/.antigravity-ide/extensions` for Antigravity. To build a
`.vsix` instead: `cd editors/vscode && npx @vscode/vsce package`.

## Checking a grammar change

Tokenize library files with `vscode-textmate` and look for text left without
a scope, or dump the scopes of a sample line by line; `Developer: Inspect
Editor Tokens and Scopes` in VS Code shows the same per token.
