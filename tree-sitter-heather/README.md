# tree-sitter-heather

Tree-sitter grammar for the [Heather](https://github.com/MinusGix/heather)
proof language. It describes the syntax before December 2026, and most of `lib/`
doesn't parse with it
([issue](../issues/tree-sitter-grammar-drift.md)).

## Development

Requires Node.js 20 or newer.

```sh
npm install
npm run generate
npm test
../scripts/check-tree-sitter
```

`npm run generate` refreshes the checked-in `src/parser.c`, `grammar.json`, and
`node-types.json`. `scripts/check-tree-sitter` also tries the queries, compares
them with the Zed extension's, and parses every file of `lib/`. The rules in
`grammar.js` are written by hand. `web/` takes its list of keywords from
`syntax-inventory.json`.

## Release

Run the full check, commit the generated sources, and tag a semantic version.
Then update the grammar `rev` and extension version in
`editors/zed/extension.toml` to the exact release commit. Never point the Zed
extension at a branch: its revision is deliberately immutable.
