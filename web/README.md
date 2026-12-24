# Heather in the browser

> **Previous toolchain.** `crates/web` and `scripts/web-build`, which make this
> page, are in the tag `legacy-final-2026-12`. Nothing below runs today
> ([issue](../issues/k1-legacy-examples-and-web.md)). `scripts/test` checks the
> world `worlds/propositions.hthr`.

A static page that runs Heather's checker as WebAssembly: an editor, an
infoview with the goals and messages, and tutorial worlds in the manner of
Lean's Natural Number Game. Nothing runs on a server.

```bash
scripts/web-build                         # module + page into web/dist
scripts/web-build --library lib/std/data/sorting.hthr   # ... with that closure's images
scripts/web-build --site                  # ... with the published page's library (library-roots.txt)
python3 -m http.server -d web/dist 8000   # then open http://localhost:8000
node web/test/progress.mjs                # the gating rules
node web/test/smoke.mjs                   # the module, as the page drives it
node web/test/browser.mjs                 # the page, in headless Chromium
node web/test/measure.mjs                 # first checks in Chromium, by buffer
```

- `src/`: the page (`app.js`), the checker's worker (`worker.js`), the
  module's JavaScript API (`heather.js`) and its WASI shim (`wasi.js`).
- `worlds/`: tutorial worlds, each one `.hthr` file whose comments mark the
  levels. `cargo test -p heather-web --test worlds` (through `scripts/test`)
  checks every level is solved by its reference solution. A world builds
  on another by importing it (`import natural_numbers;`), and the page's
  front page maps the worlds by those imports. `worlds/order.txt` orders
  them, each after what it imports. `worlds/game.json` picks the gating
  rules a player starts with (`strict` or `relaxed`).
- The Rust side is `crates/web`.

Design, decisions and the world format: `docs/infrastructure/web-build-design.md`.
Open directions: `issues/wasm-build.md`.
