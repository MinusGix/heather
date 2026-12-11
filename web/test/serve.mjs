// Serve web/dist as the page should be hosted: cross-origin isolated (the
// checker then has its interrupt flag; docs/infrastructure/web-build-design.md
// §6), `application/wasm` for the module. `served`, if given, gets every
// requested path. Resolves to the server and its base URL. `playwright()`
// finds Playwright in web/node_modules, else the global install (the cloud
// image has one).

import { createReadStream, existsSync } from 'node:fs';
import { createServer } from 'node:http';
import { createRequire } from 'node:module';
import { execSync } from 'node:child_process';
import { dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { extname, join, normalize } from 'node:path';

const here = dirname(fileURLToPath(import.meta.url));

const types = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css', '.json': 'application/json', '.wasm': 'application/wasm', '.map': 'application/json' };

export async function serve(dist, served = []) {
  const server = createServer((req, res) => {
    const path = normalize(decodeURIComponent(new URL(req.url, 'http://x').pathname)).replace(/^(\.\.[/\\])+/, '');
    served.push(path);
    const file = join(dist, path === '/' ? 'index.html' : path);
    if (!file.startsWith(dist) || !existsSync(file)) {
      res.writeHead(404).end();
      return;
    }
    res.writeHead(200, {
      'content-type': types[extname(file)] ?? 'application/octet-stream',
      'cross-origin-opener-policy': 'same-origin',
      'cross-origin-embedder-policy': 'require-corp',
    });
    createReadStream(file).pipe(res);
  });
  await new Promise((ok) => server.listen(0, '127.0.0.1', ok));
  return { server, base: `http://127.0.0.1:${server.address().port}/` };
}

export function playwright() {
  for (const root of [join(here, '../node_modules/'), `${execSync('npm root -g').toString().trim()}/`]) {
    try {
      return createRequire(root)('playwright');
    } catch {}
  }
  throw new Error('playwright is not installed (npm i -D playwright, or a global install)');
}
