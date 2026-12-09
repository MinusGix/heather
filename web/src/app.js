// The page: an editor, an infoview, and the tutorial worlds, over a worker
// that runs the WebAssembly checker (worker.js). Two modes:
//
//   #playground            one buffer, checked as it is typed
//   #world=<id>&level=<n>  a level of a tutorial world: the player edits the
//                          body of the level's statement (crates/web/src/world.rs)
//
// Everything about Heather (what checks, what the goals are, what a world's
// levels are) comes from the module; this file only renders it.

import { basicSetup } from 'codemirror';
import { EditorState } from '@codemirror/state';
import { EditorView, keymap } from '@codemirror/view';
import { indentWithTab } from '@codemirror/commands';
import { StreamLanguage, indentUnit } from '@codemirror/language';
import { lintGutter, setDiagnostics } from '@codemirror/lint';

import inventory from '../../tree-sitter-heather/syntax-inventory.json';

const CHECK_DELAY_MS = 350;
// A check past this is stopped: the worker is restarted with the session's
// state replayed (the page cannot interrupt the module mid-check).
const CHECK_TIMEOUT_MS = 60_000;

const PLAYGROUND = `// The prelude is loaded: \`Nat\` (\`Zero\`, \`Succ\`), \`refl\`, \`sym\`, \`trans\`, \`cong\`.
// A \`?hole\` shows its goal in the panel on the right.

fn double(n: Nat) → Nat {
    match n {
        Zero => Zero,
        Succ(k) => Succ(Succ(double(k))),
    }
}

theorem double_two(): double(Succ(Succ(Zero))) = Succ(Succ(Succ(Succ(Zero)))) {
    refl
}

theorem double_succ(n: Nat): double(Succ(n)) = Succ(Succ(double(n))) {
    ?goal
}
`;

// ---------------------------------------------------------------- worker

class Checker {
  constructor(onStatus) {
    this.onStatus = onStatus;
    this.state = new Map(); // what to replay after a restart, by key
    this.spawn();
  }

  spawn() {
    this.worker?.terminate();
    this.worker = new Worker('worker.js', { type: 'module' });
    this.pending = new Map();
    this.next = 1;
    this.worker.onmessage = ({ data }) => {
      if (data.type === 'output') {
        console.debug(`heather ${data.fd === 2 ? 'stderr' : 'stdout'}:`, data.text);
        return;
      }
      const call = this.pending.get(data.id);
      if (!call) return;
      this.pending.delete(data.id);
      clearTimeout(call.timer);
      if (data.error) call.reject(new Error(data.error));
      else call.resolve({ result: data.result, ms: data.ms });
    };
    this.worker.onerror = (event) => {
      for (const call of this.pending.values()) call.reject(new Error(event.message || 'the checker failed to start'));
      this.pending.clear();
    };
    for (const [op, args] of this.state.values()) this.post(op, args, null);
  }

  post(op, args, timeoutMs) {
    const id = this.next++;
    return new Promise((resolve, reject) => {
      const timer = timeoutMs
        ? setTimeout(() => {
            this.spawn();
            reject(new Error(`the check took longer than ${timeoutMs / 1000} s and was stopped`));
          }, timeoutMs)
        : null;
      this.pending.set(id, { resolve, reject, timer });
      this.worker.postMessage({ id, op, args });
    });
  }

  // Calls that set state are remembered so a restarted worker gets them too.
  remember(key, op, args) {
    this.state.set(key, [op, args]);
    return this.post(op, args, null).then((r) => r.result);
  }

  setFile(name, src) {
    return this.remember(`file:${name}`, 'setFile', [name, src]);
  }

  loadWorld(src) {
    return this.remember('world', 'loadWorld', [src]);
  }

  version() {
    return this.post('version', [], null).then((r) => r.result);
  }

  check(op, args) {
    return this.post(op, args, CHECK_TIMEOUT_MS);
  }
}

// A check of the latest text only: edits while a check runs coalesce into
// one more check after it.
class Scheduler {
  constructor(run) {
    this.run = run;
    this.timer = null;
    this.busy = false;
    this.again = false;
  }

  soon(delay = CHECK_DELAY_MS) {
    clearTimeout(this.timer);
    this.timer = setTimeout(() => this.now(), delay);
  }

  async now() {
    clearTimeout(this.timer);
    if (this.busy) {
      this.again = true;
      return;
    }
    this.busy = true;
    try {
      await this.run();
    } finally {
      this.busy = false;
      if (this.again) {
        this.again = false;
        this.now();
      }
    }
  }
}

// ---------------------------------------------------------------- language

const KEYWORDS = new Set(inventory.keywords);

const heatherLanguage = StreamLanguage.define({
  name: 'heather',
  // `depth`: brackets open at the end of the text so far, for indentation.
  startState: () => ({ blockDepth: 0, depth: 0 }),
  copyState: (state) => ({ ...state }),
  indent(state, textAfter, cx) {
    const closing = /^[\])}]/.test(textAfter) ? 1 : 0;
    return Math.max(0, state.depth - closing) * cx.unit;
  },
  token(stream, state) {
    if (state.blockDepth > 0) {
      while (!stream.eol()) {
        if (stream.match('/*')) state.blockDepth++;
        else if (stream.match('*/')) {
          state.blockDepth--;
          if (state.blockDepth === 0) break;
        } else stream.next();
      }
      return 'comment';
    }
    if (stream.eatSpace()) return null;
    if (stream.match('//')) {
      stream.skipToEnd();
      return 'comment';
    }
    if (stream.match('/*')) {
      state.blockDepth = 1;
      return 'comment';
    }
    if (stream.match(/^"(?:[^"\\]|\\.)*"?/)) return 'string';
    if (stream.match(/^'(?:[^'\\]|\\.)'/)) return 'string';
    if (stream.match(/^\d[\d_]*(?:\.\d+)?/)) return 'number';
    if (stream.match(/^\?[\p{L}_][\p{L}\p{N}_']*/u)) return 'meta';
    const word = stream.match(/^[\p{L}_][\p{L}\p{N}_']*/u);
    if (word) {
      if (KEYWORDS.has(word[0])) return 'keyword';
      if (/^\p{Lu}/u.test(word[0])) return 'typeName';
      return 'variableName';
    }
    const c = stream.next();
    if ('({['.includes(c)) {
      state.depth++;
      return 'bracket';
    }
    if (')}]'.includes(c)) {
      state.depth = Math.max(0, state.depth - 1);
      return 'bracket';
    }
    return 'operator';
  },
  languageData: { commentTokens: { line: '//', block: { open: '/*', close: '*/' } } },
});

// ---------------------------------------------------------------- rendering

const $ = (id) => document.getElementById(id);

function escapeHtml(s) {
  return s.replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]);
}

// The little Markdown a world's text uses: paragraphs, fenced code, `code`,
// **strong**, *emphasis*.
function markdown(text) {
  const out = [];
  const blocks = text.split(/^```.*$/m);
  blocks.forEach((block, i) => {
    if (i % 2 === 1) {
      out.push(`<pre>${escapeHtml(block.replace(/^\n|\n$/g, ''))}</pre>`);
      return;
    }
    for (const para of block.split(/\n\s*\n/)) {
      if (!para.trim()) continue;
      const html = escapeHtml(para.trim())
        .replace(/`([^`]+)`/g, '<code>$1</code>')
        .replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>')
        .replace(/\*([^*]+)\*/g, '<em>$1</em>');
      out.push(`<p>${html}</p>`);
    }
  });
  return out.join('');
}

function setStatus(text) {
  $('status').textContent = text;
}

// ---------------------------------------------------------------- app

const app = {
  checker: null,
  view: null,
  mode: null, // 'playground' | 'world'
  worlds: [],
  world: null, // { id, title, intro, levels }
  levelIndex: 0,
  offset: 0, // UTF-16 offset of the editor's text in the checked text
  report: null,
  hintsShown: 0,
};

const progressKey = (worldId) => `heather:progress:${worldId}`;
const bodyKey = (worldId, level) => `heather:body:${worldId}:${level}`;

function solvedLevels(worldId) {
  try {
    return new Set(JSON.parse(localStorage.getItem(progressKey(worldId)) ?? '[]'));
  } catch {
    return new Set();
  }
}

function markSolved(worldId, name) {
  const solved = solvedLevels(worldId);
  solved.add(name);
  localStorage.setItem(progressKey(worldId), JSON.stringify([...solved]));
}

function editorText() {
  return app.view.state.doc.toString();
}

function setEditorText(text) {
  app.view.dispatch({ changes: { from: 0, to: app.view.state.doc.length, insert: text } });
}

const scheduler = new Scheduler(runCheck);

async function runCheck() {
  const text = editorText();
  const started = performance.now();
  setStatus('checking…');
  let reply;
  try {
    if (app.mode === 'world') {
      localStorage.setItem(bodyKey(app.world.id, app.world.levels[app.levelIndex].name), text);
      reply = await app.checker.check('checkLevel', [app.levelIndex, text]);
    } else {
      localStorage.setItem('heather:playground', text);
      reply = await app.checker.check('checkText', ['main', text]);
    }
  } catch (error) {
    app.report = null;
    renderInfo({ error: error.message });
    setStatus('stopped');
    return;
  }
  // The text changed while checking: a newer check is coming.
  if (editorText() !== text) return;
  app.report = reply.result;
  app.offset = app.mode === 'world' ? reply.result.body_at?.utf16 ?? 0 : 0;
  showDiagnostics();
  renderInfo();
  const total = performance.now() - started;
  setStatus(`checked in ${Math.round(reply.ms)} ms${total - reply.ms > 50 ? ` (${Math.round(total)} ms round trip)` : ''}`);
  if (app.mode === 'world' && reply.result.solved) {
    markSolved(app.world.id, app.world.levels[app.levelIndex].name);
    renderLevels();
  }
}

// Report positions are the checked text's; the editor shows the part from
// `app.offset` on.
function local(utf16) {
  return Math.max(0, Math.min(app.view.state.doc.length, utf16 - app.offset));
}

function inEditor(diagnostic) {
  return (diagnostic.module === 'main' || diagnostic.module === '') && diagnostic.start.utf16 >= app.offset;
}

function showDiagnostics() {
  const diagnostics = [];
  for (const d of app.report?.diagnostics ?? []) {
    if (!inEditor(d)) continue;
    const from = local(d.start.utf16);
    let to = local(d.end.utf16);
    if (to <= from) to = Math.min(app.view.state.doc.length, from + 1);
    // An unsolved-goals error is shown at each goal, not at the first only.
    if (d.goals.length > 0) {
      for (const g of d.goals) {
        const gf = local(g.start.utf16);
        diagnostics.push({ from: gf, to: Math.max(gf + 1, local(g.end.utf16)), severity: 'info', message: `?${g.name} : ${g.statement}` });
      }
      continue;
    }
    diagnostics.push({ from, to, severity: d.severity, message: d.message });
  }
  app.view.dispatch(setDiagnostics(app.view.state, diagnostics));
}

function renderInfo(extra = {}) {
  const goalsEl = $('goals');
  const messagesEl = $('messages');
  const banner = $('banner');
  banner.className = '';
  banner.textContent = '';
  if (extra.error) {
    goalsEl.innerHTML = '';
    messagesEl.innerHTML = `<div class="message">${escapeHtml(extra.error)}</div>`;
    banner.className = 'crashed';
    banner.textContent = 'The check was stopped.';
    return;
  }
  const report = app.report;
  if (!report) return;
  if (report.crashed) {
    banner.className = 'crashed';
    banner.textContent = 'Heather crashed on this input; the checker was restarted.';
  } else if (app.mode === 'world' && report.solved) {
    banner.className = 'solved';
    banner.textContent = app.levelIndex + 1 < app.world.levels.length ? 'Level solved! On to the next one.' : 'World complete!';
  } else if (app.mode === 'playground' && report.ok) {
    banner.className = 'solved';
    banner.textContent = 'Everything checks.';
  }

  // Goals, the one at the cursor first.
  const cursor = app.view.state.selection.main.head + app.offset;
  const goals = report.diagnostics.flatMap((d) => d.goals);
  const distance = (g) => (cursor < g.start.utf16 ? g.start.utf16 - cursor : cursor > g.end.utf16 ? cursor - g.end.utf16 : 0);
  goals.sort((a, b) => distance(a) - distance(b));
  goalsEl.innerHTML = goals.length
    ? goals
        .map((g, i) => {
          const hyps = g.context.map(([n, t]) => `<div class="hyp">${escapeHtml(n)} : ${escapeHtml(t)}</div>`).join('');
          return `<div class="goal${i === 0 && distance(g) === 0 ? ' focused' : ''}"><div class="name">?${escapeHtml(g.name)}</div>${hyps}<div class="turnstile">⊢ ${escapeHtml(g.statement)}</div></div>`;
        })
        .join('')
    : `<div class="none">${report.ok ? 'No goals.' : 'No open holes. Write `?goal` where you want to see one.'}</div>`;

  const messages = report.diagnostics.filter((d) => d.goals.length === 0);
  messagesEl.innerHTML = messages.length
    ? messages
        .map((d, i) => {
          const where = inEditor(d) ? `line ${d.start.line - lineOffset()}` : d.module && d.module !== 'main' ? `in ${d.module}` : 'in the statement';
          return `<div class="message ${d.severity}" data-index="${i}"><span class="where">${escapeHtml(where)}:</span> ${escapeHtml(d.message)}</div>`;
        })
        .join('')
    : '<div class="none">No messages.</div>';
  messagesEl.querySelectorAll('.message').forEach((el) => {
    el.onclick = () => {
      const d = messages[Number(el.dataset.index)];
      if (!inEditor(d)) return;
      const pos = local(d.start.utf16);
      app.view.dispatch({ selection: { anchor: pos }, scrollIntoView: true });
      app.view.focus();
    };
  });
}

// Lines above the editor's first in the checked text (for "line n").
function lineOffset() {
  return app.mode === 'world' && app.report?.body_at ? app.report.body_at.line - 1 : 0;
}

// ---------------------------------------------------------------- worlds

function renderLevels() {
  const solved = solvedLevels(app.world.id);
  $('world-title').textContent = app.world.title;
  $('levels').innerHTML = app.world.levels
    .map((l, i) => `<li data-index="${i}" class="${i === app.levelIndex ? 'current' : ''} ${solved.has(l.name) ? 'solved' : ''}">${escapeHtml(l.title || l.name)}</li>`)
    .join('');
  $('levels').querySelectorAll('li').forEach((li) => {
    li.onclick = () => (location.hash = `world=${app.world.id}&level=${Number(li.dataset.index) + 1}`);
  });
  const earlier = app.world.levels.slice(0, app.levelIndex);
  $('inventory').innerHTML = earlier.length
    ? earlier.map((l) => `<li>${escapeHtml(l.header.replace(/\s*\{\s*$/, '').replace(/^theorem\s+/, ''))}</li>`).join('')
    : '<li class="none">None yet.</li>';
}

function showLevel(index) {
  const level = app.world.levels[index];
  app.levelIndex = index;
  app.hintsShown = 0;
  app.report = null;
  // The world's introduction opens its first level.
  const worldIntro = index === 0 && app.world.intro ? markdown(app.world.intro) + '<hr>' : '';
  $('intro').innerHTML = worldIntro + `<h1>${index + 1}. ${escapeHtml(level.title || level.name)}</h1>` + markdown(level.intro);
  $('statement').textContent = level.header;
  $('hints').innerHTML = '';
  $('hint').disabled = level.hints.length === 0;
  $('next').disabled = index + 1 >= app.world.levels.length;
  renderLevels();
  setEditorText(localStorage.getItem(bodyKey(app.world.id, level.name)) ?? level.starter);
  scheduler.now();
}

async function openWorld(id, levelNumber) {
  if (app.world?.id !== id) {
    const entry = app.worlds.find((w) => w.id === id);
    if (!entry) {
      location.hash = 'playground';
      return;
    }
    const src = await (await fetch(entry.file)).text();
    const world = await app.checker.loadWorld(src);
    if (world.error) {
      setStatus(`${entry.file}: ${world.error}`);
      return;
    }
    app.world = { id, ...world };
  }
  app.mode = 'world';
  document.querySelector('main').className = 'world';
  const index = Math.max(0, Math.min(app.world.levels.length - 1, (levelNumber || 1) - 1));
  showLevel(index);
}

function openPlayground() {
  app.mode = 'playground';
  app.offset = 0;
  app.report = null;
  document.querySelector('main').className = 'playground';
  setEditorText(localStorage.getItem('heather:playground') ?? PLAYGROUND);
  scheduler.now();
}

function route() {
  const params = new URLSearchParams(location.hash.slice(1));
  document.querySelectorAll('nav a').forEach((a) => a.classList.remove('active'));
  if (params.has('world')) {
    document.querySelector(`nav a[data-world="${params.get('world')}"]`)?.classList.add('active');
    openWorld(params.get('world'), Number(params.get('level')));
  } else {
    $('nav-playground').classList.add('active');
    openPlayground();
  }
}

// ---------------------------------------------------------------- start

async function main() {
  app.view = new EditorView({
    parent: $('editor'),
    state: EditorState.create({
      doc: '',
      extensions: [
        basicSetup,
        keymap.of([indentWithTab]),
        heatherLanguage,
        // Heather source is indented by four spaces (scripts/fmt).
        indentUnit.of('    '),
        lintGutter(),
        EditorView.updateListener.of((update) => {
          if (update.docChanged) scheduler.soon();
          else if (update.selectionSet && app.report) renderInfo();
        }),
      ],
    }),
  });

  app.checker = new Checker(setStatus);
  app.worlds = await (await fetch('worlds/index.json')).json();
  $('nav-worlds').innerHTML = app.worlds
    .map((w) => `<a href="#world=${encodeURIComponent(w.id)}" data-world="${escapeHtml(w.id)}">${escapeHtml(w.title)}</a>`)
    .join('');

  $('hint').onclick = () => {
    const level = app.world.levels[app.levelIndex];
    if (app.hintsShown < level.hints.length) {
      $('hints').insertAdjacentHTML('beforeend', `<li>${markdown(level.hints[app.hintsShown]).replace(/^<p>|<\/p>$/g, '')}</li>`);
      app.hintsShown++;
    }
    $('hint').disabled = app.hintsShown >= level.hints.length;
  };
  $('reset').onclick = () => setEditorText(app.world.levels[app.levelIndex].starter);
  $('solution').onclick = () => {
    if (confirm('Replace your proof with a reference solution?')) setEditorText(app.world.levels[app.levelIndex].solution);
  };
  $('next').onclick = () => (location.hash = `world=${app.world.id}&level=${app.levelIndex + 2}`);

  const version = await app.checker.version();
  setStatus(`ready (${version.name} ${version.version})`);
  window.addEventListener('hashchange', route);
  route();
}

main().catch((error) => {
  setStatus('failed to start');
  $('messages').innerHTML = `<div class="message">${escapeHtml(String(error.stack ?? error))}</div>`;
});
