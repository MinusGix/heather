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
import { EditorView, hoverTooltip, keymap } from '@codemirror/view';
import { indentWithTab } from '@codemirror/commands';
import { StreamLanguage, indentUnit } from '@codemirror/language';
import { lintGutter, setDiagnostics } from '@codemirror/lint';

import inventory from '../../tree-sitter-heather/syntax-inventory.json';
import * as rules from './progress.js';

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
    // A flag shared with the worker, where the page may share memory: an
    // edit sets it to stop the check it supersedes, which then answers soon
    // instead of running on (crates/web/src/exports.rs). Elsewhere only the
    // watchdog stops a check.
    this.interrupt = globalThis.crossOriginIsolated ? new Int32Array(new SharedArrayBuffer(4)) : null;
    if (this.interrupt) this.worker.postMessage({ type: 'interrupt', flag: this.interrupt });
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
    if (this.interrupt) Atomics.store(this.interrupt, 0, 0);
    this.checking = true;
    const done = () => { this.checking = false; };
    const reply = this.post(op, args, CHECK_TIMEOUT_MS);
    reply.then(done, done);
    return reply;
  }

  // Stop the running check, if any and if the worker can be asked.
  supersede() {
    if (this.interrupt && this.checking) Atomics.store(this.interrupt, 0, 1);
  }

  // A question about the last check (`goalAt`, `typeAt`): no new check, so
  // no watchdog. Queued behind a check that is running.
  query(op, args) {
    return this.post(op, args, null).then((r) => r.result);
  }
}

// The library's images, verified. The checker replays them without the
// kernel's re-check, so a check that imports the library answers in about a
// tenth of the time (crates/web/src/images.rs); a second worker, made the
// first time a report trusted an image, replays the same modules with the
// re-check. A report is final only once it agrees: until then the page says
// so, and marks no level solved. If an image ever fails the re-check, the
// checker stops trusting images and checks again.
const library = {
  verifier: null,
  verified: new Set(), // closures (a report's imports, one a line) that passed
  running: new Map(), // closure → Promise<boolean>
};

// A report's library modules: its imports but the root, and but the worlds
// (session files, checked from source), which no library module imports.
const closureOf = (report) => report.modules.slice(0, -1).filter((m) => !worldById(m));

function isVerified(report) {
  return !report.trusted?.length || library.verified.has(closureOf(report).join('\n'));
}

function verify(report) {
  const modules = closureOf(report);
  const key = modules.join('\n');
  if (!library.running.has(key)) {
    library.verifier ??= new Checker(() => {});
    const started = performance.now();
    const done = library.verifier
      .post('verify', [modules], null)
      .then(({ result }) => {
        if (!result?.verified) console.error('heather: the library failed its kernel re-check', result);
        else console.debug(`heather: library verified in ${Math.round(performance.now() - started)} ms`);
        return result?.verified === true;
      })
      .catch((error) => {
        console.error('heather: the library could not be verified', error);
        return false;
      });
    library.running.set(key, done);
    done.then((ok) => {
      library.running.delete(key);
      if (ok) library.verified.add(key);
    });
  }
  return library.running.get(key);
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
  mode: null, // 'playground' | 'world' | 'map'
  worlds: [], // worlds/index.json: { id, file, title, requires, levels: [{ name, title, header }] }
  worldFiles: new Set(), // the worlds the session holds as modules
  gating: 'relaxed', // the game's rules (worlds/game.json); the player may choose others (`gating()`)
  mapNotice: null, // why the map shows instead of a world asked for
  levelNotice: null, // why this level shows instead of the one asked for
  world: null, // { id, title, intro, levels }
  levelIndex: 0,
  offset: 0, // UTF-16 offset of the editor's text in the checked text
  report: null,
  sharedText: null, // a share link's text, not saved over the playground until edited
  checkedText: null, // the editor's text the report is about
  cursorGoal: null, // the goal at the cursor, from the report's info tree
  cursorAsked: 0, // the latest goal question, so a late answer is dropped
  verifying: false, // the report trusted library images not yet verified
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
  if (app.mode === 'map') return;
  const text = editorText();
  const started = performance.now();
  setStatus('checking…');
  let reply;
  try {
    if (app.mode === 'world') {
      localStorage.setItem(bodyKey(app.world.id, app.world.levels[app.levelIndex].name), text);
      reply = await app.checker.check('checkLevel', [app.levelIndex, text]);
    } else {
      if (text !== app.sharedText) localStorage.setItem('heather:playground', text);
      reply = await app.checker.check('checkText', ['main', text]);
    }
  } catch (error) {
    app.report = null;
    app.checkedText = null;
    app.cursorGoal = null;
    renderInfo({ error: error.message });
    setStatus('stopped');
    return;
  }
  // The text changed while checking: a newer check is coming. (A check the
  // edit interrupted answers early with `interrupted` set.)
  if (editorText() !== text || reply.result.interrupted) return;
  const report = reply.result;
  app.report = report;
  app.verifying = !isVerified(report);
  app.checkedText = text;
  app.offset = app.mode === 'world' ? report.body_at?.utf16 ?? 0 : 0;
  showDiagnostics();
  renderInfo();
  askCursorGoal();
  const total = performance.now() - started;
  const checked = `checked in ${Math.round(reply.ms)} ms${total - reply.ms > 50 ? ` (${Math.round(total)} ms round trip)` : ''}`;
  if (!app.verifying) {
    setStatus(checked);
    settled(report);
    return;
  }
  // Not awaited: the next check need not wait for the verifier.
  setStatus(`${checked} · verifying the library…`);
  const asked = performance.now();
  verify(report).then((ok) => {
    if (app.report !== report) return; // a newer check answers now
    app.verifying = false;
    if (ok) {
      setStatus(`${checked} · library verified ${Math.round(performance.now() - asked)} ms later`);
      renderInfo();
      settled(report);
    } else {
      app.checker.remember('trust', 'setTrustImages', [false]);
      app.report = null;
      renderInfo();
      setStatus('a library image failed its kernel re-check: checking again without trusting it…');
      scheduler.now();
    }
  });
}

// A report the kernel stands behind, the library included.
function settled(report) {
  if (app.mode === 'world' && report.solved) {
    markSolved(app.world.id, app.world.levels[app.levelIndex].name);
    renderLevels();
    renderNav();
  }
}

// The info tree answers about the text it was built from: while the editor
// shows that text, positions mean the same in both.
function reportIsCurrent() {
  return app.checkedText !== null && editorText() === app.checkedText;
}

// Ask the checker for the goal at the cursor, and show it when it comes.
async function askCursorGoal() {
  if (!reportIsCurrent()) return;
  const asked = ++app.cursorAsked;
  const at = app.view.state.selection.main.head + app.offset;
  const goal = await app.checker.query('goalAt', [at]).catch(() => null);
  if (asked !== app.cursorAsked || !reportIsCurrent()) return;
  app.cursorGoal = goal;
  renderInfo();
}

// The type under the mouse, from the last check's info tree.
const typeHover = hoverTooltip(async (view, pos) => {
  if (!reportIsCurrent()) return null;
  const at = await app.checker.query('typeAt', [pos + app.offset]).catch(() => null);
  if (!at || !reportIsCurrent() || at.start.utf16 < app.offset) return null;
  const lines = [];
  if (at.inferred) lines.push(at.inferred);
  if (at.expected && at.expected !== at.inferred) lines.push(`${at.inferred ? 'expected ' : ''}${at.expected}`);
  if (lines.length === 0) return null;
  return {
    pos: local(at.start.utf16),
    end: Math.max(local(at.start.utf16), local(at.end.utf16)),
    above: true,
    create() {
      const dom = document.createElement('div');
      dom.className = 'type-tooltip';
      dom.textContent = lines.join('\n');
      return { dom };
    },
  };
});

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
  } else if (app.verifying && (report.solved || (app.mode === 'playground' && report.ok))) {
    banner.className = 'verifying';
    banner.textContent = 'This checks, once the library it imports passes the kernel: verifying…';
  } else if (app.mode === 'world' && report.solved) {
    banner.className = 'solved';
    banner.textContent = app.levelIndex + 1 < app.world.levels.length ? 'Level solved! On to the next one.' : 'World complete!';
  } else if (app.mode === 'playground' && report.ok) {
    banner.className = 'solved';
    banner.textContent = 'Everything checks.';
  }

  // The goal at the cursor, from the info tree, then the open holes, the
  // one at the cursor first.
  const cursor = app.view.state.selection.main.head + app.offset;
  const holes = report.diagnostics.flatMap((d) => d.goals);
  const distance = (g) => (cursor < g.start.utf16 ? g.start.utf16 - cursor : cursor > g.end.utf16 ? cursor - g.end.utf16 : 0);
  holes.sort((a, b) => distance(a) - distance(b));
  const card = (g, title, focused) => {
    const hyps = g.context.map(([n, t]) => `<div class="hyp"><span class="hyp-name">${escapeHtml(n)}</span> : ${escapeHtml(t)}</div>`).join('');
    return `<div class="goal${focused ? ' focused' : ''}"><div class="name">${escapeHtml(title)}</div>${hyps}<div class="turnstile">⊢ ${escapeHtml(g.statement)}</div></div>`;
  };
  const here = app.cursorGoal && reportIsCurrent() && app.cursorGoal.start.utf16 >= app.offset ? app.cursorGoal : null;
  const cards = [];
  if (here) cards.push(card(here, 'At the cursor', true));
  holes.forEach((g) => cards.push(card(g, `?${g.name}`, !here && distance(g) === 0)));
  goalsEl.innerHTML = cards.length
    ? cards.join('')
    : `<div class="none">${report.ok ? 'No goals.' : 'Put the cursor inside a proof to see its goal.'}</div>`;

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
  const rule = gating();
  const opens = (i) => rules.levelOpens(app.world, i, solved, rule);
  $('world-title').textContent = app.world.title;
  $('levels').innerHTML = app.world.levels
    .map((l, i) => {
      const classes = [i === app.levelIndex ? 'current' : '', solved.has(l.name) ? 'solved' : '', opens(i) ? '' : 'closed'].join(' ');
      return `<li data-index="${i}" class="${classes}"${opens(i) ? '' : ' title="Opens once the levels before it are solved"'}>${escapeHtml(l.title || l.name)}</li>`;
    })
    .join('');
  $('levels').querySelectorAll('li:not(.closed)').forEach((li) => {
    li.onclick = () => (location.hash = `world=${app.world.id}&level=${Number(li.dataset.index) + 1}`);
  });
  // Strict rules: on to the next level once this one is solved, and no
  // reference solution to skip with.
  const last = app.levelIndex + 1 >= app.world.levels.length;
  $('next').disabled = !last && !opens(app.levelIndex + 1);
  $('solution').hidden = rule === 'strict';
  renderInventory(app.world.levels[app.levelIndex].inventory);
}

// The level's inventory, as the session computed it: the moves the player
// has, the lemmas unlocked (this world's, then each imported world's) and
// the definitions in scope. A locked entry is in scope but held back until
// the level named; a lemma the player proved is ticked.
function renderInventory(inv) {
  if (!inv) {
    $('inventory').innerHTML = '';
    return;
  }
  const worldTitle = (id) => worldById(id)?.title ?? id;
  const why = (e) =>
    e.state === 'locked' ? (e.unlocked_by ? `unlocked by the level "${e.unlocked_by}"` : 'not in this level') : e.state === 'new' ? 'new here' : '';
  const proved = (e) => e.proved_in !== null && solvedLevels(e.world ?? app.world.id).has(e.word);
  const item = (e, extra = '') => {
    const note = [e.proved_in ? `proved in "${e.proved_in}"` : 'given', why(e)].filter(Boolean).join(', ');
    const words = e.locked_words.map((w) => `${w.word} from "${w.unlocked_by ?? 'not here'}"`).join(', ');
    const classes = [e.state, proved(e) ? 'mine' : ''].join(' ');
    return `<li class="${classes}" title="${escapeHtml(e.source ?? note)}">${escapeHtml(e.text)}${extra}${
      words ? `<span class="note">${escapeHtml(words)}</span>` : ''
    }</li>`;
  };
  const grouped = (entries) => {
    const own = entries.filter((e) => !e.world);
    const others = [...new Set(entries.filter((e) => e.world).map((e) => e.world))];
    return (
      (own.length ? `<ul>${own.map((e) => item(e)).join('')}</ul>` : '') +
      others
        .map((id) => {
          const from = entries.filter((e) => e.world === id);
          return `<details open><summary>From ${escapeHtml(worldTitle(id))}</summary><ul>${from.map((e) => item(e)).join('')}</ul></details>`;
        })
        .join('')
    );
  };
  const moves = inv.moves
    .map((m) => `<code class="${m.state}" title="${escapeHtml(why(m))}">${escapeHtml(m.word)}</code>`)
    .join('');
  $('inventory').innerHTML =
    (moves ? `<h3>Moves</h3><div class="moves">${moves}</div>` : '') +
    `<h3>Lemmas</h3>${inv.lemmas.length ? grouped(inv.lemmas) : '<p class="none">None yet.</p>'}` +
    (inv.definitions.length
      ? `<h3>Definitions</h3><details${inv.definitions.some((d) => d.state === 'new') ? ' open' : ''}><summary>${inv.definitions.length} in scope</summary>${grouped(inv.definitions)}</details>`
      : '');
}

// What a level adds to what a body may write, and what it holds back:
// the words a body here may not write (a later level introduces them, or
// this level rules them out) are refused at the word when checked.
function levelWords(level) {
  const word = (w, title) => `<code${title ? ` title="${escapeHtml(title)}"` : ''}>${escapeHtml(w)}</code>`;
  const lines = [];
  if (level.introduces?.length) {
    lines.push(`<span class="new">New here: ${level.introduces.map((w) => word(w)).join(' ')}</span>`);
  }
  if (level.forbidden?.length) {
    const off = level.forbidden.map((f) => word(f.word, f.introduced_by ? `introduced in "${f.introduced_by}"` : 'not in this level'));
    lines.push(`<span class="off">Not available here: ${off.join(' ')}</span>`);
  }
  return lines.join('');
}

function showLevel(index) {
  const level = app.world.levels[index];
  app.levelIndex = index;
  app.hintsShown = 0;
  app.report = null;
  app.checkedText = null;
  app.cursorGoal = null;
  // The world's introduction opens its first level.
  const worldIntro = index === 0 && app.world.intro ? markdown(app.world.intro) + '<hr>' : '';
  $('intro').innerHTML = worldIntro + `<h1>${index + 1}. ${escapeHtml(level.title || level.name)}</h1>` + markdown(level.intro);
  $('words').innerHTML = levelWords(level);
  $('statement').textContent = level.header;
  $('hints').innerHTML = '';
  $('hint').disabled = level.hints.length === 0;
  const last = index + 1 >= app.world.levels.length;
  $('next').textContent = last ? 'World map →' : 'Next level →';
  $('notice').innerHTML = app.levelNotice ? escapeHtml(app.levelNotice) : gateNotice(worldById(app.world.id));
  app.levelNotice = null;
  renderLevels();
  setEditorText(localStorage.getItem(bodyKey(app.world.id, level.name)) ?? level.starter);
  scheduler.now();
}

async function openWorld(id, levelNumber) {
  const entry = worldById(id);
  if (!entry) {
    location.hash = 'map';
    return;
  }
  // Strict rules: a world opens once what it builds on is finished. The
  // address becomes the map's, without a new history entry.
  if (!worldOpens(entry)) {
    history.replaceState(null, '', '#map');
    document.querySelectorAll('nav a').forEach((a) => a.classList.remove('active'));
    $('nav-map').classList.add('active');
    openMap(`${entry.title} opens once you finish ${titles(unfinished(entry))}.`);
    return;
  }
  if (app.world?.id !== id) {
    // The worlds this one builds on are modules of the session, so its
    // levels' `import`s find them.
    for (const dep of worldClosure(id)) {
      if (app.worldFiles.has(dep)) continue;
      await app.checker.setFile(dep, await (await fetch(worldById(dep).file)).text());
      app.worldFiles.add(dep);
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
  const asked = Math.max(0, Math.min(app.world.levels.length - 1, (levelNumber || 1) - 1));
  // Strict rules: a level opens once the levels before it are solved;
  // otherwise the first unsolved one shows, and says why.
  const index = rules.levelToShow(app.world, asked, solvedLevels(id), gating());
  if (index !== asked) {
    history.replaceState(null, '', `#world=${encodeURIComponent(id)}&level=${index + 1}`);
    app.levelNotice = `Level ${asked + 1} opens once you have solved the levels before it.`;
  }
  showLevel(index);
}

// ---------------------------------------------------------------- the world graph

// A world builds on the worlds it imports. One whose prerequisites are not
// all finished is marked on the map and says so, but opens: the lemmas it
// uses are the reference solutions', not the player's.
const worldById = (id) => app.worlds.find((w) => w.id === id);

const solvedOf = (id) => solvedLevels(id);
const worldProgress = (world) => rules.progress(world, solvedLevels(world.id));
const worldDone = (world) => rules.worldDone(world, solvedOf);
const unfinished = (world) => rules.unfinished(world, app.worlds, solvedOf);
const worldState = (world) => rules.worldState(world, app.worlds, solvedOf);
const worldOpens = (world) => rules.worldOpens(world, app.worlds, solvedOf, gating());

// The rules in force: the player's choice on the map, else the game's
// (worlds/game.json, through the index).
const gatingKey = 'heather:gating';
function gating() {
  const chosen = localStorage.getItem(gatingKey);
  return rules.GATINGS.includes(chosen) ? chosen : app.gating;
}

function setGating(value) {
  if (value === app.gating) localStorage.removeItem(gatingKey);
  else localStorage.setItem(gatingKey, value);
  renderNav();
  renderMap();
}

// The worlds `id` builds on, directly or through others, each after the
// ones it builds on.
function worldClosure(id, out = []) {
  for (const dep of worldById(id)?.requires ?? []) {
    if (out.includes(dep)) continue;
    worldClosure(dep, out);
    out.push(dep);
  }
  return out;
}

const firstUnsolved = (world) => rules.firstUnsolved(world, solvedLevels(world.id)) + 1;
const worldLink = (world) => `#world=${encodeURIComponent(world.id)}&level=${firstUnsolved(world)}`;
const titles = (worlds) => worlds.map((w) => w.title).join(' and ');

// Under relaxed rules, a world whose prerequisites are unfinished says so.
function gateNotice(world) {
  const missing = world ? unfinished(world) : [];
  if (!missing.length) return '';
  const list = missing
    .map((w) => {
      const { solved, total } = worldProgress(w);
      return `<a href="${worldLink(w)}">${escapeHtml(w.title)}</a> (${solved} of ${total} solved)`;
    })
    .join(' and ');
  return `This world builds on ${list}. You can play it now: the lemmas it uses from there are proved for you.`;
}

function renderNav() {
  $('nav-worlds').innerHTML = app.worlds
    .map((w) => {
      const state = worldState(w);
      const opens = worldOpens(w);
      const { solved, total } = worldProgress(w);
      const why = state === 'waiting' ? `; ${opens ? 'builds on' : 'opens after'} ${titles(unfinished(w))}` : '';
      const href = opens ? ` href="#world=${encodeURIComponent(w.id)}"` : ' aria-disabled="true"';
      return `<a${href} data-world="${escapeHtml(w.id)}" class="${state} ${opens ? '' : 'closed'}" title="${solved} of ${total} solved${escapeHtml(why)}">${escapeHtml(w.title)}</a>`;
    })
    .join('');
  const current = new URLSearchParams(location.hash.slice(1)).get('world');
  if (current) document.querySelector(`nav a[data-world="${CSS.escape(current)}"]`)?.classList.add('active');
}

// The map: a world's column is how deep it sits in the graph (one past the
// deepest world it builds on), its row its place in worlds/order.txt among
// its column. An arrow runs from a world to each world built on it, unless
// another arrow already leads there (`mapEdges`).
const NODE = { width: 240, height: 92, gapX: 96, gapY: 28 };

function renderMap() {
  const column = new Map();
  for (const w of app.worlds) column.set(w.id, Math.max(0, ...w.requires.map((r) => (column.get(r) ?? 0) + 1)));
  const rows = new Map();
  const place = new Map();
  for (const w of app.worlds) {
    const c = column.get(w.id);
    const r = rows.get(c) ?? 0;
    rows.set(c, r + 1);
    place.set(w.id, { x: c * (NODE.width + NODE.gapX), y: r * (NODE.height + NODE.gapY) });
  }
  const width = Math.max(...[...place.values()].map((p) => p.x)) + NODE.width;
  const height = Math.max(...[...place.values()].map((p) => p.y)) + NODE.height;
  const edges = rules.mapEdges(app.worlds).map(([r, id]) => {
      const from = place.get(r);
      const to = place.get(id);
      const [x1, y1, x2, y2] = [from.x + NODE.width, from.y + NODE.height / 2, to.x, to.y + NODE.height / 2];
      const bend = (x2 - x1) / 2;
      return `<path marker-end="url(#arrow)" class="${worldDone(worldById(r)) ? 'done' : ''}" d="M${x1},${y1} C${x1 + bend},${y1} ${x2 - bend},${y2} ${x2},${y2}"/>`;
    });
  const nodes = app.worlds.map((w) => {
    const { x, y } = place.get(w.id);
    const { solved, total } = worldProgress(w);
    const state = worldState(w);
    const opens = worldOpens(w);
    const note = state === 'waiting' ? `${opens ? 'after' : 'opens after'} ${escapeHtml(titles(unfinished(w)))}` : state === 'done' ? 'done' : '';
    // A world that does not open is not a link.
    const [tag, href] = opens ? ['a', ` href="${worldLink(w)}"`] : ['div', ' aria-disabled="true"'];
    return `<${tag} class="world ${state} ${opens ? '' : 'closed'}" data-world="${escapeHtml(w.id)}"${href} style="left:${x}px;top:${y}px;width:${NODE.width}px;height:${NODE.height}px">
      <span class="title">${escapeHtml(w.title)}</span>
      <span class="bar"><span style="width:${(100 * solved) / total}%"></span></span>
      <span class="count">${solved} of ${total} levels${note ? ` · ${note}` : ''}</span>
    </${tag}>`;
  });
  const rule = gating();
  const option = (value, label) =>
    `<option value="${value}"${value === rule ? ' selected' : ''}>${label}${value === app.gating ? ' (this game’s default)' : ''}</option>`;
  const explain =
    rule === 'strict'
      ? 'A world opens once the worlds it builds on are finished, and a level once the levels before it are solved.'
      : 'Every world and level opens; one whose prerequisites you have not finished says so.';
  $('map').innerHTML = `<h1>Worlds</h1>
    <p class="prose">Each world teaches a piece of Heather in levels: a statement to prove, a little at a time. An arrow
    means the world it points to builds on the one it leaves: that world's lemmas are yours there. Start on the left.</p>
    ${app.mapNotice ? `<p id="map-notice">${escapeHtml(app.mapNotice)}</p>` : ''}
    <div class="graph" style="width:${width}px;height:${height}px">
      <svg width="${width}" height="${height}" aria-hidden="true">
        <defs><marker id="arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto"><path d="M0,0 L10,5 L0,10 z"/></marker></defs>
        ${edges.join('')}
      </svg>
      ${nodes.join('')}
    </div>
    <p class="rules"><label>Rules <select id="gating">${option('strict', 'Strict')}${option('relaxed', 'Relaxed')}</select></label>
    <span>${explain}</span></p>`;
  $('gating').onchange = (event) => setGating(event.target.value);
}

// `notice`: why the page came here instead of where it was asked to go.
function openMap(notice = null) {
  app.mode = 'map';
  app.report = null;
  app.mapNotice = notice;
  document.querySelector('main').className = 'map';
  renderMap();
}

// `shared`: a text from a share link, shown instead of the saved
// playground, which it does not replace until it is edited.
function openPlayground(shared = null) {
  app.mode = 'playground';
  app.offset = 0;
  app.report = null;
  app.checkedText = null;
  app.cursorGoal = null;
  app.sharedText = shared;
  document.querySelector('main').className = 'playground';
  setEditorText(shared ?? localStorage.getItem('heather:playground') ?? PLAYGROUND);
  scheduler.now();
}

// ---------------------------------------------------------------- share links

// A playground travels in the URL's fragment, which no request carries:
// `#code=` and the text, deflated (raw DEFLATE) and in URL-safe base64.
async function encodeShare(text) {
  const stream = new Blob([text]).stream().pipeThrough(new CompressionStream('deflate-raw'));
  const bytes = new Uint8Array(await new Response(stream).arrayBuffer());
  let binary = '';
  for (const b of bytes) binary += String.fromCharCode(b);
  return btoa(binary).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
}

async function decodeShare(code) {
  const binary = atob(code.replace(/-/g, '+').replace(/_/g, '/'));
  const bytes = Uint8Array.from(binary, (c) => c.charCodeAt(0));
  const stream = new Blob([bytes]).stream().pipeThrough(new DecompressionStream('deflate-raw'));
  return new Response(stream).text();
}

async function share() {
  const url = `${location.origin}${location.pathname}#code=${await encodeShare(editorText())}`;
  // Not a navigation: the page already shows this text.
  history.replaceState(null, '', url);
  app.sharedText = editorText();
  try {
    await navigator.clipboard.writeText(url);
    setStatus('link copied');
  } catch {
    setStatus('link in the address bar');
  }
}

async function route() {
  const params = new URLSearchParams(location.hash.slice(1));
  document.querySelectorAll('nav a').forEach((a) => a.classList.remove('active'));
  if (params.has('world')) {
    document.querySelector(`nav a[data-world="${CSS.escape(params.get('world'))}"]`)?.classList.add('active');
    openWorld(params.get('world'), Number(params.get('level')));
    return;
  }
  // The map is the front page; the playground has its own link.
  if (!params.has('playground') && !params.has('code')) {
    $('nav-map').classList.add('active');
    openMap();
    return;
  }
  $('nav-playground').classList.add('active');
  let shared = null;
  if (params.has('code')) {
    shared = await decodeShare(params.get('code')).catch(() => null);
    if (shared === null) setStatus('the share link is damaged');
  }
  openPlayground(shared);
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
        typeHover,
        EditorView.updateListener.of((update) => {
          if (update.docChanged) {
            // The running check is about text that is gone.
            app.checker.supersede();
            scheduler.soon();
            if (app.cursorGoal) {
              app.cursorGoal = null;
              renderInfo();
            }
          } else if (update.selectionSet && app.report) askCursorGoal();
        }),
      ],
    }),
  });

  app.checker = new Checker(setStatus);
  app.checker.remember('trust', 'setTrustImages', [true]);
  const index = await (await fetch('worlds/index.json')).json();
  app.worlds = index.worlds;
  app.gating = index.gating;
  renderNav();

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
  $('next').onclick = () =>
    (location.hash = app.levelIndex + 1 >= app.world.levels.length ? 'map' : `world=${app.world.id}&level=${app.levelIndex + 2}`);

  const version = await app.checker.version();
  setStatus(`ready (${version.name} ${version.version})`);
  $('share').onclick = share;
  window.addEventListener('hashchange', route);
  route();
}

main().catch((error) => {
  setStatus('failed to start');
  $('messages').innerHTML = `<div class="message">${escapeHtml(String(error.stack ?? error))}</div>`;
});
