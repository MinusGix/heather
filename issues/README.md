# Issues

Repo-local issue tracker: one markdown file per issue, frontmatter for metadata.
Issue files own individual tasks and their logs. The [Core queue](../work/README.md)
owns current priorities and short handoffs across chats. Overviews are
generated on demand. Optimized for grep/Read
access (Claude) and CLI browsing (human).

## File convention

Filename: `<slug>.md` (kebab-case, stable — it's the link target).

```markdown
---
title: Short imperative title
status: open          # open | blocked | closed
thread: T1            # optional; work thread (see THREADS section below if/when we add one)
labels: [kernel, ir]  # optional
area: kernel          # one area from docs/roadmap.md; every open issue has one
milestone: [hih-memory]   # optional; roadmap milestones this issue serves;
                          # [none] = intentionally unplaced
blocked-by: [other-slug]  # optional; slugs of blocking issues
code: crates/kernel/src/term.rs:120 @ 980b47e  # optional; path:line @ commit
created: 2026-07-22
updated: 2026-07-22
---

Body: problem statement, then iterative notes appended under `## Log` with dates.
Link related issues as [[other-slug]].
```

- **Areas and milestones** are owned by `docs/roadmap.md`, which also gives
  each area its priority. `new` and `tag` refuse a name it does not list and
  say which exist; `check` finds one that was written by hand, and
  `scripts/test --lints` runs it. An area is where the issue's work lands
  (labels stay free-form topics); a milestone is a result the issue helps
  reach, possibly in another area (`inductive-compiler` is `language` work
  serving `it-library`). Give a new issue its area when filing it.
- **`milestone: [none]`** records a decision that an issue serves no
  milestone. It stands alone in the list; `areas` counts such issues apart
  from the *unplaced* ones, which nobody has placed yet.
- Code references are `path:line @ shorthash` — resolve with `git show <hash>:<path>`.
- History of an issue: `git log --follow issues/<slug>.md`.
- Closing keeps the file (set `status: closed`); it stays greppable.

## Ownership (added 2026-07-27, after a tracker review)

Three rules, each written against a failure that had already happened.

**1. An issue asserts only what it owns.** Everything else is a link naming
the *one* assumption it makes on that owner. A restated fact is a copy, and
the copy is what goes stale — [[indexed-families]] restated three facts about
`[T; n]` and was wrong about all three within a day of being filed. Prefer:

```markdown
## What it assumes from elsewhere
- **[[other-issue]]** owns X. Assumed here: only that <one specific thing>.
```

`scripts/issue show` prints `Referenced by:`, and `close`/`log` print the same
list, so changing an issue tells you who was depending on it. That is the loop
that makes rule 1 pay off; without it, links are write-only.

**2. The narrative of a round belongs to the issue that did the work.** A
meta/roadmap issue logs *one line* — what moved, and a link — plus any decision
it genuinely owns (sequencing, for a roadmap). [[frontend-roadmap]]'s log had
grown to 3,400 words re-telling rounds that each had their own issue *and*
their own doc, and its body had drifted against its own log.

**3. An issue closes when its scope is done; residue gets an owner first.**
"Still open for a follow-on" is how an issue becomes permanent and how work
becomes unfindable. If closing is blocked by deferred items, file them (or
point at an existing issue, or record that a *decision* owes nothing) and then
close. Both [[surface-records]] and [[surface-universe]] had landed in full and
stayed open for exactly this reason.

The two checks these rules ask for are `scripts/issue garden`: open issues
whose last log entry says landed, done, closed or merged (close them, filing
residue first), and open issues nothing links to. `check` only counts
them.

## CLI

```
scripts/issue list [--status S] [--thread T] [--label L]   # table of issues
           [--area A|none] [--milestone M]
scripts/issue show <slug>                                  # print one issue
scripts/issue new <slug> --title "..." [--thread T] [--labels a,b] [--body-file F]
           [--area A] [--milestone M,N]
scripts/issue tag <slug>… [--area A] [--milestone M,N]     # retag; leaves updated: alone
scripts/issue areas                                        # areas by importance, milestones' open issues
scripts/issue close <slug> / reopen <slug>
scripts/issue log <slug> < entry.md                        # dated entry under ## Log
scripts/issue log <slug> --body-file entry.md              # same, named file
scripts/issue log <slug> "note"                            # short entries only
scripts/issue threads                                      # per-thread status counts
scripts/issue check                                        # links, areas and milestones that don't exist
scripts/issue garden [--apply] [--max-sharers N]           # gardener checks; --apply links
scripts/issue index [-o PATH]                              # markdown index by status, to stdout
scripts/issue serve [--port 8765] [--open]                 # read-only web viewer
scripts/issue export <dir>                                 # the same viewer as static files
```

`serve` (page: `scripts/issue-web.html`, stdlib server, localhost only) is for
the human view of the whole tracker. It opens on the Core queue with review,
activity and dependency paths. Press `1` for issues or `0` to return. Issues have facet filters over status, area and labels, an
**Areas** overview (the roadmap's areas by priority with their
direction and milestones, or one card per label), and a **Graph** of `[[links]]` and `blocked-by`
edges with a focus-on-neighbourhood mode. The detail pane shows links in both
directions. It re-reads `issues/` on every request and the page reloads itself
when a file changes, so it can stay open while rounds edit the tracker. Filter
and selection state lives in the URL hash, so a view can be bookmarked.
`export` writes the same page with a snapshot of its data (`index.html`,
`api/issues`, `api/stamp`, fetched by relative path) for a static host.

Mutating commands (`new`, `close`, `reopen`, `log`) update `updated:`.

**`garden`** checks the tracker by rules that need no judgment. It lists landed-but-open
issues, unlinked issues, candidate links (open issues that cite a common
file, skipping files more than `--max-sharers` open issues cite) and a
single-fit `area:` for open issues with none (every `crates/`/`lib/` file it
cites in one area's lane footprint, `docs/roadmap.md` Parallel lanes).
`--apply` performs the links and areas only, as one `gardener:` log line per
touched issue, leaving `updated:` alone like `tag`. Closing, milestones and
`wanted` are proposals, never applied by the script.

**There is no committed index.** `index` prints the one-line-per-issue
overview (grouped by status, with thread, labels and blockers) to stdout, for
a glance or a grep: `scripts/issue index | grep native`. `-o PATH` writes it
to a file instead; `issues/INDEX.md` is gitignored for anyone who wants a
local copy there. A tracked `INDEX.md` used to exist, and was the tracker's
main source of merge conflicts even with a per-issue merge driver: every
round that filed or closed an issue touched the same file, and GitHub's own
merges (the merge button, "Update branch") never run a custom driver.

**Prose goes in on stdin, not in argv.** A log entry is markdown with `code
spans`, and a shell expands backticks inside a double-quoted argument: on
2026-09-16 an entry lost three spans that way and was committed before anyone
noticed ([[issue-log-text-through-stdin]]). So `log` reads the entry from stdin
when no positional text is given, `--body-file <path>` (or `-`) is available on
both `log` and `new`, and the inline forms remain only for short entries with no
metacharacters in them. A multi-line entry is indented into its list item,
fenced blocks included, so heredocs are the normal way to write one:

```
scripts/issue log <slug> <<'EOF'
First line becomes `- <date>: …`.

Continuations are indented two spaces.
EOF
```
